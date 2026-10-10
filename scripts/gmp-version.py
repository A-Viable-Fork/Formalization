#!/usr/bin/env python3
# Role: identifies the GMP linked into the installed Lean toolchain from its machine code, checks sticky reference counts, and flags bundled kernels on an older runtime.
"""Which GMP is linked into the installed Lean toolchain, read from the binaries.

The official Linux build links GMP statically into libleanshared.so, and the
static link drops GMP's version object, so the shared library carries no
version string. This script identifies the linked GMP by machine code instead:

1. Linkage. If libleanshared.so (or the lean binary) needs a dynamic libgmp,
   that library's __gmp_version string is read and used.
2. Static case. The toolchain ships the archive it links from, lib/libgmp.a,
   whose version.o holds __gmp_version. Every GMP function defined in
   libleanshared.so is compared byte for byte with its definition in that
   archive, with the bytes the linker patches (relocations) masked. If every
   function matches, the linked GMP is that archive's version.
3. Optional control (--control DIR): the same comparison against another
   toolchain's libgmp.a (for example v4.33.0, which ships 6.1.2) must fail,
   showing the comparison can tell versions apart.

4. Bundled executables that link their own static runtime and GMP (lean4lean,
   con-leche, leanchecker-paranoid in v4.35.0-rc3) are searched, stripped or
   not, for the 6.3.0 code of the GMP functions listed in
   scripts/gmp-discriminators.json: those whose code differs between the 6.3.0
   and 6.1.2 archives of two official releases. GMP present with none of them
   found means the executable does not carry the shipped 6.3.0.

Sticky reference counts (#14838):
- lean_inc_ref_huge_n, the out-of-line path of the sticky counts, is exported
  by libleanshared.so; absent from v4.33.0.
- --rc-test compiles a small C program against libleanshared.so and checks
  that the shipped out-of-line code freezes an overflowing count and leaves a
  sticky count alone on a drop. For an unstripped bundled executable it runs
  the drop half inside the executable under gdb.

Exit status: 0 if libleanshared.so's GMP is >= 6.3.0, --rc-test (if given)
passes and no bundled executable is flagged outside --known-old; 1 if the GMP
is older or the rc test fails; 2 if the GMP could not be identified; 3 if a
bundled executable not listed in --known-old is flagged; 4 if an executable
listed in --known-old is no longer flagged (update the assertion).

Usage: scripts/gmp-version.py [--prefix DIR] [--control DIR] [--rc-test]
                              [--known-old EXE]... [--json]
       scripts/gmp-version.py --prefix NEW --derive OLD > scripts/gmp-discriminators.json
Needs python3 and the toolchain (gdb optional); the prefix defaults to
`lean --print-prefix`.
"""
import argparse, hashlib, json, os, re, struct, subprocess, sys, tempfile

REQUIRED = (6, 3, 0)
STICKY_DROP = -2147483648 + 0x20000000  # LEAN_RC_STICKY_DROP in the fixed lean.h

# ---- minimal ELF64 little-endian reader (stdlib only) ----

class Elf:
    def __init__(self, data):
        if data[:4] != b"\x7fELF" or data[4] != 2 or data[5] != 1:
            raise ValueError("not an ELF64 little-endian file")
        self.d = data
        (self.e_type,) = struct.unpack_from("<H", data, 16)
        shoff, = struct.unpack_from("<Q", data, 0x28)
        shentsize, shnum, shstrndx = struct.unpack_from("<HHH", data, 0x3A)
        self.sh = []
        for i in range(shnum):
            name, typ, flags, addr, off, size, link, info, align, entsize = \
                struct.unpack_from("<IIQQQQIIQQ", data, shoff + i * shentsize)
            self.sh.append(dict(name=name, type=typ, addr=addr, off=off, size=size,
                                link=link, info=info, entsize=entsize))
        strtab = self.sh[shstrndx]
        for s in self.sh:
            s["sname"] = self._str(strtab, s["name"])

    def _str(self, sec, off):
        start = sec["off"] + off
        return self.d[start:self.d.index(b"\0", start)].decode("latin-1")

    def section(self, name):
        for s in self.sh:
            if s["sname"] == name:
                return s
        return None

    def symbols(self, secname):
        """(name, value, size, bind, type, shndx) for every symbol in secname."""
        st = self.section(secname)
        if st is None:
            return []
        strs = self.sh[st["link"]]
        out = []
        for i in range(st["size"] // 24):
            n, info, other, shndx, value, size = struct.unpack_from("<IBBHQQ", self.d, st["off"] + 24 * i)
            out.append((self._str(strs, n), value, size, info >> 4, info & 15, shndx))
        return out

    def bytes_at_vaddr(self, addr, size):
        for s in self.sh:
            if s["type"] != 8 and s["addr"] and s["addr"] <= addr < s["addr"] + s["size"]:
                o = s["off"] + addr - s["addr"]
                return self.d[o:o + size]
        return None


# x86-64 relocation types and the bytes they patch. GOTPCRELX kinds may also
# have their two preceding opcode bytes rewritten by linker relaxation.
R_WIDTH = {1: 8, 2: 4, 4: 4, 9: 4, 10: 4, 11: 4, 24: 8, 41: 4, 42: 4}
R_RELAX = {41, 42}


def ar_members(data):
    if data[:8] != b"!<arch>\n":
        raise ValueError("not an ar archive")
    pos, longnames = 8, b""
    while pos + 60 <= len(data):
        hdr = data[pos:pos + 60]
        name = hdr[:16].decode("latin-1").strip()
        size = int(hdr[48:58].decode().strip())
        body = data[pos + 60:pos + 60 + size]
        if name == "//":
            longnames = body
        elif name not in ("/", "/SYM64/"):
            if name.startswith("/") and name[1:].isdigit():
                i = int(name[1:])
                name = longnames[i:longnames.index(b"\n", i)].decode("latin-1")
            yield name.rstrip("/"), body
        pos += 60 + size + (size & 1)


def archive_functions(path):
    """Function definitions in a static archive: name -> (bytes, mask, member)."""
    funcs, version = {}, None
    for mname, body in ar_members(open(path, "rb").read()):
        try:
            e = Elf(body)
        except ValueError:
            continue
        syms = e.symbols(".symtab")
        if mname == "version.o":
            m = re.search(rb"(\d+\.\d+\.\d+)\0", body)
            version = m.group(1).decode() if m else None
        relocs = {}
        for s in e.sh:
            if s["type"] == 4:  # SHT_RELA
                tgt = s["info"]
                for i in range(s["size"] // 24):
                    off, info, _ = struct.unpack_from("<QQq", e.d, s["off"] + 24 * i)
                    relocs.setdefault(tgt, []).append((off, info & 0xffffffff))
        for name, value, size, bind, typ, shndx in syms:
            if typ != 2 or size == 0 or shndx == 0 or shndx >= len(e.sh):
                continue
            if bind == 0 and (name in funcs or not name.startswith("__gmp")):
                continue  # a local helper: kept only if its name is unique and GMP's
            sec = e.sh[shndx]
            code = e.d[sec["off"] + value:sec["off"] + value + size]
            mask = bytearray(size)
            for off, rtype in relocs.get(shndx, []):
                w = R_WIDTH.get(rtype, 8)
                lo = off - value - (2 if rtype in R_RELAX else 0)
                for k in range(max(lo, 0), min(off - value + w, size)):
                    mask[k] = 1
            funcs[name] = (code, mask, mname)
    return funcs, version


def compare(shared, funcs):
    """Compare every GMP global function in `shared` with its archive definition."""
    syms = shared.symbols(".symtab") or shared.symbols(".dynsym")
    seen, match, mismatch, missing = set(), [], [], []
    compare.masked = compare.total = 0
    for name, value, size, bind, typ, shndx in syms:
        if typ != 2 or not name.startswith("__gmp") or size == 0 or shndx == 0 or name in seen:
            continue
        seen.add(name)
        if name not in funcs:
            missing.append(name)
            continue
        code, mask, _ = funcs[name]
        got = shared.bytes_at_vaddr(value, size)
        if size != len(code) or got is None or any(
                a != b for a, b, m in zip(got, code, mask) if not m):
            mismatch.append(name)
        else:
            match.append(name)
            compare.total += size
            compare.masked += sum(mask)
    return match, mismatch, missing


def find_masked(data, code, mask, minanchor=12):
    """Whether `code` occurs in `data` with masked bytes as wildcards. Searches
    for the longest unmasked run first, then checks the rest at each hit."""
    best, start = (0, 0), None
    for i, m in enumerate(list(mask) + [1]):
        if not m and start is None:
            start = i
        elif m and start is not None:
            if i - start > best[1] - best[0]:
                best = (start, i)
            start = None
    lo, hi = best
    if hi - lo < minanchor:
        return None  # too little fixed code to identify the function
    anchor = bytes(code[lo:hi])
    pos = data.find(anchor)
    while pos != -1:
        base = pos - lo
        if base >= 0 and base + len(code) <= len(data):
            window = data[base:base + len(code)]
            if all(a == b for a, b, m in zip(window, code, mask) if not m):
                return True
        pos = data.find(anchor, pos + 1)
    return False


def discriminators(new, old, prefix):
    """Functions defined in both archives whose code differs (outside relocations)."""
    out = []
    for n, (code, mask, _) in sorted(new.items()):
        if n.startswith(prefix) and n in old:
            oc, om, _ = old[n]
            if len(oc) != len(code) or any(a != b for a, b, m, k in zip(code, oc, mask, om) if not (m or k)):
                out.append(n)
    return out


def needed(path):
    e = Elf(open(path, "rb").read())
    dyn = e.section(".dynamic")
    if dyn is None:
        return []
    strs = e.sh[dyn["link"]]
    out = []
    for i in range(dyn["size"] // 16):
        tag, val = struct.unpack_from("<qQ", e.d, dyn["off"] + 16 * i)
        if tag == 1:
            out.append(e._str(strs, val))
    return out


def vtuple(v):
    return tuple(int(x) for x in v.split("."))


RC_TEST = r"""
#include <lean/lean.h>
/* the toolchain's sysroot ships no stdio.h, so declare what is used */
int printf(const char *, ...);
void lean_initialize_runtime_module(void);
/* Thresholds as in the fixed lean.h; defined here too so the test also compiles
   against a pre-fix header, where it must fail. */
#ifndef LEAN_RC_STICKY_DROP
#define LEAN_RC_STICKY_DROP (INT_MIN + 0x20000000)
#endif
int main(void) {
  lean_initialize_runtime_module();
  int fails = 0;
  /* a thread-shared count inside the sticky drop band: the shipped drop path
     must neither adjust it nor free the object */
  lean_object * p = lean_alloc_ctor(0, 0, 8);
  p->m_rc = LEAN_RC_STICKY_DROP;
  lean_dec_ref_cold(p);
  if (p->m_rc != LEAN_RC_STICKY_DROP) { printf("drop adjusted a sticky count: %d -> %d\n", LEAN_RC_STICKY_DROP, p->m_rc); fails++; }
#ifdef LEAN_RC_STUCK_ST
  /* a single-threaded count about to overflow: the shipped huge-increment path
     must freeze it, and a later drop must leave it alone */
  lean_object * o = lean_alloc_ctor(0, 0, 8);
  o->m_rc = INT_MAX - 3;
  lean_inc_ref_huge_n(o, LEAN_RC_INC_MAX + 1);
  int rc1 = o->m_rc;
  if (!(rc1 < 0 && rc1 <= LEAN_RC_STUCK_ST)) { printf("overflowing count not frozen: rc=%d\n", rc1); fails++; }
  lean_dec_ref_cold(o);
  if (o->m_rc != rc1) { printf("drop adjusted a frozen count: %d -> %d\n", rc1, o->m_rc); fails++; }
#else
  printf("header has no sticky single-threaded range\n"); fails++;
#endif
  printf("rc-test %s\n", fails ? "FAIL" : "ok");
  return fails ? 1 : 0;
}
"""


def rc_test(prefix):
    """Build RC_TEST against the toolchain's libleanshared.so and run it."""
    bindir, libdir = os.path.join(prefix, "bin"), os.path.join(prefix, "lib", "lean")
    with tempfile.TemporaryDirectory() as td:
        src, obj, exe = (os.path.join(td, n) for n in ("rc.c", "rc.o", "rc"))
        open(src, "w").write(RC_TEST)
        link = ["-L", libdir, "-lleanshared", "-Wl,-rpath," + libdir]
        attempts = [  # the toolchain's own compiler first, then the system one
            ("toolchain leanc",
             [[os.path.join(bindir, "leanc"), "-c", src, "-o", obj],
              [os.path.join(bindir, "leanc"), obj, "-o", exe] + link]),
            ("system cc", [["cc", src, "-o", exe, "-I", os.path.join(prefix, "include")] + link]),
        ]
        err = ""
        for used, steps in attempts:
            ok = True
            for cmd in steps:
                try:
                    r = subprocess.run(cmd, capture_output=True, text=True)
                except OSError as e:
                    ok, err = False, str(e)
                    break
                if r.returncode != 0:
                    ok, err = False, (r.stderr.strip().splitlines() or ["?"])[-1]
                    break
            if ok:
                # the runtime functions under test must come from libleanshared.so,
                # not from a static runtime copy linked into the test
                own = {n for n, v, sz, b, t, sh in Elf(open(exe, "rb").read()).symbols(".symtab")
                       if sh != 0 and n in ("lean_dec_ref_cold", "lean_inc_ref_huge_n")}
                if own:
                    return False, "rc-test linked a static runtime copy: " + ", ".join(sorted(own))
                r = subprocess.run([exe], capture_output=True, text=True)
                return r.returncode == 0, (r.stdout + r.stderr).strip() + " (built with %s)" % used
        return False, "rc-test could not be built: " + err


RC_GDB = """set pagination off
set confirm off
break lean_io_mark_end_initialization
run --help > /dev/null
set $p = (int*)lean_alloc_object(16)
set *(long*)$p = 0
set $p[0] = %d
call (void)lean_dec_ref_cold($p)
printf "rc-after-drop %%d\\n", $p[0]
kill
quit
""" % STICKY_DROP


def rc_gdb(exe):
    """Run the drop half of RC_TEST inside a statically linked Lean executable."""
    with tempfile.NamedTemporaryFile("w", suffix=".gdb", delete=False) as f:
        f.write(RC_GDB)
    try:
        r = subprocess.run(["gdb", "-q", "-batch", "-x", f.name, exe],
                           capture_output=True, text=True, timeout=300)
    except (OSError, subprocess.TimeoutExpired) as e:
        return None, "gdb unavailable: %s" % e
    finally:
        os.unlink(f.name)
    m = re.search(r"rc-after-drop (-?\d+)", r.stdout)
    if not m:
        return None, "gdb test did not run"
    rc = int(m.group(1))
    return rc == STICKY_DROP, "gdb: sticky drop count %d -> %d" % (STICKY_DROP, rc)


def scan_executables(prefix, gmp_new, version, rt_new, disc, rc, gmp_old=None, old_version=None):
    """Bundled executables that carry their own Lean runtime and GMP."""
    out = {}
    bindir = os.path.join(prefix, "bin")
    common = [n for n in sorted(gmp_new) if n.startswith("__gmpz_") and n not in disc["gmp"]]
    for b in sorted(os.listdir(bindir)):
        path = os.path.join(bindir, b)
        try:
            data = open(path, "rb").read()
            e = Elf(data)
        except (ValueError, OSError, struct.error):
            continue
        if e.e_type not in (2, 3) or "libleanshared.so" in needed(path):
            continue
        syms = {n for n, v, sz, bd, t, sh in e.symbols(".symtab") if sh != 0}
        hits = sum(find_masked(data, *gmp_new[n][:2]) is True for n in disc["gmp"] if n in gmp_new)
        gmp_present = bool(hits) or any(n.startswith("__gmpz_") for n in syms) or any(
            find_masked(data, *gmp_new[n][:2]) is True for n in common)
        has_rt = "lean_dec_ref_cold" in syms or b"LEAN_STACK_SIZE_KB" in data
        if not gmp_present and not has_rt:
            continue
        r = dict(stripped=not syms, gmp_present=gmp_present,
                 gmp_discriminators_found=hits, gmp_discriminators=len(disc["gmp"]))
        if gmp_old:
            r["gmp_control_discriminators_found"] = sum(
                find_masked(data, *gmp_old[n][:2]) is True for n in disc["gmp"] if n in gmp_old)
        r["gmp"] = ("%s (shipped archive)" % version if hits else
                    "%s (control archive)" % old_version if r.get("gmp_control_discriminators_found") else
                    "present, NOT the shipped %s" % version if gmp_present else "none")
        r["sticky_rc"] = ("lean_inc_ref_huge_n" in syms or ("lean_inc_ref_huge_n" in rt_new and
                          find_masked(data, *rt_new["lean_inc_ref_huge_n"][:2]) is True))
        if rc and {"lean_alloc_object", "lean_dec_ref_cold", "lean_io_mark_end_initialization"} <= syms:
            ok, msg = rc_gdb(path)
            r["rc_gdb"] = msg
            if ok is not None:
                r["sticky_rc"] = ok
        r["flagged"] = (gmp_present and not hits) or (has_rt and not r["sticky_rc"])
        out[b] = r
    return out


def sha256(path):
    return hashlib.sha256(open(path, "rb").read()).hexdigest()


def lean_version(prefix):
    m = re.search(r'LEAN_VERSION_STRING "([^"]+)"',
                  open(os.path.join(prefix, "include", "lean", "version.h")).read())
    return m.group(1) if m else None


def derive(prefix, control):
    na, oa = os.path.join(prefix, "lib", "libgmp.a"), os.path.join(control, "lib", "libgmp.a")
    new_g, nv = archive_functions(na)
    old_g, ov = archive_functions(oa)
    return {
        "about": "GMP functions whose code (outside relocations) differs between the lib/libgmp.a "
                 "archives of two official Lean releases. Regenerate with "
                 "scripts/gmp-version.py --prefix NEW --derive OLD.",
        "new": {"lean": lean_version(prefix), "gmp_version": nv, "libgmp_a_sha256": sha256(na)},
        "old": {"lean": lean_version(control), "gmp_version": ov, "libgmp_a_sha256": sha256(oa)},
        "gmp": discriminators(new_g, old_g, "__gmp"),
    }


def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("--prefix", help="toolchain root (default: lean --print-prefix)")
    ap.add_argument("--control", help="another toolchain root whose libgmp.a must NOT match")
    ap.add_argument("--rc-test", action="store_true", help="run the sticky reference-count tests")
    ap.add_argument("--known-old", action="append", default=[], metavar="EXE",
                    help="a bundled executable known to carry pre-fix GMP or runtime: reported, "
                         "not failed; exit 4 once it is no longer flagged")
    ap.add_argument("--derive", metavar="CONTROL",
                    help="print the discriminator list for this toolchain against CONTROL and exit")
    ap.add_argument("--json", action="store_true")
    a = ap.parse_args()
    prefix = a.prefix or subprocess.run(["lean", "--print-prefix"], capture_output=True,
                                        text=True, check=True).stdout.strip()
    if a.derive:
        print(json.dumps(derive(prefix, a.derive), indent=1))
        return
    shared_path = os.path.join(prefix, "lib", "lean", "libleanshared.so")
    lean_path = os.path.join(prefix, "bin", "lean")
    rep = {"prefix": prefix}

    deps = sorted(set(needed(lean_path)) | set(needed(shared_path)))
    rep["needed"] = deps
    dyn_gmp = [d for d in deps if "gmp" in d]
    shared = Elf(open(shared_path, "rb").read())
    exported = {n for n, *_ in shared.symbols(".dynsym")}
    rep["linkage"] = "dynamic" if dyn_gmp else ("static" if "__gmpz_gcd" in exported else "none")

    status = 2
    funcs, cfuncs, cversion = {}, None, None
    if rep["linkage"] == "dynamic":
        # resolve with ldd and read the library's own version string
        out = subprocess.run(["ldd", shared_path], capture_output=True, text=True).stdout
        m = re.search(r"libgmp\S*\s*=>\s*(\S+)", out)
        if m:
            vm = re.search(rb"\0(\d+\.\d+\.\d+)\0", open(m.group(1), "rb").read())
            rep["gmp_version"] = vm.group(1).decode() if vm else None
            rep["method"] = "version string of dynamic " + m.group(1)
    elif rep["linkage"] == "static":
        arch = os.path.join(prefix, "lib", "libgmp.a")
        funcs, version = archive_functions(arch)
        match, mismatch, missing = compare(shared, funcs)
        rep.update(archive=arch, archive_version=version, functions_compared=len(match) + len(mismatch),
                   functions_matched=len(match), mismatched=mismatch, not_in_archive=missing,
                   static_version_symbol="__gmp_version" in exported,
                   bytes_compared=compare.total - compare.masked, bytes_masked=compare.masked)
        if version and match and not mismatch and not missing:
            rep["gmp_version"] = version
            rep["method"] = ("all %d GMP functions in libleanshared.so match the shipped libgmp.a "
                             "(%s) byte for byte outside relocations" % (len(match), version))
        if a.control:
            carch = os.path.join(a.control, "lib", "libgmp.a")
            cfuncs, cversion = archive_functions(carch)
            cm, cmm, cmiss = compare(shared, cfuncs)
            rep["control"] = dict(archive=carch, version=cversion, matched=len(cm),
                                  mismatched=len(cmm), not_in_archive=len(cmiss),
                                  distinguishes=bool(cmm or cmiss))
    v = rep.get("gmp_version")
    if v:
        status = 0 if vtuple(v) >= REQUIRED else 1

    rep["sticky_rc_symbol"] = "lean_inc_ref_huge_n" in exported
    if a.rc_test:
        ok, msg = rc_test(prefix)
        rep["rc_test"] = msg
        if not ok and status == 0:
            status = 1

    # bundled executables that link their own static runtime and GMP
    disc_path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "gmp-discriminators.json")
    rt_path = os.path.join(prefix, "lib", "lean", "libleanrt.a")
    if funcs and os.path.exists(disc_path) and os.path.exists(rt_path):
        disc = json.load(open(disc_path))
        rt, _ = archive_functions(rt_path)
        rep["executables"] = scan_executables(prefix, funcs, rep.get("archive_version"), rt, disc,
                                              a.rc_test, cfuncs, cversion)
        flagged = {b for b, r in rep["executables"].items() if r["flagged"]}
        rep["flagged_executables"] = sorted(flagged)
        rep["known_old_now_clean"] = sorted(set(a.known_old) - flagged)
        if status == 0 and flagged - set(a.known_old):
            status = 3
        if status == 0 and rep["known_old_now_clean"]:
            status = 4

    if a.json:
        print(json.dumps(rep, indent=2))
    else:
        print("toolchain:", prefix)
        print("GMP linkage:", rep["linkage"], "(needed:", ", ".join(deps) + ")")
        if "archive" in rep:
            print("shipped archive: %s, __gmp_version %s" % (rep["archive"], rep["archive_version"]))
            print("GMP functions in libleanshared.so: %d compared, %d match, %d differ, %d not in archive"
                  % (rep["functions_compared"] + len(rep["not_in_archive"]), rep["functions_matched"],
                     len(rep["mismatched"]), len(rep["not_in_archive"])))
            print("matched code: %d bytes compared, %d relocation bytes masked"
                  % (rep["bytes_compared"], rep["bytes_masked"]))
        if "control" in rep:
            c = rep["control"]
            print("control %s (GMP %s): %d match, %d differ, %d not in archive -> %s"
                  % (c["archive"], c["version"], c["matched"], c["mismatched"], c["not_in_archive"],
                     "distinguishes" if c["distinguishes"] else "DOES NOT distinguish"))
        print("sticky reference counts in libleanshared.so (lean_inc_ref_huge_n exported):",
              rep["sticky_rc_symbol"])
        if "rc_test" in rep:
            print(rep["rc_test"])
        print("GMP version in libleanshared.so:", v or "unidentified",
              "(required >= %d.%d.%d)" % REQUIRED)
        for b, r in rep.get("executables", {}).items():
            print("bin/%s: own runtime%s; GMP %s (%d/%d discriminators%s); sticky counts %s%s%s"
                  % (b, ", stripped" if r["stripped"] else "", r["gmp"],
                     r["gmp_discriminators_found"], r["gmp_discriminators"],
                     ", control %d" % r["gmp_control_discriminators_found"]
                     if "gmp_control_discriminators_found" in r else "",
                     "yes" if r["sticky_rc"] else "NO",
                     " [" + r["rc_gdb"] + "]" if "rc_gdb" in r else "",
                     (" FLAGGED (known)" if b in a.known_old else " FLAGGED") if r["flagged"] else ""))
        for b in rep.get("known_old_now_clean", []):
            print("bin/%s is listed as known-old but is no longer flagged: update the assertion" % b)
    sys.exit(status)


if __name__ == "__main__":
    main()
