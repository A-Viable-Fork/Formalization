# Which GMP the installed toolchain runs on

Date: 2026-10-02. Closes the sub-gap left open in TB-RUNTIME: "the installed binary does not expose its GMP version, so the build requirement is receipted but the binary is not checked." Tool: `scripts/gmp-version.py` (with `scripts/gmp-discriminators.json`). Data: `reports/gmp/`.

## Question

The fix for #14833 is a build rule: GMP 6.3.0 is required unless `FORCE_GMP` is set (K065, K066). Does the binary we run actually contain GMP 6.3.0? And is the sticky reference-count fix for #14838 (K064) in the binary, not just in the header?

## The toolchain is the official build

The release tarball `lean-4.35.0-rc3-linux.tar.zst` was downloaded from the official release URL and extracted. All 17,931 files and links are identical to the installed `~/.elan/toolchains/leanprover--lean4---v4.35.0-rc3`. `lean --version` reports commit 470d5ce, the pin. Hashes are in `reports/gmp/toolchain.sha256`.

Limit: the GitHub API and release page were blocked here, so the tarball's sha256 (`1526de16...3997`) was not compared with a published digest. The claim rests on the official download URL over TLS through the session proxy.

## How GMP is linked

- **No dynamic GMP.** `ldd` and the ELF `DT_NEEDED` entries of `bin/lean` and `lib/lean/libleanshared.so` name no libgmp. `bin/lean`, `leanchecker`, `leanexport`, `lake` and `leanc` get GMP through `libleanshared.so`.
- **Static, without a version string.** `libleanshared.so` defines 506 GMP functions. It does not contain `__gmp_version`, because a static link pulls in only the referenced objects and nothing references `version.o`. So the version cannot be read with `strings` or called through gdb.
- **The archive it links from ships with it.** `lib/libgmp.a` is in the toolchain, and its `version.o` holds `__gmp_version` = `6.3.0`.

## Method

The script reads ELF directly, using only the Python standard library.

For `libleanshared.so`:
1. It takes every GMP function defined in the library.
2. It compares each one, byte for byte, with the function of the same name in the shipped `libgmp.a`.
3. Bytes that the linker rewrites (relocations, plus the two opcode bytes that GOTPCRELX relaxation may change) are masked out.

For stripped or statically linked executables, it searches the file for each function's code, with the same mask. The functions it searches for are the 188 whose code differs between the official 6.3.0 and 6.1.2 archives (`scripts/gmp-discriminators.json`, regenerated with `--derive`).

**Control.** v4.33.0 is the last release before the fix. Its official tarball ships `libgmp.a` 6.1.2.

## Results

| Binary | GMP | Evidence | Sticky counts (#14838) |
|---|---|---|---|
| `libleanshared.so` (`lean`, `leanchecker`, the default and paranoid Lean kernels via lake) | **6.3.0** | 506/506 functions match the shipped 6.3.0 archive (274,777 bytes compared, 12,532 masked). Against 6.1.2, 92 differ and 103 are absent. | **present**: exports `lean_inc_ref_huge_n`; the C test passes |
| `bin/leanchecker-paranoid` (stripped) | **6.3.0** | 90 of 188 discriminators found in their 6.3.0 form, 0 in their 6.1.2 form | present (the code pattern of `lean_inc_ref_huge_n`) |
| `bin/lean4lean` | **6.3.0** | 494/494 GMP symbols match the 6.3.0 archive; 84 discriminators found, 0 in 6.1.2 form | **present**: symbol, and the gdb test passes |
| `bin/con-leche` | **6.1.2** | 0 discriminators in 6.3.0 form, 81 in 6.1.2 form; all 420 GMP symbols match the 6.1.2 archive byte for byte | **absent**: no `lean_inc_ref_huge_n`; under gdb, a drop moved a sticky count (-1610612736 to -1610612735) |
| `bin/con-ron`, `bin/nanoda_bin` | none | Rust; bignums from `num-bigint` | n/a |
| v4.33.0 `libleanshared.so` (control) | 6.1.2 | 420/420 match its own 6.1.2 archive; 86 differ from 6.3.0 | absent; the C test fails |

The C test (`--rc-test`) builds against `libleanshared.so` with the toolchain's `leanc`, and the script confirms that the runtime functions come from the shared library. The test sets an object's count just below `INT_MAX` and calls the shipped `lean_inc_ref_huge_n`; the count must freeze in the sticky range. It then calls `lean_dec_ref_cold` on that object and on a thread-shared count at `LEAN_RC_STICKY_DROP`; neither count may change. On v4.33.0 the drop moves the count and the overflow path does not exist.

A one-off scan of `con-leche` against the runtime archive `libleanrt.a` points the same way. It finds 199 runtime functions in their v4.33.0 form and 0 in their v4.35.0-rc3 form, and its strings name `leanprover/lean4:v4.33.0`. So `con-leche` was built on the v4.33.0 runtime and bundled unchanged.

## Verdicts

- **The official kernel's GMP is 6.3.0: confirmed.** All 506 GMP functions in `libleanshared.so` match the shipped 6.3.0 archive, and the 6.1.2 control is told apart. This closes the TB-RUNTIME sub-gap for the Lean kernels (default and paranoid), `leanchecker` and the export path.
- **Sticky counts are in the shipped runtime: confirmed by behavior.** The out-of-line paths in `libleanshared.so` freeze an overflowing count and leave a sticky count alone. The inline fast paths are compiled into each caller from `lean.h` and are not tested in the binary. Their source is receipted (K064).
- **`FORCE_GMP` builds: distinguishable by code, not by a marker.** No flag, string or `config.h` define records `FORCE_GMP`. Such a build would show up as one of three things:
  - a dynamic libgmp, whose version string the script reads;
  - GMP functions that do not match the shipped archive (exit 2);
  - a shipped archive older than 6.3.0 (exit 1).
  A build that set `FORCE_GMP` against a 6.3.0 GMP is indistinguishable, and harmless.
- **New finding: one of the six paranoid kernels runs on the pre-fix runtime.** The official v4.35.0-rc3 tarball bundles `con-leche`, which `lake check --paranoid` and `lake comparator --paranoid` both run (`reports/smoke/check.log`). It statically links GMP 6.1.2 and a runtime without sticky counts, which are the two runtime defects exploited in August. Because the paranoid gate needs every kernel to accept, this does not weaken any single acceptance. It does weaken TB-INDEP: con-leche is not an independent runtime witness against the #14833 and #14838 classes, so for those classes the gate rests on the other five kernels. Not yet reported upstream; that needs the user's go-ahead (CONTRACT.md, Accountability).

## CI

`.github/workflows/check.yml` runs `python3 scripts/gmp-version.py --rc-test --known-old con-leche`. It fails in these cases:
- `libleanshared.so` stops matching a GMP of at least 6.3.0;
- the rc test fails;
- any other bundled executable is flagged;
- con-leche stops being flagged (exit 4: update the assertion).

The CI runner has no gdb by default, so con-leche is flagged there by the missing symbol and the discriminators alone.

## Limits

- **Trust in the shipped archive.** The identification trusts that the shipped `libgmp.a` labelled 6.3.0 is GMP 6.3.0. It was not rebuilt from GMP's source, because a rebuild would not be byte-identical. The 6.1.2 control shows that the comparison can tell the two versions apart. It does not authenticate the archive.
- **Unverified tarball digest.** The tarball hash was not checked against a published digest (see above).
- **Inline paths untested.** The sticky-count check covers only the exported cold paths.
- **One platform.** Only the Linux x86-64 release was checked.

## Draft TB-RUNTIME text (for the coordinator)

Status stays open; the GMP sub-gap is closed for the official kernel, and a new residual appears under TB-INDEP.

> Two proofs of False went through the runtime: reference-count overflow (#14838) and GMP 6.1.2 (#14833). Both fixes are present at the pin (sticky counts; the build requires GMP 6.3.0 unless FORCE_GMP is set) and in the installed binary, which is the official v4.35.0-rc3 tarball file for file. libleanshared.so, which the lean, leanchecker and the default and paranoid kernels run on, links GMP statically and carries no version string, but all 506 of its GMP functions match the shipped 6.3.0 archive byte for byte outside relocations, where the v4.33.0 (6.1.2) archive differs; its exported sticky-count paths freeze an overflowing count in a C test (scripts/gmp-version.py, in CI; reports/2026-10-02-gmp-binary.md). FORCE_GMP leaves no marker, so it is checked by code, not by flag. One bundled paranoid kernel, con-leche, is built on the v4.33.0 runtime: GMP 6.1.2 and no sticky counts. It cannot weaken an acceptance, since the gate needs all six kernels, but it is not an independent witness against these two classes (TB-INDEP). Open: the shipped archive is trusted to be GMP 6.3.0 (not rebuilt from source), the inline count paths are not tested in the binary, and the tarball digest was not compared with a published one. Checkers outside the Lean runtime (nanoda) catch this class. GMP is in the closed proofs' trusted base: 11819 kernel-side GMP calls, all on the small-number path (Nat.gcd and 2^32), plus 28683 in export parsing and 757 at startup (reports/2026-10-02-kernel-feature-profile.md). The kernel-side calls all came from omega. Since the closed library was rewritten without it, the kernel makes none while checking it; export parsing still makes 19430 (reports/2026-10-02-omega-free-test.md, addendum).

Suggested TB-INDEP addition: "con-leche, one of the six kernels the paranoid gate runs, is bundled built on the v4.33.0 runtime (GMP 6.1.2, no sticky counts; reports/2026-10-02-gmp-binary.md), so against the #14833 and #14838 classes the gate's independence rests on the other five."
