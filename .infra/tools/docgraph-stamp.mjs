// Role: records a document as checked against what it depends on (FUNCTIONS.md F10, staleness), and shows
//   what changed since it last was.
// Contract: `node .infra/tools/docgraph-stamp.mjs [--root DIR] PATH [PATH ...]` writes, for each PATH, the
//   current hash of every "Depends on" anchor in its header to the lock that infra.json's
//   `docgraph.stamps.lock` names (default docgraph.lock.json). `--why PATH` prints each stale anchor as it
//   was at its stamp (the newest committed version of the target whose hash matches) beside its current
//   text. `--rename OLD NEW` carries the lock's entries for a renamed file to its new path. Stamp only
//   after reading: a stamp is the session's claim that the dependent is in step.
// Invariant: writes only the lock file; reads git history only through `git log` and `git show`.
import { execFileSync } from "node:child_process";
import { existsSync, readFileSync } from "node:fs";
import { dirname, join, resolve } from "node:path";
import { fileURLToPath } from "node:url";
import { loadConfig } from "../lib/core.mjs";
import { frontMatter } from "../lib/headers.mjs";
import { anchorHash, anchorText, hash, readLock, split, writeLock } from "../lib/docstamp.mjs";

const args = process.argv.slice(2);
const at = args.indexOf("--root");
const root = at >= 0 ? resolve(args.splice(at, 2)[1]) : resolve(join(dirname(fileURLToPath(import.meta.url)), "../.."));
const cfg = loadConfig(root).checks?.docgraph || {};
const lockFile = join(root, cfg.stamps?.lock || "docgraph.lock.json");
const deps = (p) => { const fm = frontMatter(readFileSync(join(root, p), "utf8")); const v = fm?.fields["Depends on"]; return Array.isArray(v) ? v : v ? [v] : []; };
const git = (...a) => execFileSync("git", a, { cwd: root, encoding: "utf8", stdio: ["ignore", "pipe", "ignore"], maxBuffer: 1 << 28 });

if (args[0] === "--why") {
  const p = args[1], lock = readLock(lockFile);
  for (const anchor of deps(p)) {
    const was = lock[p]?.[anchor];
    if (was === anchorHash(root, anchor)) continue;
    const [t, frag] = split(anchor);
    console.log(`== ${p} depends on ${anchor}`);
    let found = null;
    for (const c of git("log", "--format=%h", "--", t).split("\n").filter(Boolean)) {
      let txt; try { txt = anchorText(git("show", `${c}:${t}`), t, frag); } catch { continue; }
      if (txt != null && hash(txt) === was) { found = [c, txt]; break; }
    }
    if (was == null) console.log("   never stamped");
    else if (found) console.log(`   as stamped (matches ${found[0]}):\n${found[1].trim()}\n   now:`);
    else console.log("   the stamped text is not in committed history; now:");
    console.log((existsSync(join(root, t)) ? anchorText(readFileSync(join(root, t), "utf8"), t, frag) ?? "(no such section)" : "(missing)").trim());
  }
} else if (args[0] === "--rename") {
  const [, from, to] = args, lock = readLock(lockFile), out = {};
  for (const [d, a] of Object.entries(lock))
    out[d === from ? to : d] = Object.fromEntries(Object.entries(a).map(([k, h]) => [split(k)[0] === from ? to + k.slice(from.length) : k, h]));
  writeLock(lockFile, out);
  console.log(`${from} -> ${to}: lock carried; rename it in every "Depends on" header that names it, then run the gate`);
} else {
  if (!args.length) { console.log("usage: docgraph-stamp.mjs [--root DIR] PATH ... | --why PATH | --rename OLD NEW"); process.exit(1); }
  const lock = readLock(lockFile);
  for (const p of args) {
    lock[p] = Object.fromEntries(deps(p).map((a) => [a, anchorHash(root, a)]).filter(([, h]) => h != null));
    console.log(`${p}: stamped against ${Object.keys(lock[p]).length} anchors`);
  }
  writeLock(lockFile, lock);
}
