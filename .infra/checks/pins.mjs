// Role: the pin check (FUNCTIONS.md F6): every pin of another repository in the lock is well formed,
//   every copy this tree holds matches its recorded hash, and, with --online, every pinned commit exists
//   upstream, on its recorded day, with the recorded files. Generalized from A-Viable-Fork/physics
//   build/check-substrate.mjs and build/check-math-map.mjs, A-Viable-Fork/Atlas tools/lock.mjs, and the
//   kit's own check of infra.lock.json.
// Contract: opt-in, `checks.pins` in infra.json: { "lock": "pins.lock.json" (default), "base":
//   "https://github.com" (where owner/name resolves when a pin gives no url and its repo names no host), "online": "best-effort"
//   (default) | "required" }. The lock's format is lib/pins.mjs's (pins/1).
//   Offline it fails on: a lock that breaks the format, or whose "hash" is stale; a copy that is missing
//   or whose sha256 differs; a file under a pin's "into" directory that no path of the pin lists as its
//   copy; a "submodule" whose gitlink in the index is not at the pin's commit. An abbreviated commit is a
//   warning. A missing lock is an ERROR.
//   With --online, each distinct (url, commit) is fetched once, shallow and without blobs where the server
//   allows: a commit the repository does not have fails; a recorded date other than the commit's
//   committer day (UTC) fails; a path with a sha256 that is absent at the commit, or whose bytes there
//   hash otherwise, fails, unless the path declares a divergence (then the same hash there is a warning:
//   a divergence that does not diverge). A repository that cannot be reached is a warning, or a failure
//   with "online": "required". An abbreviated commit is not fetched.
// Invariant: read-only on the tree; hashes are recomputed from disk every run; online fetches go to a
//   temporary directory, removed after each commit.
import { existsSync, statSync } from "node:fs";
import { join, resolve } from "node:path";
import { execFileSync } from "node:child_process";
import { result, errored, sha256, readFileSync, listFiles } from "../lib/core.mjs";
import { validate, anchor, urlOf } from "../lib/pins.mjs";

const gitlink = (root, p) => {
  try { const out = execFileSync("git", ["ls-files", "-s", "--", p], { cwd: root, stdio: ["ignore", "pipe", "ignore"] }).toString().trim(); const m = out.match(/^160000 ([0-9a-f]{40}) /); return m ? m[1] : null; }
  catch { return null; }
};

export default async function pins(root, cfg = {}, opts = {}) {
  const lockPath = cfg.lock || "pins.lock.json";
  const mode = cfg.online || "best-effort";
  if (!["best-effort", "required"].includes(mode)) return errored("pins", `checks.pins.online is "${mode}"; use "best-effort" or "required"`);
  if (!existsSync(resolve(root, lockPath))) return errored("pins", `no ${lockPath}; write it with .infra/tools/pins-convert.mjs, or set checks.pins.lock`);
  let lock;
  try { lock = JSON.parse(readFileSync(resolve(root, lockPath), "utf8")); } catch (e) { return errored("pins", `${lockPath}: not JSON (${e.message})`); }
  const v = validate(lock);
  const F = v.fails.map((f) => `${lockPath}: ${f}`), W = v.warnings.map((w) => `${lockPath}: ${w}`);
  if (F.length) return result("pins", F, "the lock is malformed", W);
  let held = 0;
  for (const p of lock.pins) {
    for (const e of p.paths || []) {
      if (e.copy === undefined) continue;
      held++;
      const abs = join(root, e.copy);
      if (!existsSync(abs) || !statSync(abs).isFile()) { F.push(`${e.copy}: the copy of ${p.id}:${e.path} is missing`); continue; }
      const h = sha256(readFileSync(abs));
      if (h !== e.sha256) F.push(`${e.copy}: hash ${h.slice(0, 12)} differs from the lock's ${e.sha256.slice(0, 12)} (${p.id}:${e.path}${e.diverges ? ", a declared divergence, re-record its hash" : ""})`);
    }
    if (p.into) {
      const listed = new Set((p.paths || []).map((e) => e.copy));
      const dir = p.into.replace(/\/+$/, "");
      for (const f of listFiles(root, { ext: /./, include: [`${dir}/**`] })) if (!listed.has(f)) F.push(`${f}: under ${p.id}'s into (${dir}/) and listed as no copy`);
    }
    if (p.submodule) {
      const at = gitlink(root, p.submodule);
      if (!at) F.push(`${p.submodule}: ${p.id} names it as a submodule, and the index holds no gitlink there`);
      else if (!at.startsWith(p.commit)) F.push(`${p.submodule}: submodule at ${at.slice(0, 12)}, ${p.id} pins ${p.commit.slice(0, 12)}`);
    }
  }
  let anchored = 0;
  if (opts.online) {
    const groups = new Map();
    for (const p of lock.pins) {
      if (!/^[0-9a-f]{40}$/.test(p.commit)) continue;
      const k = `${urlOf(p, cfg.base)} ${p.commit}`;
      groups.set(k, [...(groups.get(k) || []), p]);
    }
    for (const [k, ps] of groups) {
      const [url, commit] = k.split(" ");
      const a = anchor(url, commit);
      try {
        const ids = ps.map((p) => p.id).join(", ");
        if (a.status === "unreachable") { (mode === "required" ? F : W).push(`${ids}: ${url} unreachable (${a.detail}); not anchored`); continue; }
        if (a.status === "missing") { F.push(`${ids}: ${url} has no commit ${commit} (${a.detail})`); continue; }
        anchored++;
        for (const p of ps) {
          if (p.date && p.date !== a.day) F.push(`${p.id}: recorded date ${p.date}, the commit's committer day is ${a.day}`);
          for (const e of p.paths || []) {
            if (e.sha256 === undefined) continue;
            const b = a.blob(e.path);
            if (b === null) { F.push(`${p.id}:${e.path}: absent at ${commit.slice(0, 7)}`); continue; }
            const same = sha256(b) === e.sha256;
            if (e.diverges && same) W.push(`${p.id}:${e.path}: declared a divergence, and matches the commit`);
            else if (!e.diverges && !same) F.push(`${p.id}:${e.path}: at ${commit.slice(0, 7)} it hashes ${sha256(b).slice(0, 12)}, the lock records ${e.sha256.slice(0, 12)}`);
          }
        }
      } finally { a.done(); }
    }
  }
  const n = lock.pins.length;
  return result("pins", F, `${n} pin${n === 1 ? "" : "s"}, ${held} copies${opts.online ? `, ${anchored} commits anchored` : ""}`, W);
}
