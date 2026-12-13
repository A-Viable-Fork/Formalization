// Role: the pin lock format (FUNCTIONS.md F6): its shape, its canonical hash, and the online anchor of a
//   pinned commit. Shared by checks/pins.mjs and tools/pins-convert.mjs.
// Contract: a pin lock is JSON:
//     { "format": "pins/1", "note"?: text, "pins": [pin], "hash"?: sha256 }
//   pin: { "id", "repo": "owner/name" (or a longer path, such as host/owner/name), "commit": 40 hex (7 to 39 is an abbreviation, warned), "date":
//     "YYYY-MM-DD" | null (the commit's committer day, UTC), "read"?: "YYYY-MM-DD" (the day the pin was
//     taken), "url"?, "branch"?, "role"?, "status"?, "version"?, "submodule"?: a gitlink path in this tree,
//     "into"?: a directory every file of which is a copy this pin lists, "paths"?: [path], "extra"?: {} }
//   path: { "path": the file in the pinned repository, "copy"?: where this tree holds it, "sha256"?: the
//     hash of the copy, or with no copy of the file at the commit, "diverges"?: { "change", "rationale" },
//     "note"? }. A copy carries its sha256; a divergence carries a copy. `extra` holds what a converted
//     lock carried that this format has no field for, and nothing reads it.
//   validate(lock) returns { fails, warnings } about shape alone. canonical(v) and lockHash(lock) are
//   Atlas tools/canonical.mjs's form (keys sorted, no whitespace), the hash over the lock without "hash".
//   anchor(url, commit) fetches one commit shallowly, without blobs where the server allows, into a
//   temporary repository and returns { status: "confirmed" | "missing" | "unreachable", day, blob(path),
//   done() }; blob(path) returns the file's bytes at the commit or null.
// Invariant: read-only on the consumer's tree; anchor() writes only in a temporary directory, removed by
//   done().
import { mkdtempSync, rmSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { spawnSync } from "node:child_process";
import { sha256 } from "./core.mjs";

export const FORMAT = "pins/1";
const HEX40 = /^[0-9a-f]{40}$/, HEXSHORT = /^[0-9a-f]{7,39}$/, HEX64 = /^[0-9a-f]{64}$/, DAY = /^\d{4}-\d{2}-\d{2}$/;
const REPO = /^[A-Za-z0-9_.-]+(\/[A-Za-z0-9_.-]+)+$/, ID = /^[A-Za-z0-9][A-Za-z0-9_.:-]*$/;
const PIN_KEYS = ["id", "repo", "commit", "date", "read", "url", "branch", "role", "status", "version", "submodule", "into", "paths", "extra"];
const PATH_KEYS = ["path", "copy", "sha256", "diverges", "note"];
const rel = (p) => typeof p === "string" && p.length > 0 && !p.startsWith("/") && !p.split("/").includes("..");

export function canonical(v) {
  if (v === null) return "null";
  if (Array.isArray(v)) return `[${v.map(canonical).join(",")}]`;
  if (typeof v === "object") return `{${Object.keys(v).sort().map((k) => `${JSON.stringify(k)}:${canonical(v[k])}`).join(",")}}`;
  if (typeof v === "number" && !Number.isFinite(v)) throw new Error(`non-finite number ${v}`);
  return JSON.stringify(v);
}
export const lockHash = (lock) => { const { hash, ...rest } = lock; return sha256(canonical(rest)); };

export function validate(lock) {
  const fails = [], warnings = [];
  if (!lock || typeof lock !== "object" || Array.isArray(lock)) return { fails: ["the lock is not a JSON object"], warnings };
  if (lock.format !== FORMAT) fails.push(`format is ${JSON.stringify(lock.format)}, not "${FORMAT}"`);
  for (const k of Object.keys(lock)) if (!["format", "note", "pins", "hash"].includes(k)) fails.push(`unknown top-level key "${k}"`);
  if (!Array.isArray(lock.pins)) return { fails: [...fails, "pins is not a list"], warnings };
  if (lock.hash !== undefined) {
    if (!HEX64.test(lock.hash || "")) fails.push("hash is not 64 lowercase hex");
    else if (lockHash(lock) !== lock.hash) fails.push(`hash is stale: recorded ${lock.hash.slice(0, 12)}, computed ${lockHash(lock).slice(0, 12)}`);
  }
  const ids = new Set(), copies = new Map();
  lock.pins.forEach((p, i) => {
    const at = `pins[${i}]${p && p.id ? ` (${p.id})` : ""}`;
    if (!p || typeof p !== "object") { fails.push(`${at}: not an object`); return; }
    for (const k of Object.keys(p)) if (!PIN_KEYS.includes(k)) fails.push(`${at}: unknown key "${k}" (carry it under extra)`);
    if (!ID.test(p.id || "")) fails.push(`${at}: id is missing or not a slug`);
    else if (ids.has(p.id)) fails.push(`${at}: duplicate id`);
    else ids.add(p.id);
    if (!REPO.test(p.repo || "")) fails.push(`${at}: repo is not owner/name (or a longer path)`);
    if (HEXSHORT.test(p.commit || "")) warnings.push(`${at}: commit ${p.commit} is abbreviated; record the full 40-hex commit so it can be anchored online`);
    else if (!HEX40.test(p.commit || "")) fails.push(`${at}: commit is not lowercase hex`);
    if (p.date !== null && !DAY.test(p.date || "")) fails.push(`${at}: date is YYYY-MM-DD or null`);
    if (p.read !== undefined && !DAY.test(p.read)) fails.push(`${at}: read is YYYY-MM-DD`);
    for (const k of ["url", "branch", "role", "status", "version"]) if (p[k] !== undefined && typeof p[k] !== "string") fails.push(`${at}: ${k} is text`);
    if (p.submodule !== undefined && !rel(p.submodule)) fails.push(`${at}: submodule is a relative path`);
    if (p.into !== undefined && !rel(p.into)) fails.push(`${at}: into is a relative directory`);
    if (p.extra !== undefined && (typeof p.extra !== "object" || p.extra === null || Array.isArray(p.extra))) fails.push(`${at}: extra is an object`);
    if (p.paths === undefined) return;
    if (!Array.isArray(p.paths)) { fails.push(`${at}: paths is a list`); return; }
    p.paths.forEach((e, j) => {
      const w = `${at} paths[${j}]`;
      if (!e || typeof e !== "object") { fails.push(`${w}: not an object`); return; }
      for (const k of Object.keys(e)) if (!PATH_KEYS.includes(k)) fails.push(`${w}: unknown key "${k}"`);
      if (!rel(e.path)) fails.push(`${w}: path is a relative path in the pinned repository`);
      if (e.copy !== undefined) {
        if (!rel(e.copy)) fails.push(`${w}: copy is a relative path in this tree`);
        else if (copies.has(e.copy)) fails.push(`${w}: copy ${e.copy} is also listed by ${copies.get(e.copy)}`);
        else copies.set(e.copy, at);
        if (e.sha256 === undefined) fails.push(`${w}: a copy carries its sha256`);
      }
      if (e.sha256 !== undefined && !HEX64.test(e.sha256)) fails.push(`${w}: sha256 is not 64 lowercase hex`);
      if (e.diverges !== undefined) {
        if (e.copy === undefined) fails.push(`${w}: a divergence is of a copy`);
        if (!e.diverges || typeof e.diverges.change !== "string" || typeof e.diverges.rationale !== "string") fails.push(`${w}: diverges states its change and rationale`);
      }
    });
  });
  return { fails, warnings };
}

const git = (args, cwd) => spawnSync("git", args, { cwd, encoding: "buffer", timeout: 300000, maxBuffer: 1 << 30, env: { ...process.env, GIT_TERMINAL_PROMPT: "0" } });
const text = (r) => (r.stderr || "").toString().trim().split("\n").pop();

export function anchor(url, commit) {
  const dir = mkdtempSync(join(tmpdir(), "infra-pins-"));
  const done = () => rmSync(dir, { recursive: true, force: true });
  git(["init", "-q"], dir);
  git(["remote", "add", "origin", url], dir);
  git(["config", "remote.origin.promisor", "true"], dir);
  git(["config", "remote.origin.partialclonefilter", "blob:none"], dir);
  const ls = git(["ls-remote", "origin", "HEAD"], dir);
  if (ls.status !== 0) return { status: "unreachable", detail: text(ls), done };
  const f = git(["fetch", "-q", "--depth=1", "--filter=blob:none", "origin", commit], dir);
  if (f.status !== 0) return { status: "missing", detail: text(f), done };
  const log = git(["log", "-1", "--format=%H %cI", "FETCH_HEAD"], dir).stdout.toString().trim().split(" ");
  if (log[0] !== commit) return { status: "missing", detail: `fetched ${log[0]}`, done };
  const blob = (p) => { const r = git(["cat-file", "blob", `${commit}:${p}`], dir); return r.status === 0 ? r.stdout : null; };
  return { status: "confirmed", day: new Date(log[1]).toISOString().slice(0, 10), blob, done };
}

// Where a pin is fetched from: its url, else https://REPO when the repo's first segment is a host (has a
// dot), else BASE/REPO.
export const urlOf = (p, base = "https://github.com") => p.url || (p.repo.split("/")[0].includes(".") ? `https://${p.repo}` : `${base.replace(/\/+$/, "")}/${p.repo}`);
