// Role: a repository's own flags (FUNCTIONS.md F26). Reads Repo-Infrastructure's reports/attention.json, the
//   flags the latest consistency scan raised, and shows this repository the entries under its own name.
// Contract: config `attention: { repo, file, warn }`.
//   - repo: this repository's key in attention.json, matched without regard to case (default: the name at the
//     end of the origin remote's url, else the root directory's name).
//   - Source, the first that exists: `file` (a path to an attention.json, relative to the root); the tree's own
//     reports/attention.json when the tree is Repo-Infrastructure (it holds kit/VERSION and no infra.lock.json);
//     --anchor DIR's reports/attention.json; with --online, reports/attention.json at the default branch of
//     CANONICAL (lib/anchor.mjs), fetched at depth 1 with that one file's contents. Offline with none of these,
//     the summary says the flags were not read, and the output stays one line.
//   - Each flag is a note: its kind, the date it started, its reason and its next step. With `warn: true` each
//     is a warning instead. A source that cannot be reached is a note; one that does not parse, or is not
//     `attention/1`, is a warning.
//   Never fails: a flag is a proposal for the owner to rule, not a finding against the tree. Runs by default.
// Invariant: read-only; writes only a temporary repository it removes.
import { existsSync, mkdtempSync, rmSync } from "node:fs";
import { execFileSync } from "node:child_process";
import { tmpdir } from "node:os";
import { basename, join, resolve } from "node:path";
import { result, readFileSync } from "../lib/core.mjs";
import { CANONICAL } from "../lib/anchor.mjs";

const SCHEMA = "attention/1";
const PATH = "reports/attention.json";
const git = (cwd, ...a) => execFileSync("git", a, { cwd, stdio: ["ignore", "pipe", "pipe"], timeout: 30000,
  maxBuffer: 1 << 26, env: { ...process.env, GIT_TERMINAL_PROMPT: "0" } }).toString();
const why = (e) => ((e.stderr || "").toString().trim().split("\n").pop() || e.message).slice(0, 200);

export function repoName(root) {
  try {
    const url = git(root, "remote", "get-url", "origin").trim();
    const m = url.match(/([^/:]+?)(\.git)?\/?$/);
    if (m) return m[1];
  } catch { /* no git, or no origin */ }
  return basename(resolve(root));
}

// Reads attention.json from the canonical remote's default branch without its other blobs.
export function fetchAttention(url = CANONICAL) {
  const tmp = mkdtempSync(join(tmpdir(), "infra-attention-"));
  try {
    git(tmp, "init", "-q");
    git(tmp, "fetch", "-q", "--depth", "1", "--filter=blob:none", url, "HEAD");
    return { ok: true, text: git(tmp, "show", `FETCH_HEAD:${PATH}`), where: `${PATH} at the default branch of Repo-Infrastructure` };
  } catch (e) {
    return { ok: false, reason: why(e) };
  } finally {
    rmSync(tmp, { recursive: true, force: true });
  }
}

function source(root, cfg, opts) {
  if (cfg.file) {
    const p = join(root, cfg.file);
    return existsSync(p) ? { ok: true, text: readFileSync(p, "utf8"), where: cfg.file } : { ok: false, reason: `${cfg.file} is missing` };
  }
  const own = join(root, PATH);
  if (existsSync(own) && existsSync(join(root, "kit", "VERSION")) && !existsSync(join(root, "infra.lock.json")))
    return { ok: true, text: readFileSync(own, "utf8"), where: PATH };
  if (opts.anchor && existsSync(join(opts.anchor, PATH)))
    return { ok: true, text: readFileSync(join(opts.anchor, PATH), "utf8"), where: `${PATH} in ${opts.anchor}` };
  if (opts.online) return (opts.fetchAttention || fetchAttention)();
  return { ok: false, offline: true, reason: "offline; run with --online, or --anchor DIR naming a clone of Repo-Infrastructure" };
}

export default function attention(root, cfg = {}, opts = {}) {
  const name = cfg.repo || repoName(root);
  const src = source(root, cfg, opts);
  if (src.offline) return result("attention", [], `flags for ${name} not read (offline)`);
  if (!src.ok) return { ...result("attention", [], `flags for ${name} not read`), notes: [`not read: ${src.reason}`] };
  let doc;
  try { doc = JSON.parse(src.text); } catch (e) {
    return result("attention", [], `flags for ${name} not read`, [`${src.where} does not parse: ${e.message}`]);
  }
  if (!doc || doc.schema !== SCHEMA || typeof doc.repos !== "object")
    return result("attention", [], `flags for ${name} not read`, [`${src.where} is not ${SCHEMA}`]);
  const key = Object.keys(doc.repos).find((k) => k.toLowerCase() === name.toLowerCase());
  const flags = key ? doc.repos[key] : [];
  const lines = flags.map((f) => `${f.kind || "flag"} since ${f.since || "?"}: ${f.reason || ""}${f.next ? `. Next: ${f.next}` : ""}`);
  const from = `scan of ${doc.generated || "an unstated date"}`;
  const summary = flags.length ? `${flags.length} flag${flags.length === 1 ? "" : "s"} for ${key} (${from})` : `no flags for ${name} (${from})`;
  return cfg.warn ? result("attention", [], summary, lines) : { ...result("attention", [], summary), notes: lines };
}
