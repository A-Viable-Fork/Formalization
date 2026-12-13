// Role: the banned-phrases list (FUNCTIONS.md F2). Flags a phrase the shared list in phrases.json, or the
//   repository's own entries, names, and says what to write instead.
// Contract: config `phrases: { include: [globs], exclude: [globs], verbatim: [globs], extra: [entries],
//   allow: [{ path, text, reason }] }`. Scans include (default every .md file) minus exclude and verbatim.
//   An entry is `{ id, status, pattern, use, why, ruling? }`; a hit of a ruled entry fails, a hit of a
//   proposed entry warns. An entry with `check` and no pattern points at another check and is not matched.
//   A hit is a mention, not a use, and passes: inside a quotation (straight or curly double quotes, or
//   backticks), or on a line saying the phrase is banned or replaced. An allow row passes a line of its
//   file containing its text; a row without a reason is an error. Reports file:line, the phrase, and the
//   replacement. Incremental (opts.only): scans only the changed files; the list is in the kit and the
//   repository's entries in infra.json, both in the gate's own fingerprint.
// Invariant: read-only. The mention rule follows A_Thermodynamic_Trap's scripts/depgraph.py superseded-
//   wording check (5209f0d), which flags wording a ruling replaced in that repository alone.
import { dirname, join } from "node:path";
import { fileURLToPath } from "node:url";
import { listFiles, read, result, readFileSync, scoped, scopeNote } from "../lib/core.mjs";

const HERE = dirname(fileURLToPath(import.meta.url));
export const LIST = JSON.parse(readFileSync(join(HERE, "..", "phrases.json"), "utf8")).entries;
const MENTION = /\b(banned|banning|rejected|cliche|instead of|in place of|replaced|supersed\w*|never write)\b/i;

function quoted(line, start, end) {
  const before = line.slice(0, start), after = line.slice(end);
  for (const q of ['"', "`"]) if (before.split(q).length % 2 === 0 && after.includes(q)) return true;
  return before.lastIndexOf("“") > before.lastIndexOf("”") && after.includes("”");
}

export default function phrases(root, cfg = {}, opts = {}) {
  const fails = [], warnings = [];
  const entries = [...LIST, ...(cfg.extra || [])];
  for (const e of entries) {
    if (!e.id || !e.use || !["ruled", "proposed"].includes(e.status)) fails.push(`entry ${e.id || "(no id)"}: needs id, use, and status ruled or proposed`);
    if (e.status === "ruled" && !e.ruling) fails.push(`entry ${e.id}: a ruled entry names its ruling`);
  }
  const allow = cfg.allow || [];
  for (const a of allow) if (!a.reason) fails.push(`allow ${a.path}: an exception carries its reason`);
  const active = entries.filter((e) => e.pattern).map((e) => ({ ...e, re: new RegExp(e.pattern, "gi") }));
  const all = listFiles(root, { include: cfg.include || ["**/*.md"], exclude: [...(cfg.exclude || []), ...(cfg.verbatim || [])] });
  const files = scoped(all, opts);
  for (const f of files) {
    read(root, f).split("\n").forEach((line, n) => {
      for (const e of active) {
        for (const m of line.matchAll(e.re)) {
          if (quoted(line, m.index, m.index + m[0].length) || MENTION.test(line)) continue;
          if (allow.some((a) => a.path === f && line.includes(a.text))) continue;
          const msg = `${f}:${n + 1}: "${m[0]}" (${e.id}, ${e.status}); write: ${e.use}`;
          (e.status === "ruled" ? fails : warnings).push(msg);
        }
      }
    });
  }
  const proposed = entries.filter((e) => e.status === "proposed").length;
  return result("phrases", fails, `${all.length} files, ${entries.length} entries, ${proposed} proposed${scopeNote(files, all, opts)}`, warnings);
}
phrases.incremental = true;
