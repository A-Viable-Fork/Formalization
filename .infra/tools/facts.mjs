// Role: writes the fact spans the facts check verifies (FUNCTIONS.md F25): every live span gets its fact's value now.
// Contract: `node .infra/tools/facts.mjs [--root DIR] [--check]` (in Repo-Infrastructure itself, `node
//   kit/tools/facts.mjs`). Reads `checks.facts` from infra.json, computes each fact, and rewrites each live span
//   `<!-- fact:NAME -->VALUE<!-- /fact -->` in the files the check scans, printing each change. Pinned spans
//   (`fact:NAME@REV`), literals and stamps are left as written: a past reading stays past, and only a reader can
//   move a stamp. --check writes nothing and exits 1 if any span would change. Exits 1 when a fact cannot be
//   computed or a span names no declared fact, after writing the rest; 2 on a malformed spec.
// Invariant: writes only the value between a live span's markers.
import { writeFileSync } from "node:fs";
import { join, resolve, dirname } from "node:path";
import { fileURLToPath } from "node:url";
import { loadConfig, listFiles, read } from "../lib/core.mjs";
import { factValue, specError, spans } from "../lib/facts.mjs";

const a = process.argv.slice(2), r = a.indexOf("--root"), check = a.includes("--check");
const root = resolve(r >= 0 ? a[r + 1] : join(dirname(fileURLToPath(import.meta.url)), "..", ".."));
const c = (loadConfig(root).checks || {}).facts;
const cfg = c && typeof c === "object" ? c : {};
const decl = cfg.facts || {};
for (const [n, s] of Object.entries(decl)) { const e = specError(s); if (e) { console.log(`ERROR fact ${n}: ${e}`); process.exit(2); } }
const values = {};
let bad = 0, changed = 0, files = 0;
for (const [n, s] of Object.entries(decl)) {
  const v = factValue(root, s);
  if (v.value !== undefined) values[n] = v.value;
  else { bad++; console.log(`FAIL fact ${n}: ${v.missing}`); }
}
for (const f of listFiles(root, { include: cfg.include || [], exclude: cfg.exclude || [] })) {
  const text = read(root, f);
  if (!text.includes("<!-- fact:")) continue;
  let out = "", at = 0, n = 0;
  for (const s of spans(text, f).found) {
    if (s.rev) continue;
    if (!(s.name in decl)) { bad++; console.log(`FAIL ${f}:${s.line}:${s.col}: span names fact "${s.name}", which infra.json does not declare`); continue; }
    if (!(s.name in values) || s.value === values[s.name]) continue;
    console.log(`${f}:${s.line}:${s.col}: ${s.name} ${s.value} -> ${values[s.name]}`);
    out += text.slice(at, s.start) + values[s.name]; at = s.end; n++;
  }
  if (!n) continue;
  changed += n; files++;
  if (!check) writeFileSync(join(root, f), out + text.slice(at));
}
console.log(`${check ? "would change" : "wrote"} ${changed} span(s) in ${files} file(s)${bad ? `; ${bad} failure(s)` : ""}`);
process.exit(bad || (check && changed) ? 1 : 0);
