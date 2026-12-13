// Role: stated facts stay true (FUNCTIONS.md F25). A value the tree can compute (a count, a version, the date a
//   file states) is declared once, and authored text carries it in a fact span the kit rewrites, so prose and
//   map descriptions follow the tree; a hand-written statement of it is checked against it; and a dated stamp
//   ("as of DATE") cannot sit over later dated work.
// Contract: config `facts: { facts: { NAME: spec }, include, exclude, live: [globs], stamps: [...], max_age_days,
//   today }`. Specs are lib/facts.mjs's (`{ from, count }`, `{ from, match }`, `{ files }`), each with an
//   optional `says`, a regular expression (or a list) whose group 1 states the value in prose ("(\\d+) claims").
//   Spans: in every text file git sees (narrowed by include and exclude), `<!-- fact:NAME -->VALUE<!-- /fact -->`
//   FAILs when VALUE is not NAME's value now; `node .infra/tools/facts.mjs` writes the values. A pinned span,
//   `<!-- fact:NAME@REV -->VALUE<!-- /fact -->`, records a reading at REV and is never rewritten: where REV is a
//   commit git holds, VALUE must be NAME's value at that commit; any other REV (a date, a commit this clone
//   lacks) is a note. A span naming no declared fact, an unclosed span, and a fact whose source is gone FAIL.
//   Examples inside backticks or a fenced block are not spans.
//   Literals: in files matching `live`, each match of a fact's `says` outside any span must state the value now,
//   or FAIL, naming the span to write (live) or to pin (a past value).
//   Stamps: each entry is a path, or `{ path, pattern }` (default `as of (\d{4}-\d{2}-\d{2})`). The first match is
//   the file's stamp; every ISO date elsewhere in the file that is later than the stamp and not after today
//   FAILs, since the file holds dated work its stamp does not cover. A date after today names the future and is
//   skipped until it passes, so a stamp can go stale with no commit. `max_age_days` warns on an older stamp.
//   `today` fixes the date (tests); the default is today's UTC date. A malformed spec is an ERROR.
// Invariant: read-only.
import { result, errored, listFiles, matcher, read } from "../lib/core.mjs";
import { factValue, specError, spans, masked, lineCol, isCommit, saysList } from "../lib/facts.mjs";

const DATE = /\b(\d{4}-\d{2}-\d{2})\b/g;
const STAMP = "as of (\\d{4}-\\d{2}-\\d{2})";
const days = (a, b) => Math.round((Date.parse(b) - Date.parse(a)) / 86400000);

export function stampFindings(root, entries = [], today, maxAge) {
  const fails = [], warnings = [];
  for (const e of entries) {
    const path = typeof e === "string" ? e : e.path;
    let re;
    try { re = new RegExp(typeof e === "string" || !e.pattern ? STAMP : e.pattern, "m"); } catch (x) { return { error: `stamp pattern for ${path}: ${x.message}` }; }
    let text;
    try { text = read(root, path); } catch { fails.push(`${path}: a stamped file that is missing`); continue; }
    const m = text.match(re);
    if (!m || !/^\d{4}-\d{2}-\d{2}$/.test(m[1] || "")) { fails.push(`${path}: no stamp (${re.source}) with a date in group 1`); continue; }
    const stamp = m[1], at = m.index + m[0].indexOf(stamp), [sl] = lineCol(text, at);
    const late = new Map();
    for (const d of text.matchAll(DATE)) {
      if (d.index === at || d[1] <= stamp || d[1] > today) continue;
      const [l] = lineCol(text, d.index);
      if (!late.has(l) || late.get(l) < d[1]) late.set(l, d[1]);
    }
    for (const [l, d] of late) fails.push(`${path}:${l}: dated ${d}, after the file's stamp ${stamp} (line ${sl}); read the file through and move the stamp, or date the section`);
    if (maxAge != null && days(stamp, today) > maxAge) warnings.push(`${path}: stamped ${stamp}, ${days(stamp, today)} days ago (max_age_days ${maxAge})`);
  }
  return { fails, warnings };
}

export default function facts(root, cfg = {}) {
  const decl = cfg.facts || {};
  for (const [n, s] of Object.entries(decl)) { const e = specError(s); if (e) return errored("facts", `fact ${n}: ${e}`); }
  const fails = [], warnings = [], notes = [], values = {};
  for (const [n, s] of Object.entries(decl)) {
    const v = factValue(root, s);
    if (v.value !== undefined) values[n] = v.value;
    else fails.push(`fact ${n}: ${v.missing}`);
  }
  const atRev = new Map();
  const valueAt = (n, rev) => { const k = `${n}@${rev}`; if (!atRev.has(k)) atRev.set(k, factValue(root, decl[n], rev)); return atRev.get(k); };
  const live = matcher(cfg.live || []);
  let nSpans = 0, nPinned = 0, nLit = 0;
  for (const f of listFiles(root, { include: cfg.include || [], exclude: cfg.exclude || [] })) {
    const text = read(root, f);
    const { found, unclosed } = text.includes("<!-- fact:") ? spans(text, f) : { found: [], unclosed: [] };
    for (const u of unclosed) fails.push(`${f}:${u.line}:${u.col}: a fact span with no "<!-- /fact -->" on its line`);
    for (const s of found) {
      const where = `${f}:${s.line}:${s.col}`;
      if (!(s.name in decl)) { fails.push(`${where}: span names fact "${s.name}", which infra.json does not declare`); continue; }
      if (!s.rev) {
        nSpans++;
        if (s.name in values && s.value !== values[s.name]) fails.push(`${where}: ${s.name} reads "${s.value}", the tree now gives "${values[s.name]}"; run node .infra/tools/facts.mjs`);
        continue;
      }
      nPinned++;
      if (!isCommit(root, s.rev)) { notes.push(`${where}: ${s.name} pinned at ${s.rev}, not a commit this clone holds; kept as written`); continue; }
      const v = valueAt(s.name, s.rev);
      if (v.value === undefined) fails.push(`${where}: ${s.name} at ${s.rev}: ${v.missing || v.error}`);
      else if (v.value !== s.value) fails.push(`${where}: ${s.name} pinned at ${s.rev} reads "${s.value}", the tree at ${s.rev} gives "${v.value}"`);
    }
    if (!live(f)) continue;
    const plain = masked(text, found);
    for (const [n, s] of Object.entries(decl)) {
      if (!(n in values)) continue;
      for (const m of saysList(s).flatMap((x) => [...plain.matchAll(new RegExp(x, "g"))])) {
        nLit++;
        const said = m[1] !== undefined ? m[1] : m[0];
        if (said === values[n]) continue;
        const [l, c] = lineCol(plain, m.index);
        fails.push(`${f}:${l}:${c}: "${m[0]}" states ${n} as ${said}, the tree now gives ${values[n]}; write <!-- fact:${n} -->${values[n]}<!-- /fact -->, or pin a past reading as <!-- fact:${n}@COMMIT -->${said}<!-- /fact -->`);
      }
    }
  }
  const today = cfg.today || new Date().toISOString().slice(0, 10);
  const st = stampFindings(root, cfg.stamps || [], today, cfg.max_age_days);
  if (st.error) return errored("facts", st.error);
  fails.push(...st.fails); warnings.push(...st.warnings);
  const r = result("facts", fails, `${Object.keys(decl).length} fact(s), ${nSpans} span(s), ${nPinned} pinned, ${nLit} literal(s) in live files, ${(cfg.stamps || []).length} stamp(s)`, warnings);
  r.notes = notes;
  r.values = values;
  return r;
}
