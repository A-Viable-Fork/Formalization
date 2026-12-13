// Role: the document graph (FUNCTIONS.md F10). Documents carry a typed front-matter header, and every
//   dependency is declared from both ends, so a document that others rely on cannot change unnoticed.
// Contract: config `docgraph: { include: [globs], exclude: [globs], fields: [...], types: [...] }`.
//   Default include `docs/**/*.md`; default fields Type, Purpose, Depends on, Depended on by. Each
//   included document must have the header with every field (types, when given, limits Type). Each
//   "Depends on" target must exist; when the target is an included document, it must list this one under
//   "Depended on by", and the reverse. Targets outside the included set (a trellis, a README) need only
//   exist. Paths are relative to the repository root. After A-Viable-Fork/epitrellis
//   scripts/verify-docs.py and epistack build/check-docs.mjs.
//   Staleness (0.9.0, opt-in): with `stamps: { lock = "docgraph.lock.json" }`, a "Depends on" target may
//   name one section (`path#§Heading`), and the lock records each target's hash as it stood when the
//   dependent was last checked against it (`node .infra/tools/docgraph-stamp.mjs PATH`). A target that
//   changed since fails its dependent as stale, and an edge never stamped fails, until a session reads the
//   change, brings the dependent in step and stamps it. Hashes read Markdown as prose (lib/docstamp.mjs).
// Invariant: read-only.
import { existsSync } from "node:fs";
import { join } from "node:path";
import { listFiles, read, result } from "../lib/core.mjs";
import { frontMatter } from "../lib/headers.mjs";
import { anchorHash, readLock, split } from "../lib/docstamp.mjs";

const FIELDS = ["Type", "Purpose", "Depends on", "Depended on by"];
const list = (v) => (Array.isArray(v) ? v : v ? [v] : []);
export default function docgraph(root, cfg = {}) {
  const docs = listFiles(root, { ext: /\.md$/, include: cfg.include || ["docs/**/*.md"], exclude: cfg.exclude || [] });
  const fields = cfg.fields || FIELDS;
  const fails = [], H = new Map();
  for (const d of docs) {
    const fm = frontMatter(read(root, d));
    if (!fm) { fails.push(`${d}: no front-matter header`); continue; }
    for (const f of fields) if (!(f in fm.fields)) fails.push(`${d}: header lacks "${f}"`);
    if (cfg.types && fm.fields.Type && !cfg.types.includes(fm.fields.Type)) fails.push(`${d}: Type "${fm.fields.Type}" not in ${cfg.types.join(", ")}`);
    H.set(d, { on: list(fm.fields["Depends on"]), by: list(fm.fields["Depended on by"]) });
  }
  let edges = 0, stale = 0;
  const lock = cfg.stamps ? readLock(join(root, cfg.stamps.lock || "docgraph.lock.json")) : null;
  for (const [d, h] of H) {
    for (const anchor of h.on) {
      edges++;
      const [t] = split(anchor);
      if (!existsSync(join(root, t))) { fails.push(`${d}: depends on ${t}, which does not exist`); continue; }
      if (H.has(t) && !H.get(t).by.includes(d)) fails.push(`${d}: depends on ${t}, which does not list it under "Depended on by"`);
      if (!lock) continue;
      const now = anchorHash(root, anchor), was = lock[d]?.[anchor];
      if (now == null) fails.push(`${d}: depends on ${anchor}, which names no section of ${t}`);
      else if (was == null) fails.push(`${d}: depends on ${anchor}, never stamped; check it, then stamp ${d}`);
      else if (was !== now) { stale++; fails.push(`${d}: STALE against ${anchor} (changed since ${d} was last checked); --why ${d}`); }
    }
    for (const s of h.by) {
      if (!existsSync(join(root, s))) fails.push(`${d}: depended on by ${s}, which does not exist`);
      else if (H.has(s) && !H.get(s).on.some((a) => split(a)[0] === d)) fails.push(`${d}: claims ${s} depends on it, but ${s} does not say so`);
    }
  }
  return result("docgraph", fails, `${docs.length} documents, ${H.size} with headers, ${edges} dependency edges${lock ? `, ${stale} stale` : ""}`);
}
