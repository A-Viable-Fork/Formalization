// Role: misalignment leads for the map intake stress test. Lists landed entries whose name shares no
//   content word with any of their own fields, the signature of a name paired with another entry's row.
// Contract: node reports/intake/misalign.mjs [MATH_MAP_DIR] [--json]. A lead is inferred, never a flag;
//   the report records which leads were read and what each turned out to be.
import path from "node:path";
import { createRequire } from "node:module";
const require = createRequire(import.meta.url);
const dir = process.argv.find((a, i) => i >= 2 && !a.startsWith("--")) || "/home/user/a-viable-fork/math_map";
const m = require(path.join(dir, "map.json"));
const flagged = new Set(require(path.join(dir, "mapfill/flags.js")).FLAGS.map(f => f.id));
const STOP = new Set("transformation transform transforms construction operation operator map mapping method process the and of a an to for in on by with from via into as or its is are be function functions set sets".split(" "));
const stem = w => w.toLowerCase().replace(/[^a-z0-9]/g, "").replace(/(ization|isation|ations|ation|ings|ing|ies|es|s|al|ic|ed)$/, "");
const toks = s => new Set((s || "").split(/[^A-Za-z0-9]+/).map(stem).filter(w => w.length >= 3 && !STOP.has(w)));
const rows = [];
for (const e of m.entries) {
  if (e.origin !== "map" || e.domain === "D9") continue;
  const nt = toks(e.name);
  if (!nt.size) continue;
  const body = toks([e.description, e.input, e.output, e.preserved, e.broken].join(" "));
  // Prefix match, so "contract" meets "contraction" and "Fourier" meets "Fourier's".
  const hit = [...nt].some(w => [...body].some(b => b.startsWith(w.slice(0, 5)) || w.startsWith(b.slice(0, 5)) && b.length >= 5));
  if (!hit) rows.push({ id: e.id, name: e.name, flagged: flagged.has(e.id), description: e.description });
}
const byDomain = {};
for (const e of m.entries) if (e.origin === "map" && e.domain !== "D9") byDomain[e.domain] = byDomain[e.domain] || { landed: 0, leads: 0 };
for (const e of m.entries) if (e.origin === "map" && e.domain !== "D9") byDomain[e.domain].landed++;
for (const r of rows) byDomain[r.id.slice(0, 2)].leads++;
if (process.argv.includes("--json")) console.log(JSON.stringify({ byDomain, rows }, null, 1));
else {
  console.log(byDomain);
  for (const r of rows) console.log(`${r.id}${r.flagged ? " [flagged]" : ""} ${r.name} :: ${r.description.slice(0, 110)}`);
}
