// Role: draws the hand-graded sample for the map intake stress test: six mathematical homes per domain
//   D1 to D8 (no clones, no D9 contracts, no flagged entries), by a seeded generator, so the draw is
//   reproducible from the seed and the map's commit.
// Contract: node reports/intake/draw.mjs [MATH_MAP_DIR]. Prints the drawn entries as JSON lines.
import path from "node:path";
import { createRequire } from "node:module";
const require = createRequire(import.meta.url);
const dir = process.argv[2] || "/home/user/a-viable-fork/math_map";
const m = require(path.join(dir, "map.json"));
const SEED = 20261106, PER = 6;
let s = SEED >>> 0;
const rnd = () => { s = (s + 0x6d2b79f5) >>> 0; let t = s; t = Math.imul(t ^ (t >>> 15), t | 1); t ^= t + Math.imul(t ^ (t >>> 7), t | 61); return ((t ^ (t >>> 14)) >>> 0) / 4294967296; };
for (const d of ["D1", "D2", "D3", "D4", "D5", "D6", "D7", "D8"]) {
  const pool = m.entries.filter(e => e.domain === d && !e.origin.startsWith("clone") && !e.flag).sort((a, b) => a.id.localeCompare(b.id));
  const picked = new Set();
  while (picked.size < PER) picked.add(Math.floor(rnd() * pool.length));
  for (const i of [...picked].sort((a, b) => a - b)) {
    const e = pool[i];
    console.log(JSON.stringify({ id: e.id, origin: e.origin, name: e.name, kind: e.kind, tags: e.tags, description: e.description, input: e.input, output: e.output, preserved: e.preserved, broken: e.broken, complexity: e.complexity }));
  }
}
