// Role: tallies the hand grades in reports/intake/sample.json for the map intake stress test.
// Contract: node reports/intake/tally.mjs. Prints item-code counts for preserved and broken, entry kinds
//   (what), and the share of entries carrying each flag.
import { readFileSync } from "node:fs";
const s = JSON.parse(readFileSync(new URL("./sample.json", import.meta.url), "utf8"));
const G = s.grades;
const count = (xs) => xs.reduce((c, x) => (c[x] = (c[x] || 0) + 1, c), {});
const P = G.flatMap(g => g.P), B = G.flatMap(g => g.B);
console.log("entries", G.length, "preserved items", P.length, "broken items", B.length);
console.log("preserved", count(P));
console.log("broken", count(B));
console.log("what", count(G.map(g => g.what)));
console.log("input precision", count(G.map(g => g.input)));
for (const f of ["hypMissing", "relations", "multiInput", "parameterized", "nonUnique", "partial", "dependentOutput", "duplicate", "imprecise", "creates", "quantitative", "purpose"])
  console.log(f.padEnd(16), G.filter(g => g[f]).length);
const ops = G.filter(g => g.what === "operation");
const pInv = P.filter(x => x === "INV").length;
console.log("preserved items that are object invariants", pInv, "of", P.length, `(${Math.round(100 * pInv / P.length)}%)`);
console.log("entries with any INT (either field)", G.filter(g => g.P.includes("INT") || g.B.includes("INT")).length);
console.log("entries whose broken is only REP/VAG/NONE", G.filter(g => g.B.length && g.B.every(x => ["REP", "VAG", "NONE"].includes(x))).length);
console.log("operations", ops.length);
