// Role: corpus measurements for the map intake stress test (reports/2026-11-06-map-intake-stress.md).
//   Reads Math_Map's map.json and counts what its free-text fields carry that no structured field does:
//   inline hypotheses, quantitative and probabilistic claims, intertwining relations inside "preserved",
//   relations between entries stated only in prose, and fields that carry no information.
// Contract: node reports/intake/measure.mjs [MATH_MAP_DIR] [--json]. Prints counts; --json prints them as JSON.
//   Regex counts are recall-oriented leads (inferred), not grades; the hand-graded sample is in sample.json.
import path from "node:path";
import { createRequire } from "node:module";
const require = createRequire(import.meta.url);
const dir = process.argv.find((a, i) => i >= 2 && !a.startsWith("--")) || "/home/user/a-viable-fork/math_map";
const m = require(path.join(dir, "map.json"));
const E = m.entries;
const CORE = ["description", "input", "output", "preserved", "broken"];
const pointer = /^(see\b|same\b|same as\b|n\/a$|depends$|unknown$)/i;
const out = { entries: E.length, builtFrom: m.builtFrom };

// Entries whose content is their own (not a clone pointer, not a D9 contract): the mathematical homes.
const homes = E.filter(e => !e.origin.startsWith("clone") && e.domain !== "D9");
out.homes = homes.length;

// 1. Field shape: words per field, and fields that are a pointer or empty.
out.fieldWords = {};
out.pointerFields = {};
for (const f of CORE.concat(["complexity"])) {
  const w = homes.map(e => (e[f] || "").split(/\s+/).filter(Boolean).length).sort((a, b) => a - b);
  out.fieldWords[f] = { median: w[w.length >> 1], p10: w[Math.floor(w.length * 0.1)], p90: w[Math.floor(w.length * 0.9)] };
  out.pointerFields[f] = homes.filter(e => pointer.test((e[f] || "").trim()) || !(e[f] || "").trim()).length;
}
// Items per preserved/broken field, split on commas and semicolons.
const items = s => (s || "").split(/[;,]\s*/).map(x => x.trim()).filter(Boolean);
out.items = {
  preserved: homes.reduce((n, e) => n + items(e.preserved).length, 0),
  broken: homes.reduce((n, e) => n + items(e.broken).length, 0),
};

// 2. Constant or near-constant fields.
const distinct = f => new Set(E.map(e => e[f])).size;
out.distinctStatus = distinct("status");
out.complexityNA = homes.filter(e => /^(n\/a|depends|set-theoretic|see\b)/i.test((e.complexity || "").trim())).length;

// 3. Hypotheses stated inline, against the structured conditions overlay.
const hyp = /\b(if|when|whenever|provided|assuming|assume[sd]?|only if|iff|unless|under|requires?|must be|for (?:all|every|any)|given that|as long as)\b/i;
out.hypothesesInline = {};
for (const f of CORE) out.hypothesesInline[f] = homes.filter(e => hyp.test(e[f] || "")).length;
out.hypothesesAnyField = homes.filter(e => CORE.some(f => hyp.test(e[f] || ""))).length;
out.conditionsOverlay = E.filter(e => e.conditions).length;

// 4. Quantitative and probabilistic content.
const quant = /(O\(|≤|≥|<=|>=|\bepsilon\b|ε|\bdelta\b|δ|\bat most\b|\bat least\b|\bbound(?:ed)?\b|\berror\b|\bapprox|≈|~|\brate\b|\bconstant\b)/i;
const prob = /(probabilit|w\.h\.p|with high prob|\bexpected\b|\bexpectation\b|\brandom|\bstochastic|almost surely|\ba\.s\.|in distribution)/i;
out.quantitative = homes.filter(e => CORE.some(f => quant.test(e[f] || ""))).length;
out.probabilistic = homes.filter(e => CORE.some(f => prob.test(e[f] || ""))).length;

// 5. Intertwining relations ("convolution -> multiplication") inside preserved, broken or description.
const intertwine = /(\w[\w\s'-]*)\s*(?:->|→|↦|<->|↔|\bbecomes\b|\bturns into\b|\bmaps to\b|\bgoes to\b|\binto\b(?=\s+\w+\s*$))\s*(\w[\w\s'-]*)/i;
const arrow = /(->|→|<->|↔|\bbecomes\b|\bturns? (?:\w+ )?into\b|\bmaps? \w+ to\b|\bgoes to\b|\bcorresponds? to\b|\bintertwin)/i;
out.intertwiningInPreserved = homes.filter(e => arrow.test(e.preserved || "")).length;
out.intertwiningAnywhere = homes.filter(e => CORE.some(f => arrow.test(e[f] || ""))).length;
out.intertwiningExamples = homes.filter(e => arrow.test(e.preserved || "")).slice(0, 12).map(e => `${e.id} ${e.name}: ${e.preserved}`);

// 6. Relations between entries stated only in prose.
const rel = {
  inverse: /\binverse of\b|\binverts?\b|\bundoes\b|\binverse to\b/i,
  dual: /\bdual (?:of|to)\b|\bdually\b/i,
  specialCase: /\bspecial case\b|\bparticular case\b|\bspeciali[sz]ation\b/i,
  generalizes: /\bgenerali[sz]e?s?\b|\bgenerali[sz]ation\b/i,
  analogue: /\banalog(?:ue)?\b|\bcounterpart\b/i,
  variant: /\bvariant\b|\bversion of\b|\bmodified\b/i,
  discretization: /\bdiscrete (?:version|analog)|\bdiscreti[sz]/i,
  limit: /\blimit of\b|\bin the limit\b|\bcontraction\b|\bas \w+ (?:goes|tends) to\b/i,
  adjoint: /\badjoint\b|\badjunction\b/i,
  composite: /\bfollowed by\b|\bthen applies\b|\bcomposite of\b|\bcomposition of\b/i,
};
out.proseRelations = {};
for (const [k, r] of Object.entries(rel)) out.proseRelations[k] = homes.filter(e => r.test(e.description || "") || r.test(e.name || "")).length;
out.proseRelationsAny = homes.filter(e => Object.values(rel).some(r => r.test(e.description || "") || r.test(e.name || ""))).length;

// Named pairs: "X" and "Inverse X" both present as homes, linked by nothing but the name.
const byName = new Map(homes.map(e => [e.name.toLowerCase().replace(/\s+/g, " ").trim(), e]));
const inversePairs = [];
for (const e of homes) {
  const mm = e.name.match(/^inverse\s+(.*)$/i);
  if (mm && byName.has(mm[1].toLowerCase().trim())) inversePairs.push([byName.get(mm[1].toLowerCase().trim()).id, e.id]);
}
out.inverseNamePairs = inversePairs.length;
out.inverseNamePairsExamples = inversePairs.slice(0, 10);

// Mentions of another home's name (at least two words, to avoid false friends) in a description.
const longNames = homes.filter(e => e.name.split(/\s+/).length >= 2 && e.name.length >= 10)
  .map(e => [e.id, new RegExp("\\b" + e.name.replace(/[.*+?^${}()|[\]\\]/g, "\\$&") + "\\b", "i")]);
let mentionEdges = 0; const mentioning = new Set();
for (const e of homes) for (const [id, r] of longNames) if (id !== e.id && r.test(e.description || "")) { mentionEdges++; mentioning.add(e.id); }
out.nameMentionEdges = mentionEdges;
out.entriesMentioningAnother = mentioning.size;

// 7. Formula-bearing descriptions.
const formula = /(=|\\int|\bint_|\bsum\b|∑|∫|\^\{|_\{|\bdet\b|\bexp\(|e\^)/;
out.descriptionsWithFormula = homes.filter(e => formula.test(e.description || "")).length;

// 8. Structured overlay coverage.
out.overlay = {
  namedInvariants: E.filter(e => e.invariants).length,
  actsOn: E.filter(e => e.actsOn).length,
  conditions: E.filter(e => e.conditions).length,
  counterexamples: E.filter(e => (e.counterexamples || []).length).length,
  formal: E.filter(e => e.formal).length,
  lean: E.filter(e => e.lean).length,
};
out.kinds = {}; for (const e of homes) out.kinds[e.kind] = (out.kinds[e.kind] || 0) + 1;

if (process.argv.includes("--json")) console.log(JSON.stringify(out, null, 1));
else for (const [k, v] of Object.entries(out)) console.log(k.padEnd(28), typeof v === "object" ? JSON.stringify(v) : v);
