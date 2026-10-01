// Role: lands trusted-base receipts. For each {id, source, file, quote, note} in a JSON spec, finds
//   the quote exactly once in the landed file and appends a receipt with its offsets and the file's
//   hash to trusted-base/receipts.js.
// Contract: `node scripts/receipt.mjs spec.json`. Refuses (exit 1) if any quote is absent or
//   ambiguous, if an id already exists, or if the file's meta.json does not record its hash.
// Invariant: offsets are JavaScript string indices (UTF-16), the indices scripts/check.mjs checks.
import { existsSync, readFileSync, writeFileSync } from "node:fs";
import { createHash } from "node:crypto";
import { createRequire } from "node:module";
import { dirname, join } from "node:path";
import { fileURLToPath } from "node:url";

const ROOT = join(dirname(fileURLToPath(import.meta.url)), "..");
const require = createRequire(import.meta.url);
const RP = join(ROOT, "trusted-base/receipts.js");
const RECEIPTS = existsSync(RP) ? require(RP).RECEIPTS : [];
const spec = JSON.parse(readFileSync(process.argv[2], "utf8"));
const have = new Set(RECEIPTS.map((r) => r.id));
const out = [];
let bad = 0;
for (const s of spec) {
  const text = readFileSync(join(ROOT, s.file), "utf8");
  const sha = createHash("sha256").update(text).digest("hex");
  const meta = JSON.parse(readFileSync(join(ROOT, dirname(s.file), "meta.json"), "utf8"));
  if (!meta.files.some((f) => f.path === s.file && f.sha256 === sha)) { console.log("BAD meta hash", s.id); bad++; continue; }
  const first = text.indexOf(s.quote), second = first < 0 ? -1 : text.indexOf(s.quote, first + 1);
  if (first < 0 || second >= 0) { console.log(first < 0 ? "ABSENT" : "AMBIGUOUS", s.id, JSON.stringify(s.quote.slice(0, 60))); bad++; continue; }
  if (have.has(s.id)) { console.log("DUPLICATE", s.id); bad++; continue; }
  out.push({ id: s.id, source: s.source, file: s.file, sha256: sha, start: first, end: first + s.quote.length, quote: s.quote, note: s.note });
}
if (bad) { console.log(`receipt: ${bad} refused; nothing written`); process.exit(1); }
writeFileSync(RP,
  "// Role: receipts for the trusted-base map. Each binds a quote at UTF-16 offsets in a hashed landed source.\n" +
  "// Contract: exports RECEIPTS. Written by scripts/receipt.mjs; checked by scripts/check.mjs.\n" +
  "\"use strict\";\n\nconst RECEIPTS = " + JSON.stringify([...RECEIPTS, ...out], null, 2) + ";\n\nmodule.exports = { RECEIPTS };\n");
console.log(`receipt: landed ${out.length}`);
