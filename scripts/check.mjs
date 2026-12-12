// Role: checks the trusted-base map and renders TRUSTED-BASE.md.
// Contract: `node scripts/check.mjs` rewrites TRUSTED-BASE.md; `--check` fails (exit 1) if it is stale.
//   Either way it fails on: a receipt whose file hash differs from meta.json or whose quote is not at
//   its offsets; a node or bug citing an unknown receipt, node or status; a parent cycle; a receipt
//   cited nowhere; a pinned receipt whose source is not the pinned commit; an inventory that does not
//   name the pinned commit; a root node whose stated status is better than any member of its floor (the
//   weakest statuses in its subtree under a partial order, rendered beside each node's own status).
import { readFileSync, writeFileSync, existsSync, readdirSync, statSync } from "node:fs";
import { createHash } from "node:crypto";
import { createRequire } from "node:module";
import { dirname, join } from "node:path";
import { fileURLToPath } from "node:url";

const ROOT = join(dirname(fileURLToPath(import.meta.url)), "..");
const require = createRequire(import.meta.url);
const { RECEIPTS } = require("../trusted-base/receipts.js");
const { NODES } = require("../trusted-base/nodes.js");
const { BUGS } = require("../trusted-base/bugs.js");
const INV = JSON.parse(readFileSync(join(ROOT, "trusted-base/kernel-inventory.json"), "utf8"));
const TOOLCHAIN = readFileSync(join(ROOT, "lean-toolchain"), "utf8").trim();
const STATUSES = ["proved", "redundant", "receipted", "assumed", "open"];
// A root may state the incomparable pair as its status [ruling: operator, 2026-12-11; F24].
const PAIR = "redundant + receipted";
const members = (status) => (status === PAIR ? ["redundant", "receipted"] : [status]);
const err = [];

const R = new Map();
for (const r of RECEIPTS) {
  if (R.has(r.id)) err.push(`duplicate receipt ${r.id}`);
  R.set(r.id, r);
  const p = join(ROOT, r.file);
  if (!existsSync(p)) { err.push(`${r.id}: missing ${r.file}`); continue; }
  const text = readFileSync(p, "utf8");
  const sha = createHash("sha256").update(text).digest("hex");
  const meta = JSON.parse(readFileSync(join(dirname(p), "meta.json"), "utf8"));
  if (sha !== r.sha256 || !meta.files.some((f) => f.path === r.file && f.sha256 === sha)) err.push(`${r.id}: hash mismatch for ${r.file}`);
  if (text.slice(r.start, r.end) !== r.quote) err.push(`${r.id}: quote not at offsets`);
}
// Closed-library theorem names, for nodes marked proved. CI's lake check establishes that they compile
// with only the standard axioms; this check establishes that the cited names exist there.
const leanFiles = (d) => readdirSync(d).flatMap((f) => { const p = join(d, f); return statSync(p).isDirectory() ? leanFiles(p) : p.endsWith(".lean") ? [p] : []; });
const closed = [join(ROOT, "Formalization.lean"), ...leanFiles(join(ROOT, "Formalization"))].map((f) => readFileSync(f, "utf8")).join("\n");
// Trusted challenges (scripts/gold.sh): every proved-node theorem is stated in challenges/ and judged
// by challenges/comparator.json, with no definition holes (a hole's body would be the solution's).
const chDir = join(ROOT, "challenges");
const chSrc = leanFiles(join(chDir, "Challenges")).map((f) => readFileSync(f, "utf8")).join("\n");
const chCfg = JSON.parse(readFileSync(join(chDir, "comparator.json"), "utf8"));
if ((chCfg.definition_names ?? []).length) err.push("challenges/comparator.json: definition holes are not allowed");
if (readFileSync(join(chDir, "lean-toolchain"), "utf8").trim() !== TOOLCHAIN) err.push("challenges/lean-toolchain differs from lean-toolchain");
const N = new Map(NODES.map((n) => [n.id, n]));
const cited = new Set();
for (const n of NODES) {
  if (n.status === PAIR) { if (n.parent !== null) err.push(`${n.id}: only a root may state ${PAIR}`); }
  else if (!STATUSES.includes(n.status)) err.push(`${n.id}: unknown status ${n.status}`);
  if (n.parent !== null && !N.has(n.parent)) err.push(`${n.id}: unknown parent ${n.parent}`);
  for (const k of n.receipts) { if (!R.has(k)) err.push(`${n.id}: unknown receipt ${k}`); cited.add(k); }
  if (n.status === "proved" && !(n.lean?.length)) err.push(`${n.id}: proved without Lean theorems`);
  for (const t of n.lean ?? []) {
    const ns = t.split("."), last = ns.pop();
    if (!new RegExp(`theorem\\s+${last.replace(/[.*+?^${}()|[\]\\]/g, "\\$&")}(?![\\w'])`).test(closed) || !closed.includes(`namespace ${ns.join(".")}`))
      err.push(`${n.id}: Lean theorem ${t} not found in the closed library`);
    if (n.status === "proved") {
      if (!chCfg.theorem_names.includes(t)) err.push(`${n.id}: ${t} is not judged by challenges/comparator.json`);
      if (!new RegExp(`theorem\\s+${last.replace(/[.*+?^${}()|[\]\\]/g, "\\$&")}(?![\\w'])`).test(chSrc) || !chSrc.includes(`namespace ${ns.join(".")}`))
        err.push(`${n.id}: ${t} has no challenge in challenges/Challenges`);
    }
  }
  const seen = new Set([n.id]);
  for (let p = n.parent; p; p = N.get(p)?.parent) { if (seen.has(p)) { err.push(`${n.id}: parent cycle`); break; } seen.add(p); }
}
// Floor [ruling: operator, 2026-12-11; Repo-Infrastructure FUNCTIONS.md F24]: a node's own status says how its
// own claim is checked; its floor is the weakest status anywhere in its subtree, itself included. The order is
// partial [ruling: operator, 2026-12-11]: proved above redundant and receipted, both above assumed, assumed above
// open. Redundant and receipted are incomparable (a bug shared by every checker against a wrong source), so a
// subtree whose weakest statuses are both has both as its floor, rendered "redundant + receipted". A root
// (parent null) must be no better than every member of its floor: for each member, one of the root's own
// statuses equals it or is weaker. A root may state the pair itself [ruling: operator, 2026-12-11]; stating
// either member alone over a pair floor fails, since each overclaims on the other's failure mode.
const LEVEL = { proved: 0, redundant: 1, receipted: 1, assumed: 2, open: 3 };
const FLOOR = new Map();
const floorOf = (n, path = new Set()) => {
  if (FLOOR.has(n.id)) return FLOOR.get(n.id);
  if (path.has(n.id)) return members(n.status); // a parent cycle, reported above
  path.add(n.id);
  const all = new Set(members(n.status));
  for (const c of NODES.filter((m) => m.parent === n.id)) for (const s of floorOf(c, path)) all.add(s);
  path.delete(n.id);
  const known = [...all].filter((s) => s in LEVEL);
  const low = Math.max(...known.map((s) => LEVEL[s]));
  const f = known.length ? STATUSES.filter((s) => all.has(s) && LEVEL[s] === low) : members(n.status);
  FLOOR.set(n.id, f);
  return f;
};
const floorText = (id) => FLOOR.get(id).join(" + ");
for (const n of NODES) {
  const f = floorOf(n);
  const own = members(n.status).filter((s) => s in LEVEL);
  if (n.parent === null && own.length && !f.every((m) => own.some((s) => s === m || LEVEL[s] > LEVEL[m])))
    err.push(`${n.id}: root states ${n.status} but its floor is ${floorText(n.id)}`);
}
for (const b of BUGS) {
  if (!N.has(b.node)) err.push(`${b.id}: unknown node ${b.node}`);
  for (const k of [...b.receipts, ...(b.pinned ? [b.pinned] : [])]) { if (!R.has(k)) err.push(`${b.id}: unknown receipt ${k}`); cited.add(k); }
  if (b.pinned && R.has(b.pinned) && !R.get(b.pinned).source.startsWith(`lean4-${INV.commit.slice(0, 7)}`))
    err.push(`${b.id}: pinned receipt ${b.pinned} is not from the pinned commit`);
}
for (const k of R.keys()) if (!cited.has(k)) err.push(`receipt ${k} is cited by no node or bug`);
if (!TOOLCHAIN.endsWith(INV.tag)) err.push(`lean-toolchain ${TOOLCHAIN} does not match inventory tag ${INV.tag}`);

// Render.
const q = (k) => { const r = R.get(k); return r ? `${k}` : `${k} (missing)`; };
const lines = (p) => INV.files.filter((f) => f.path.startsWith(p)).reduce((a, f) => a + f.lines, 0);
const out = [];
out.push("# Trusted base", "",
  "Generated by `scripts/check.mjs` from `trusted-base/`. Do not edit by hand.", "",
  `Toolchain: \`${TOOLCHAIN}\`, commit \`${INV.commit}\`. Kernel source: ${lines("src/kernel")} lines in src/kernel, ${lines("src/runtime")} in src/runtime (\`trusted-base/kernel-inventory.json\`). ${RECEIPTS.length} receipts from ${new Set(RECEIPTS.map((r) => r.source)).size} sources.`, "",
  "Statuses: **proved** (a machine-checked proof covers it), **redundant** (independent checkers; failure needs a shared bug), **receipted** (sources, not re-derived), **assumed** (no check available), **open** (known gap). A node's **floor** is the weakest status in its subtree, itself included: own status says how the node's claim is checked, the floor how far a result resting on it can be trusted. Proved ranks above redundant and receipted, both above assumed, assumed above open; redundant and receipted do not compare, so a subtree whose weakest are both shows both (redundant + receipted), and a root may state that pair as its status.", "");
const shown = NODES.some((n) => n.status === PAIR) ? [...STATUSES, PAIR] : STATUSES;
const counts = Object.fromEntries(shown.map((s) => [s, NODES.filter((n) => n.status === s).length]));
out.push("| Status | Nodes |", "|---|---|", ...shown.map((s) => `| ${s} | ${counts[s]} |`), "");
const order = [];
const visit = (n) => { order.push(n); for (const c of NODES.filter((m) => m.parent === n.id)) visit(c); };
for (const n of NODES.filter((n) => n.parent === null)) visit(n);
out.push("| Node | Status | Floor |", "|---|---|---|", ...order.map((n) => `| ${n.id} | ${n.status} | ${floorText(n.id)} |`), "");
out.push("## Nodes", "");
const kids = (id) => NODES.filter((n) => n.parent === id);
const walk = (n, depth) => {
  out.push(`${"#".repeat(Math.min(3 + depth, 6))} ${n.id}: ${n.title}`, "",
    `**Status:** ${n.status}. **Floor:** ${floorText(n.id)}. **Claim:** ${n.claim}`, "", n.residual, "",
    `Receipts: ${n.receipts.map(q).join(", ")}.`, "");
  if (n.lean?.length) out.push(`Lean: ${n.lean.map((t) => "`" + t + "`").join(", ")}.`, "");
  const bs = BUGS.filter((b) => b.node === n.id);
  if (bs.length) out.push(`Bugs: ${bs.map((b) => b.id).join(", ")}.`, "");
  for (const c of kids(n.id)) walk(c, depth + 1);
};
for (const n of NODES.filter((n) => n.parent === null)) walk(n, 0);
out.push("## Bug ledger", "",
  "| Bug | Class | Node | What | Fixed | Caught by | Present at pin |", "|---|---|---|---|---|---|---|",
  ...BUGS.map((b) => `| ${b.id} (${b.refs.join(", ")}) | ${b.cls} | ${b.node} | ${b.what} | ${b.fixed} | ${b.caught} | ${b.pinned ?? "not checked"} |`), "");
out.push("## Receipts", "");
for (const r of RECEIPTS) out.push(`**${r.id}** (${r.source}, \`${r.file}\` [${r.start}, ${r.end})): "${r.quote.replace(/\s+/g, " ")}" ${r.note}`, "");
const text = out.join("\n");

const target = join(ROOT, "TRUSTED-BASE.md");
if (process.argv.includes("--check")) {
  if (!existsSync(target) || readFileSync(target, "utf8") !== text) err.push("TRUSTED-BASE.md is stale; run node scripts/check.mjs");
} else writeFileSync(target, text);
if (err.length) { for (const e of err) console.log("FAIL", e); process.exit(1); }
console.log(`check: ${RECEIPTS.length} receipts, ${NODES.length} nodes, ${BUGS.length} bugs; ok`);
