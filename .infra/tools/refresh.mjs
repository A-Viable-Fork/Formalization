// Role: brings everything the tree generates up to date in one command (FUNCTIONS.md F8, F9, F25): the outputs
//   `freshness` declares, the fact spans, then the repository map, which describes them all.
// Contract: `node .infra/tools/refresh.mjs [--root DIR]` (in Repo-Infrastructure itself, `node kit/tools/refresh.mjs`).
//   Runs, from the root and in this order, each distinct command under `checks.freshness.outputs` (with a shell,
//   as the check runs it), `tools/facts.mjs` when `checks.facts` is enabled, and `tools/repo-map.mjs` when
//   `checks.repomap` is. A step that is not enabled is named and skipped. Every step runs even if one before it
//   failed; exits 1 if any did. Stamps are never moved: a stamp records a reading, which only a reader makes.
// Invariant: writes only what those generators write.
import { spawnSync } from "node:child_process";
import { join, resolve, dirname } from "node:path";
import { fileURLToPath } from "node:url";
import { loadConfig } from "../lib/core.mjs";

const HERE = dirname(fileURLToPath(import.meta.url));
const a = process.argv.slice(2), r = a.indexOf("--root");
const root = resolve(r >= 0 ? a[r + 1] : join(HERE, "..", ".."));
const checks = loadConfig(root).checks || {};
const on = (n) => checks[n] !== undefined && checks[n] !== false;
const steps = [];
if (on("freshness")) for (const c of new Set((checks.freshness.outputs || []).map((o) => o.command))) steps.push([c, { shell: true }, c]);
else steps.push([null, null, "freshness outputs (freshness not enabled)"]);
steps.push(on("facts") ? ["node", { args: [join(HERE, "facts.mjs"), "--root", root] }, "fact spans"] : [null, null, "fact spans (facts not enabled)"]);
steps.push(on("repomap") ? ["node", { args: [join(HERE, "repo-map.mjs"), "--root", root] }, "repository map"] : [null, null, "repository map (repomap not enabled)"]);
let failed = 0;
for (const [cmd, o, label] of steps) {
  if (!cmd) { console.log(`skip  ${label}`); continue; }
  const p = o.shell ? spawnSync(cmd, { cwd: root, shell: true, encoding: "utf8" }) : spawnSync(cmd, o.args, { cwd: root, encoding: "utf8" });
  const ok = p.status === 0;
  if (!ok) failed++;
  console.log(`${ok ? "ok   " : "FAIL "} ${label}`);
  for (const l of `${p.stdout || ""}${p.stderr || ""}`.trim().split("\n").filter(Boolean)) console.log(`      ${l}`);
}
process.exit(failed ? 1 : 0);
