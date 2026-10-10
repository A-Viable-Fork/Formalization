#!/usr/bin/env node
// Role: writes trusted-base/lean-audit.json, the axiom audit the kit's lean-audit check verifies, over every theorem a trusted-base node names.
// Contract: node scripts/lean-audit.mjs, where Lean is installed and the closed library is built; passes the names in NODES[].lean to node .infra/tools/lean-audit.mjs and exits with its code.
// Invariant: the declaration list comes from trusted-base/nodes.js, so a theorem a node names is audited without a second list to keep.
import { createRequire } from "node:module";
import { spawnSync } from "node:child_process";
const { NODES } = createRequire(import.meta.url)("../trusted-base/nodes.js");
const decls = [...new Set(NODES.flatMap((n) => n.lean || []))];
const r = spawnSync("node", [".infra/tools/lean-audit.mjs", "--decls", decls.join(",")], { stdio: "inherit" });
process.exit(r.status ?? 1);
