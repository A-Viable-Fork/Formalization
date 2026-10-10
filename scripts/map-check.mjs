#!/usr/bin/env node
// Role: the kit's local check for the trusted-base map: runs `node scripts/check.mjs --check` (receipts, nodes, bugs, pins, TRUSTED-BASE.md current) and passes its exit code on.
// Contract: node scripts/map-check.mjs; exit 0 on pass, 1 on a failure check.mjs reports.
// Invariant: read-only; the kit runs local checks without arguments, and check.mjs without --check would rewrite TRUSTED-BASE.md.
import { spawnSync } from "node:child_process";
const r = spawnSync("node", ["scripts/check.mjs", "--check"], { stdio: "inherit" });
process.exit(r.status === 0 ? 0 : 1);
