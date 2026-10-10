#!/usr/bin/env node
// Role: runs every step of .github/workflows/check.yml on this machine, so a commit is checked without spending Actions minutes.
// Contract: node scripts/ci-local.mjs [--job map|lean|gold] [--list]; exit 0 when every step passes, 1 when one fails.
// Invariant: steps are read from the workflow itself, never copied, so a step added to CI runs here too. Runner setup steps
//   (elan install, apt, sysctl, GITHUB_OUTPUT) are skipped; the challenge and gold jobs run as one isolated
//   `GOLD_REV=WORKTREE scripts/gold.sh`, which exports from a copy holding only challenges/ as the challenge job does.
import { readFileSync, mkdtempSync } from "node:fs";
import { spawnSync } from "node:child_process";
import { tmpdir, homedir } from "node:os";
import { join } from "node:path";

const args = process.argv.slice(2);
const only = args.includes("--job") ? args[args.indexOf("--job") + 1] : null;
const list = args.includes("--list");

// A minimal reader for this workflow's shape: jobs at two spaces, steps as "- name:" / "- run:" / "- uses:" at six.
function readSteps(text) {
  const lines = text.split("\n");
  const jobs = [];
  let job = null, step = null, block = null, inJobs = false;
  for (const line of lines) {
    if (line === "jobs:") { inJobs = true; continue; }
    if (block) {
      if (line.trim() === "" || line.startsWith(" ".repeat(block.indent))) {
        block.lines.push(line.slice(block.indent));
        continue;
      }
      step.run = block.lines.join("\n").trimEnd();
      block = null;
    }
    let m;
    if (inJobs && (m = line.match(/^  ([A-Za-z0-9_-]+):\s*$/))) {
      job = { id: m[1], steps: [] };
      jobs.push(job);
      continue;
    }
    if (!job) continue;
    if ((m = line.match(/^      - (name|uses|run|id):\s*(.*)$/))) {
      step = { name: null, run: null, uses: null };
      job.steps.push(step);
    } else if (!(m = line.match(/^        (name|uses|run|id):\s*(.*)$/))) {
      continue;
    }
    const [, key, value] = m;
    if (key === "run" && value === "|") block = { indent: 10, lines: [] };
    else if (key !== "id") step[key] = value;
  }
  if (block) step.run = block.lines.join("\n").trimEnd();
  return jobs;
}

const setup = /GITHUB_PATH|GITHUB_OUTPUT|apt-get|sysctl|bwrap --ro-bind|needs\.challenge/;
const jobs = readSteps(readFileSync(".github/workflows/check.yml", "utf8"));
const plan = [];
for (const job of jobs) {
  if (job.id === "challenge") continue;
  if (job.id === "gold") {
    plan.push({ job: "gold", name: "challenge export from challenges/ only, then lake comparator --challenge-from-export --paranoid and negative controls", run: 'GOLD_REV=WORKTREE scripts/gold.sh "$RUNNER_TEMP/gold"' });
    continue;
  }
  for (const s of job.steps) {
    if (!s.run || setup.test(s.run)) continue;
    plan.push({ job: job.id, name: s.name ?? s.run.split("\n")[0], run: s.run });
  }
}
const steps = plan.filter((s) => !only || s.job === only);
if (list) {
  for (const s of steps) console.log(`${s.job}: ${s.name}`);
  process.exit(0);
}
if (steps.length === 0) {
  console.error(`no steps for job ${only}`);
  process.exit(1);
}

const temp = mkdtempSync(join(tmpdir(), "ci-local-"));
const env = { ...process.env, RUNNER_TEMP: temp, PATH: `${join(homedir(), ".elan/bin")}:${process.env.PATH}` };
const results = [];
for (const s of steps) {
  const t0 = Date.now();
  console.log(`\n=== ${s.job}: ${s.name}`);
  const r = spawnSync("bash", ["-eo", "pipefail", "-c", s.run], { stdio: ["ignore", "pipe", "pipe"], env, maxBuffer: 1 << 30 });
  const out = (r.stdout?.toString() ?? "") + (r.stderr?.toString() ?? "");
  const ok = r.status === 0;
  if (!ok) console.log(out.split("\n").slice(-40).join("\n"));
  const secs = Math.round((Date.now() - t0) / 1000);
  console.log(`${ok ? "PASS" : "FAIL"} (${secs} s)`);
  results.push({ ...s, ok, secs });
}
const failed = results.filter((r) => !r.ok);
console.log(`\nci-local: ${results.length} steps, ${failed.length} failed; scratch ${temp}`);
for (const f of failed) console.log(`  FAIL ${f.job}: ${f.name}`);
process.exit(failed.length ? 1 : 0);
