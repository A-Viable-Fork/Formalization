// Role: CI run locally (FUNCTIONS.md F1): reads the repository's GitHub Actions workflows and runs, on this
//   machine, each step it can run, naming each step it skips and why, so a check listed only as a CI step is
//   not left unrun when CI is not. Taken from Formalization's scripts/ci-local.mjs (5fbd701), made general.
// Contract: config `"local-ci": { workflows = [".github/workflows/*.yml", ".github/workflows/*.yaml"],
//   events = ["push", "pull_request"], only = [job ids], jobs: { "<id>": false | { name, run } },
//   skip: [{ match, reason }], env: {}, path: [dirs], timeout_ms = 1800000, dry_run = false }`. Off by
//   default: it runs only when infra.json names it. A workflow runs when its `on` names one of `events`.
//   Steps run in workflow order, job by job, each as `bash --noprofile --norc -eo pipefail -c RUN` (GitHub's
//   bash), from the root or the step's working-directory, with the workflow's, job's and step's literal `env`,
//   then `env` here, RUNNER_TEMP set to a fresh directory, `path` prepended to PATH (`~` is the home
//   directory), and INFRA_LOCAL_CI set to the root, under which a nested run of this check on the same root passes
//   without running anything (a step that runs the gate, or a test of another tree, still runs).
//   `jobs.<id>: false` skips a job; `{ name, run }` runs that command in place of its steps. A step is skipped,
//   with its reason as a note, when it: is an action (`uses:`); is conditional (`if:`); has a shell other than
//   bash or sh; holds a workflow expression (`${{`) the runner fills in; writes the runner's files
//   (GITHUB_PATH, GITHUB_ENV, GITHUB_OUTPUT, GITHUB_STEP_SUMMARY); installs as root (sudo, apt-get); runs the
//   gate itself (.infra/run.mjs, kit/run.mjs, scripts/check-all.mjs); or matches a `skip` entry (a regular
//   expression over its run text, with the reason to print). A job is skipped whole when it is conditional,
//   runs in a container or with services, or runs on Windows or macOS; a matrix job runs once, unexpanded,
//   with a note. Fails on a step that exits nonzero (its last lines shown) or runs past timeout_ms; after a
//   failure the rest of that job is skipped, as on the runner. ERROR on a workflow the reader cannot read
//   (kit/lib/workflow.mjs) or an invalid `skip` pattern. dry_run lists the plan and runs nothing.
// Invariant: the one kit check that runs commands the repository did not list under `local`: it runs what its
//   workflows already run, and its writes are theirs. Off by default for that reason, and because a CI step
//   may be slow or need the network.
import { existsSync, mkdtempSync, readdirSync } from "node:fs";
import { spawnSync } from "node:child_process";
import { tmpdir, homedir } from "node:os";
import { join, resolve } from "node:path";
import { result, errored, readFileSync, glob } from "../lib/core.mjs";
import { parseYaml, steps } from "../lib/workflow.mjs";

export const DEFAULT_SKIPS = [
  { match: "\\$\\{\\{", reason: "holds a workflow expression the runner fills in" },
  { match: "GITHUB_(PATH|ENV|OUTPUT|STEP_SUMMARY)", reason: "writes the runner's files" },
  { match: "(^|[\\s;&|(])(sudo|apt-get)\\s", reason: "installs as root on the runner" },
  { match: "(\\.infra|kit)/run\\.mjs|scripts/check-all\\.mjs", reason: "runs the gate, which is running this check" },
];

const triggers = (on) => (typeof on === "string" ? [on] : Array.isArray(on) ? on : on && typeof on === "object" ? Object.keys(on) : []);

/** The workflows to read and what each step will do: run, or skip with its reason. */
export function plan(root, cfg = {}) {
  const pats = (cfg.workflows || [".github/workflows/*.yml", ".github/workflows/*.yaml"]).map(glob);
  const dir = join(root, ".github", "workflows");
  const files = existsSync(dir) ? readdirSync(dir).sort().map((f) => `.github/workflows/${f}`).filter((f) => pats.some((p) => p.test(f))) : [];
  const events = cfg.events || ["push", "pull_request"], only = cfg.only || null, jobsCfg = cfg.jobs || {};
  const skips = [...DEFAULT_SKIPS, ...(cfg.skip || [])].map((s) => ({ re: new RegExp(s.match, "m"), reason: s.reason || `matches ${s.match}` }));
  const out = [], notes = [];
  for (const f of files) {
    let wf;
    try { wf = parseYaml(readFileSync(join(root, f), "utf8")); } catch (e) { throw new Error(`${f}: ${e.message}`); }
    const on = triggers(wf?.on), short = f.replace(/^\.github\/workflows\//, "");
    if (!on.some((e) => events.includes(e))) { notes.push(`skipped ${short}: runs on ${on.join(", ") || "nothing"}, none of ${events.join(", ")}`); continue; }
    const all = steps(wf), done = new Set();
    for (const s of all) {
      const id = `${short} ${s.job}`;
      if (done.has(s.job)) continue;
      const jc = jobsCfg[s.job];
      const jobSkip = only && !only.includes(s.job) ? "not in only"
        : jc === false ? "set to false in infra.json"
        : s.jobIf ? `conditional (if: ${s.jobIf})`
        : s.container ? "runs in a container or with services"
        : /windows|macos/i.test(s.runsOn) ? `runs on ${s.runsOn}` : null;
      if (jobSkip) { notes.push(`skipped job ${id}: ${jobSkip}`); done.add(s.job); continue; }
      if (jc && typeof jc === "object") {
        out.push({ id, job: s.job, name: jc.name || `${s.job} (replaced in infra.json)`, run: jc.run, cwd: null, env: {} });
        notes.push(`job ${id}: replaced by infra.json's command`); done.add(s.job); continue;
      }
      if (s.matrix && s.index === 0) notes.push(`job ${id}: matrix not expanded, run once`);
      const name = s.name || s.uses || (s.run || "").split("\n")[0];
      const text = [s.run || "", s.cwd || "", ...Object.values(s.env)].join("\n");
      const why = s.uses ? `an action (${s.uses}), which runs on GitHub's runner`
        : !s.run ? "has no run"
        : s.if ? `conditional (if: ${s.if})`
        : s.shell && !/^(bash|sh)\b/.test(s.shell) ? `shell ${s.shell}`
        : skips.find((k) => k.re.test(text))?.reason;
      if (why) { notes.push(`skipped ${id}: ${name}: ${why}`); continue; }
      out.push({ id, job: s.job, name, run: s.run, cwd: s.cwd, env: s.env });
    }
  }
  return { files, steps: out, notes };
}

export default function localCi(root, cfg = {}) {
  if (process.env.INFRA_LOCAL_CI && process.env.INFRA_LOCAL_CI === resolve(root)) return result("local-ci", [], "nested run: skipped, the outer run is running the workflows");
  let p;
  try { p = plan(root, cfg); } catch (e) { return errored("local-ci", e.message); }
  if (cfg.dry_run) { const r = result("local-ci", [], `dry run: ${p.steps.length} steps would run`); r.notes = [...p.steps.map((s) => `would run ${s.id}: ${s.name}`), ...p.notes]; return r; }
  const temp = mkdtempSync(join(tmpdir(), "local-ci-"));
  const PATH = [...(cfg.path || []).map((d) => d.replace(/^~(?=$|\/)/, homedir())), process.env.PATH].join(":");
  const fails = [], notes = [...p.notes], failedJobs = new Set();
  let ran = 0;
  for (const s of p.steps) {
    if (failedJobs.has(s.id)) { notes.push(`skipped ${s.id}: ${s.name}: an earlier step of its job failed`); continue; }
    const env = { ...process.env, ...s.env, ...(cfg.env || {}), RUNNER_TEMP: temp, PATH, INFRA_LOCAL_CI: resolve(root) };
    const t = Date.now();
    const r = spawnSync("bash", ["--noprofile", "--norc", "-eo", "pipefail", "-c", s.run], { cwd: s.cwd ? join(root, s.cwd) : root, env, stdio: ["ignore", "pipe", "pipe"], maxBuffer: 1 << 28, timeout: cfg.timeout_ms ?? 1800000 });
    ran++;
    const secs = ((Date.now() - t) / 1000).toFixed(1);
    if (r.status === 0) { notes.push(`ran ${s.id}: ${s.name} (${secs} s)`); continue; }
    const tail = ((r.stdout || "") + (r.stderr || "")).toString().trim().split("\n").slice(-10).map((x) => `    ${x}`);
    const how = r.error?.code === "ETIMEDOUT" ? `timed out after ${cfg.timeout_ms ?? 1800000} ms` : r.error ? `could not start (${r.error.code || r.error.message})` : `exited ${r.status ?? r.signal}`;
    fails.push([`${s.id}: ${s.name}: ${how} (${secs} s)`, ...tail].join("\n"));
    failedJobs.add(s.id);
  }
  const r = result("local-ci", fails, `${p.files.length} workflows, ${ran} steps ran, ${fails.length} failed, ${p.notes.filter((n) => n.startsWith("skipped")).length} skipped`);
  r.notes = notes;
  return r;
}
