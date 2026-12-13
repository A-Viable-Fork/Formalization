// Role: the gate (FUNCTIONS.md F1). Runs the kit checks a repository enables in infra.json, then its own
//   local checks, and gives one verdict.
// Contract: `node .infra/run.mjs [--online] [--anchor DIR] [--root DIR] [--cost] [--cost-json FILE]
//   [--incremental] [--full]` in a consumer (`node kit/run.mjs` in the kit's own
//   repository). infra.json: `{ "checks": { "<name>": {config} | false }, "local": [{ "name", "run" | "cmd", "flags" }] }`;
//   `checks.kit` configures the kit check, which always runs. --anchor DIR names a local clone of
//   Repo-Infrastructure to anchor the pin against (checks/kit.mjs). Each check receives (root, its config,
//   { online, anchor, config }) where config is the whole infra.json. A check function may carry
//   `requires(cfg)`, the checks its guarantee rests on (F20): enabled without them, it is an ERROR, since
//   its PASS would not mean what it says.
//   Outcomes follow the protocol in lib/core.mjs: each check is PASS, FAIL or ERROR, with warnings that
//   never fail. A kit check that throws is an ERROR. A local check runs from the repository root, as
//   `{ "name", "run": "scripts/x.mjs" }` (a node script) or `{ "name", "cmd": [argv] }` (any command, no
//   shell; a list of argvs runs them in order and stops at the first nonzero exit). `flags` declares which
//   kit flags (LOCAL_FLAGS: --online, --full) reach it when the run was given them: a list passes each as
//   is, an object maps one to the argument(s) the command takes for it (`{"--online": "--network"}`, or []
//   to accept and drop it). A `cmd` entry without `flags` is passed none; a `run` entry without `flags` is
//   passed --online, as in 0.10.0. A malformed entry, or one naming another flag, is an ERROR. Exit 0 PASS,
//   1 FAIL, 2 ERROR, anything else (a crash, a signal, a command that cannot start, an uncaught
//   exception's trace on stderr) ERROR. Output: per check a human line, its findings and warnings, then a machine line in
//   Paper-kit's form `RESULT check=NAME status=S violations=N warnings=N`; finally `## RESULT: S` in
//   Unset-Emerald's form. Exit 0 if all pass, 1 if any FAIL and none ERROR, 2 if any ERROR.
//   Cost (F1): every check is metered for wall time (ms), files and bytes read (through lib/core.mjs's
//   metered reads; a local check's reads are unseen and show as "-"), and bytes of output the gate prints
//   for it. Each check's human line ends with `[ms, files, bytes]` (`"cost": false` in infra.json drops it);
//   --cost prints the full table; --cost-json FILE writes it as JSON for tools/catalogue.mjs.
//   Default on (0.13.0): the checks in DEFAULT_ON (instructions-budget; attention from 0.15.0) run unless infra.json sets them to
//   false, after the checks it names. A check may return `notes`, printed after its warnings and never counted.
//   Budgets: `checks.<name>.budget_ms`, `local[].budget_ms`, `budget: { total_ms, fail }`. Over budget is
//   a warning; with `budget.fail: true` it fails the check (the total, a result named "budget").
//   Incremental (opt-in, `"incremental": true` in infra.json or --incremental): checks marked incremental
//   (dashes, leak, phrases, headers) scan only files changed since the last commit at which the whole gate
//   passed, recorded in the git directory (infra-incremental.json, never in the tree). Changed means: differs
//   from that commit in the working tree or index, untracked, or uncommitted when the pass was recorded.
//   A full scan is forced by --full, by CI (the CI variable set), with no record or an unreadable one, when
//   the recorded commit is gone, and when the fingerprint differs: the kit's files (so any kit version),
//   infra.json, and each check's own inputs (dashes: the verbatim corpus; leak: denylist, allow file, and a
//   keyed probe of the key). What an incremental PASS guarantees: every file those checks scan passes them,
//   since each verdict is a function of the file's own text and the fingerprinted inputs, and the unchanged
//   files passed at the recorded commit. What it does not: anything about the other checks, which always
//   run in full; a record edited by hand or copied from another clone; a check whose verdict depends on
//   files outside the fingerprint (none of the four today; a new incremental check must declare them).
// Invariant: read-only on the tree; with incremental on, writes only its record in the git directory.
import { spawnSync, execFileSync } from "node:child_process";
import { readFileSync, readdirSync, statSync, writeFileSync, existsSync } from "node:fs";
import { dirname, join, resolve, basename, isAbsolute } from "node:path";
import { fileURLToPath } from "node:url";
import { performance } from "node:perf_hooks";
import { loadConfig, errored, EXIT, PASS, FAIL, ERROR, meterStart, meterStop, sha256 } from "./lib/core.mjs";
import dashes from "./checks/dashes.mjs";
import leak from "./checks/leak.mjs";
import provenance from "./checks/provenance.mjs";
import receipts from "./checks/receipts.mjs";
import freshness from "./checks/freshness.mjs";
import headers from "./checks/headers.mjs";
import docgraph from "./checks/docgraph.mjs";
import corrections from "./checks/corrections.mjs";
import leanAudit from "./checks/lean-audit.mjs";
import repomap from "./checks/repomap.mjs";
import tokens from "./checks/tokens.mjs";
import instructions from "./checks/instructions.mjs";
import phrases from "./checks/phrases.mjs";
import imports from "./checks/imports.mjs";
import pins from "./checks/pins.mjs";
import instructionsBudget from "./checks/instructions-budget.mjs";
import localCi from "./checks/local-ci.mjs";
import facts from "./checks/facts.mjs";
import kit from "./checks/kit.mjs";
import attention from "./checks/attention.mjs";

export const CHECKS = { dashes, leak, provenance, receipts, freshness, headers, docgraph, corrections, "lean-audit": leanAudit, repomap, tokens, instructions, phrases, imports, pins, "instructions-budget": instructionsBudget, "local-ci": localCi, facts, attention };
// Checks that run unless infra.json sets them to false (0.13.0); each only reads, and warns unless configured to fail.
export const DEFAULT_ON = ["instructions-budget", "attention"];
const HERE = dirname(fileURLToPath(import.meta.url));
export const VERSION = readFileSync(join(HERE, "VERSION"), "utf8").trim();

// The kit flags a local check may declare, and what sets each in a run.
export const LOCAL_FLAGS = ["--online", "--full"];
const isArgv = (a) => Array.isArray(a) && a.length > 0 && a.every((x) => typeof x === "string" && x.length > 0);

// What a local entry runs and which kit flags reach it, or why the entry is malformed. A `run` entry is a node
// script and, without `flags`, is passed --online as in 0.10.0; a `cmd` entry is passed only the flags it declares.
export function localPlan(l) {
  const name = l && typeof l.name === "string" && l.name ? l.name : null;
  if (!name) return { error: "a local entry needs a name" };
  const hasRun = l.run !== undefined, hasCmd = l.cmd !== undefined;
  if (hasRun === hasCmd) return { name, error: `local "${name}": give exactly one of run (a node script) or cmd (an argv, or a list of argvs run in order)` };
  let steps;
  if (hasRun) { if (typeof l.run !== "string" || !l.run) return { name, error: `local "${name}": run is a path to a node script` }; steps = null; }
  else if (isArgv(l.cmd)) steps = [l.cmd];
  else if (Array.isArray(l.cmd) && l.cmd.length && l.cmd.every(isArgv)) steps = l.cmd;
  else return { name, error: `local "${name}": cmd is an argv (["python3", "scripts/x.py"]) or a list of argvs` };
  const raw = l.flags === undefined ? (hasRun ? ["--online"] : []) : l.flags;
  let map;
  if (Array.isArray(raw) && raw.every((f) => typeof f === "string")) map = Object.fromEntries(raw.map((f) => [f, [f]]));
  else if (raw && typeof raw === "object" && !Array.isArray(raw) && Object.values(raw).every((v) => typeof v === "string" || isArgv(v) || (Array.isArray(v) && v.length === 0)))
    map = Object.fromEntries(Object.entries(raw).map(([k, v]) => [k, typeof v === "string" ? [v] : v]));
  else return { name, error: `local "${name}": flags is a list of kit flags, or an object from a kit flag to the argument(s) the command takes for it` };
  const unknown = Object.keys(map).filter((f) => !LOCAL_FLAGS.includes(f));
  if (unknown.length) return { name, error: `local "${name}": flags names ${unknown.join(", ")}; the kit passes only ${LOCAL_FLAGS.join(", ")}` };
  return { name, run: hasRun ? l.run : null, steps, flags: map };
}

// Runs one local check. `given` is the set of kit flags this run was started with.
function local(root, l, given) {
  const plan = localPlan(l);
  if (plan.error) return { ...errored(plan.name || "local", plan.error), local: true };
  const extra = Object.entries(plan.flags).filter(([f]) => given.has(f)).flatMap(([, a]) => a);
  const steps = plan.run ? [["node", join(root, plan.run)]] : plan.steps;
  const out = []; let r = { status: 0 }, crashed = false;
  for (const [cmd, ...args] of steps) {
    r = spawnSync(cmd, [...args, ...extra], { cwd: root, stdio: ["ignore", "pipe", "pipe"], maxBuffer: 1 << 26 });
    if (r.error) { out.push(`could not start ${cmd} (${r.error.code || r.error.message})`); r = { status: null, signal: r.error.code || "spawn" }; break; }
    out.push(...((r.stdout || "") + (r.stderr || "")).toString().trim().split("\n").filter(Boolean));
    // An uncaught exception also exits 1; its trace (Node's closing version line, Python's traceback) marks
    // it as a check that did not run, not a check that found something.
    crashed = /^Node\.js v\d+|^Traceback \(most recent call last\)/m.test((r.stderr || "").toString());
    if (r.status !== 0) break;
  }
  const status = r.status === 0 ? PASS : r.status === 1 && !crashed ? FAIL : ERROR;
  const m = out.join("\n").match(/RESULT check=\S+ status=\S+ violations=(\d+) warnings=(\d+)/);
  return { name: l.name, local: true, status, ok: status === PASS, fails: status === PASS ? [] : out.slice(-20),
    warnings: [], summary: status === ERROR ? `exited ${r.status ?? r.signal}` : out[out.length - 1] || "", counts: m ? [+m[1], +m[2]] : null };
}

// Times one check and meters its reads. A local check runs in its own process, so its reads are unseen.
async function metered(fn, isLocal = false) {
  meterStart();
  const t = performance.now();
  const r = await fn();
  const ms = performance.now() - t, m = meterStop();
  r.cost = { ms, files: isLocal ? null : m.files, bytes: isLocal ? null : m.bytes };
  return r;
}

const git = (root, args) => { try { return execFileSync("git", args, { cwd: root, stdio: ["ignore", "pipe", "ignore"], maxBuffer: 1 << 30 }).toString(); } catch { return null; } };
const walk = (d) => readdirSync(d).sort().flatMap((n) => { const p = join(d, n); return statSync(p).isDirectory() ? walk(p) : [p]; });
export const statePath = (root) => { const p = (git(root, ["rev-parse", "--git-path", "infra-incremental.json"]) || "").trim(); return p ? (isAbsolute(p) ? p : join(root, p)) : null; };

// What a recorded pass is valid against: the kit's own files, infra.json, and each enabled incremental
// check's declared inputs.
export function fingerprint(root, cfg) {
  const parts = [`kit ${VERSION}`, ...walk(HERE).map((p) => `${p.slice(HERE.length)} ${sha256(readFileSync(p))}`), `infra.json ${sha256(readFileSync(join(root, "infra.json")))}`];
  for (const [name, c] of Object.entries(cfg.checks || {})) {
    if (c === false || !CHECKS[name]?.incremental) continue;
    parts.push(`${name} ${CHECKS[name].fingerprint ? sha256(CHECKS[name].fingerprint(root, c === true ? {} : c)) : "-"}`);
  }
  return sha256(parts.join("\n"));
}

// The paths that differ from a commit: working tree and index against it, and untracked files.
const changedSince = (root, commit) => {
  const d = git(root, ["diff", "--name-only", "--no-renames", "--relative", "-z", commit, "--"]);
  const u = git(root, ["ls-files", "--others", "--exclude-standard", "-z"]);
  return d === null || u === null ? null : [...d.split("\0"), ...u.split("\0")].filter(Boolean);
};

// Decides the scope of a run: full, with the reason, or incremental against a recorded passing commit.
export function scope(root, cfg, { incremental, full, ci = !!process.env.CI && !/^(0|false)$/i.test(process.env.CI) } = {}) {
  const on = incremental ?? cfg.incremental === true;
  if (!on) return { mode: "full", reason: "incremental off", on: false, only: null };
  const head = (git(root, ["rev-parse", "--verify", "-q", "HEAD"]) || "").trim();
  const fp = fingerprint(root, cfg);
  const base = { on: true, head, fp, dirty: head ? changedSince(root, head) || [] : [], only: null, mode: "full" };
  const p = statePath(root);
  if (full) return { ...base, reason: "--full" };
  if (ci) return { ...base, reason: "CI" };
  if (!head || !p) return { ...base, reason: "no commit" };
  if (!existsSync(p)) return { ...base, reason: "no recorded pass" };
  let st; try { st = JSON.parse(readFileSync(p, "utf8")); } catch { return { ...base, reason: "record unreadable" }; }
  if (st.fingerprint !== fp) return { ...base, reason: st.kit !== VERSION ? `kit changed (${st.kit} to ${VERSION})` : "fingerprint changed (kit files, infra.json, or a check's inputs)" };
  if (git(root, ["cat-file", "-e", `${st.commit}^{commit}`]) === null) return { ...base, reason: "recorded commit gone" };
  const ch = changedSince(root, st.commit);
  if (ch === null) return { ...base, reason: "git diff failed" };
  return { ...base, mode: "incremental", base: st.commit, reason: `since ${st.commit.slice(0, 7)}`, only: new Set([...ch, ...(st.dirty || [])]) };
}

// Budgets: a warning, or with budget.fail a failure, when a check or the whole gate runs over.
function budgets(cfg, out) {
  const fail = cfg.budget?.fail === true;
  const over = (r, b) => {
    const msg = `over budget: ${r.cost.ms.toFixed(0)} ms > ${b} ms`;
    if (!fail) { r.warnings = [...(r.warnings || []), msg]; return; }
    r.fails = [...r.fails, msg];
    if (r.status === PASS) { r.status = FAIL; r.ok = false; }
    if (r.counts) r.counts = [r.counts[0] + 1, r.counts[1]];
  };
  for (const r of out) {
    const b = r.local ? (cfg.local || []).find((l) => l.name === r.name)?.budget_ms : cfg.checks?.[r.name]?.budget_ms;
    if (typeof b === "number" && r.cost && r.cost.ms > b) over(r, b);
  }
  const total = cfg.budget?.total_ms;
  if (typeof total === "number") {
    const ms = out.reduce((s, r) => s + (r.cost?.ms || 0), 0);
    const r = { name: "budget", status: PASS, ok: true, fails: [], warnings: [], summary: `total ${ms.toFixed(0)} ms of ${total} ms`, cost: { ms: 0, files: 0, bytes: 0 } };
    if (ms > total) { const m = `total over budget: ${ms.toFixed(0)} ms > ${total} ms`; if (fail) { r.fails.push(m); r.status = FAIL; r.ok = false; } else r.warnings.push(m); }
    out.push(r);
  }
}

export async function gate(root, { online = false, anchor, incremental, full, ci } = {}) {
  let cfg;
  try { cfg = loadConfig(root); } catch (e) { return [errored("config", e.message)]; }
  const out = [];
  const sc = scope(root, cfg, { incremental, full, ...(ci === undefined ? {} : { ci }) });
  const opts = { online, anchor, config: cfg };
  const conf = (c) => (c === true || c === undefined ? {} : c);
  out.push(await metered(async () => { try { return await kit(root, conf(cfg.checks?.kit), opts); } catch (e) { return errored("kit", e.message); } }));
  const named = { ...(cfg.checks || {}) };
  for (const d of DEFAULT_ON) if (!(d in named)) named[d] = {};
  const enabled = new Set(Object.entries(named).filter(([n, c]) => c !== false && n !== "kit").map(([n]) => n));
  for (const [name, c] of Object.entries(named)) {
    if (c === false || name === "kit") continue;
    if (!CHECKS[name]) { out.push(errored(name, `unknown kit check "${name}" (kit ${VERSION})`)); continue; }
    const missing = (CHECKS[name].requires?.(conf(c)) || []).filter((r) => !enabled.has(r));
    if (missing.length) { out.push(errored(name, `rests on ${missing.join(", ")}, which infra.json does not enable; enable it, or see the check's contract for the setting that drops the premise`)); continue; }
    const o = CHECKS[name].incremental ? { ...opts, only: sc.only } : opts;
    out.push(await metered(async () => { try { return await CHECKS[name](root, conf(c), o); } catch (e) { return errored(name, e.stack?.split("\n").slice(0, 3).join(" | ") || String(e)); } }));
    if (CHECKS[name].incremental) out[out.length - 1].scope = sc.mode;
  }
  const given = new Set([...(online ? ["--online"] : []), ...(full ? ["--full"] : [])]);
  for (const l of cfg.local || []) out.push(await metered(() => local(root, l, given), true));
  for (const r of out) r.cost ||= { ms: 0, files: 0, bytes: 0 };
  budgets(cfg, out);
  // A pass of the whole gate, with incremental on, is recorded against HEAD, with what was uncommitted then.
  if (sc.on && sc.head && verdict(out) === PASS) {
    const p = statePath(root);
    if (p) writeFileSync(p, JSON.stringify({ commit: sc.head, dirty: sc.dirty, fingerprint: sc.fp, kit: VERSION, mode: sc.mode, date: new Date().toISOString() }, null, 2) + "\n");
  }
  out.scope = sc;
  return out;
}

export const verdict = (results) => (results.some((r) => r.status === ERROR) ? ERROR : results.some((r) => r.status === FAIL) ? FAIL : PASS);

const size = (n) => (n == null ? "-" : n < 1024 ? `${n} B` : n < 1 << 20 ? `${(n / 1024).toFixed(1)} KB` : `${(n / (1 << 20)).toFixed(1)} MB`);
const ms = (x) => (x < 10 ? x.toFixed(1) : x.toFixed(0));

// The gate's printed output, and per check the bytes of it, which is what an agent reads.
export function render(results, { costLine = true } = {}) {
  const lines = [];
  for (const x of results) {
    const mine = [];
    const c = x.cost, tag = costLine && c ? ` [${ms(c.ms)} ms${c.files == null ? "" : `, ${c.files} files, ${size(c.bytes)}`}]` : "";
    mine.push(`${x.status} ${x.local ? "local:" : ""}${x.name}${x.summary ? ` (${x.summary})` : ""}${tag}`);
    for (const f of x.fails) mine.push(`  ${f}`);
    for (const w of x.warnings || []) mine.push(`  warning: ${w}`);
    for (const n of x.notes || []) mine.push(`  note: ${n}`);
    const [v, w] = x.counts || [x.fails.length, (x.warnings || []).length];
    mine.push(`RESULT check=${x.name} status=${x.status} violations=${x.status === PASS ? 0 : v} warnings=${w}`);
    if (c) c.out = Buffer.byteLength(mine.join("\n") + "\n");
    lines.push(...mine);
  }
  const v = verdict(results);
  lines.push(`infra ${VERSION}: ${results.length} checks, ${results.filter((x) => x.status === FAIL).length} failed, ${results.filter((x) => x.status === ERROR).length} errored`);
  lines.push(`## RESULT: ${v}`);
  return lines;
}

export function costReport(root, results) {
  const origin = (git(root, ["remote", "get-url", "origin"]) || "").trim().replace(/\.git$/, "");
  const rows = results.map((x) => ({ name: x.name, local: !!x.local, status: x.status, scope: x.scope || "full", ms: +x.cost.ms.toFixed(1), files: x.cost.files, bytes: x.cost.bytes, out: x.cost.out ?? null }));
  const sum = (k) => rows.reduce((s, r) => s + (r[k] || 0), 0);
  return { repository: origin ? origin.split("/").pop() : basename(root), commit: (git(root, ["rev-parse", "HEAD"]) || "").trim() || null, kit: VERSION,
    date: new Date().toISOString().slice(0, 10), mode: results.scope?.mode || "full", reason: results.scope?.reason || "",
    total: { ms: +sum("ms").toFixed(1), files: sum("files"), bytes: sum("bytes"), out: sum("out") }, checks: rows };
}

export function costTable(rep) {
  const pad = (s, n) => String(s).padStart(n);
  const L = [`cost (${rep.mode}${rep.reason ? `: ${rep.reason}` : ""})`, `${"check".padEnd(22)} ${pad("ms", 8)} ${pad("files", 7)} ${pad("bytes", 10)} ${pad("out", 9)}`];
  for (const r of [...rep.checks].sort((a, b) => b.ms - a.ms)) L.push(`${((r.local ? "local:" : "") + r.name).padEnd(22)} ${pad(ms(r.ms), 8)} ${pad(r.files ?? "-", 7)} ${pad(size(r.bytes), 10)} ${pad(size(r.out), 9)}`);
  L.push(`${"total".padEnd(22)} ${pad(ms(rep.total.ms), 8)} ${pad(rep.total.files, 7)} ${pad(size(rep.total.bytes), 10)} ${pad(size(rep.total.out), 9)}`);
  return L;
}

if (process.argv[1] === fileURLToPath(import.meta.url)) {
  const a = process.argv.slice(2), arg = (k) => { const i = a.indexOf(k); return i >= 0 ? a[i + 1] : undefined; };
  const root = resolve(arg("--root") || join(HERE, ".."));
  const anchor = arg("--anchor") ? resolve(arg("--anchor")) : undefined;
  const all = await gate(root, { online: a.includes("--online"), anchor, full: a.includes("--full"), ...(a.includes("--incremental") ? { incremental: true } : {}) });
  const results = all.filter((x) => !x.skipped);
  results.scope = all.scope;
  let costLine = true; try { costLine = loadConfig(root).cost !== false; } catch {}
  for (const l of render(results, { costLine })) console.log(l);
  const rep = costReport(root, results);
  if (a.includes("--cost")) for (const l of costTable(rep)) console.log(l);
  if (arg("--cost-json")) writeFileSync(resolve(arg("--cost-json")), JSON.stringify(rep, null, 2) + "\n");
  process.exit(EXIT[verdict(results)]);
}
