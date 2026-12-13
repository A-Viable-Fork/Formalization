// Role: keeps copies of a repository's files held outside it (a project's shared folder) from falling behind.
// Contract: `node .infra/tools/mirror.mjs --into DIR [--sync] [--root ROOT]` compares DIR/<path> with
//   <path> for every tracked file present in both. A copy equal to the working tree is "same"; one equal to
//   an older committed version of its file is "behind", and `--sync` refreshes it; one no committed version
//   matches is "diverged" (edited there, or ahead from an unmerged branch) and is reported, never
//   overwritten. Run it from a checkout of the default branch, so copies follow what is merged. After
//   A-Viable-Fork/A_Thermodynamic_Trap scripts/depgraph.py --mirror (2026-11-21).
// Invariant: writes only under DIR, and only a copy that equals an older committed version.
import { execFileSync } from "node:child_process";
import { copyFileSync, existsSync, readFileSync, statSync } from "node:fs";
import { dirname, join, resolve } from "node:path";
import { fileURLToPath } from "node:url";

const args = process.argv.slice(2);
const opt = (k) => { const i = args.indexOf(k); return i >= 0 ? args[i + 1] : null; };
const root = resolve(opt("--root") || join(dirname(fileURLToPath(import.meta.url)), "../.."));
const into = opt("--into");
if (!into) { console.log("usage: mirror.mjs --into DIR [--sync] [--root ROOT]"); process.exit(1); }
const sync = args.includes("--sync");
const git = (a, input) => execFileSync("git", a, { cwd: root, encoding: "utf8", input, stdio: [input == null ? "ignore" : "pipe", "pipe", "ignore"], maxBuffer: 1 << 28 });
const rows = { same: 0, refreshed: [], behind: [], diverged: [] };
for (const rel of git(["ls-files", "-s"]).split("\n").filter((l) => l && !l.startsWith("160000 ")).map((l) => l.slice(l.indexOf("\t") + 1))) {
  const copy = join(into, rel);
  if (!existsSync(copy) || !statSync(copy).isFile() || !existsSync(join(root, rel))) continue;
  const mine = readFileSync(join(root, rel)), theirs = readFileSync(copy);
  if (mine.equals(theirs)) { rows.same++; continue; }
  const blob = execFileSync("git", ["hash-object", "--stdin"], { cwd: root, input: theirs }).toString().trim();
  const old = git(["log", "--format=%H", "--", rel]).split("\n").filter(Boolean).some((c) => { try { return git(["rev-parse", `${c}:${rel}`]).trim() === blob; } catch { return false; } });
  if (old && sync) { copyFileSync(join(root, rel), copy); rows.refreshed.push(rel); }
  else (old ? rows.behind : rows.diverged).push(rel);
}
for (const k of ["refreshed", "behind", "diverged"]) for (const r of rows[k]) console.log(`  ${k}: ${r}`);
console.log(`mirror ${into}: ${rows.same} same, ${rows.refreshed.length} refreshed, ${rows.behind.length} behind, ${rows.diverged.length} diverged`);
