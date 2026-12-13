#!/usr/bin/env node
// Role: the Lean standing ruling as one check: between a base and a head commit, no new axiom, no new sorry, and every sorry the head closes keeps its statement byte for byte and its elaborated type.
// Contract: `node scripts/lean-ruling.mjs inventory --out FILE` (Lean installed, every lean_lib in lakefile.toml built) writes one JSON line per
//   declaration of those libraries: name, module, kind, direct sorry, non-standard axioms, declaration range, type.
//   `node scripts/lean-ruling.mjs compare --base FILE --head FILE --base-rev SHA [--root DIR]` reads both inventories, the head sources from
//   the working tree and the base sources with `git show SHA:path`, prints a report (also to $GITHUB_STEP_SUMMARY when set), and exits 1 on a
//   violation: a new axiom declaration, a non-standard axiom the base never used, a declaration that newly rests on sorryAx, or a closed sorry
//   whose statement text or elaborated type changed. `--selftest` runs the comparison on invented inventories and exits 1 if it misjudges one.
// Invariant: read-only apart from the inventory file and a temporary .lean file it removes; the ruling is judged on recorded axioms and
//   types, never on a declaration's name or comments. Origin: Repo-Infrastructure coordination queue job a3 (2026-12-13).
import { readFileSync, writeFileSync, appendFileSync, mkdtempSync, rmSync } from "node:fs";
import { execFileSync } from "node:child_process";
import { createHash } from "node:crypto";
import { tmpdir } from "node:os";
import { join, resolve } from "node:path";
import { fileURLToPath } from "node:url";

const STANDARD = ["propext", "Quot.sound", "Classical.choice"];
const SORRY = "sorryAx";

// The Lean side. The import lines and the library list are filled in from lakefile.toml, so a base commit with other libraries still runs.
const LEAN_BODY = `
open Lean

def standardAxioms : List Name := [\`\`propext, \`\`Quot.sound, \`\`Classical.choice]

def kindOf : ConstantInfo → String
  | .thmInfo _ => "theorem" | .defnInfo _ => "def" | .axiomInfo _ => "axiom" | .opaqueInfo _ => "opaque"
  | .inductInfo _ => "inductive" | .ctorInfo _ => "ctor" | .recInfo _ => "rec" | .quotInfo _ => "quot"

#eval show CoreM Unit from do
  let env ← getEnv
  for (c, ci) in env.constants.toList do
    let some idx := env.getModuleIdxFor? c | continue
    let mod := env.header.moduleNames[idx.toNat]!
    unless rulingLibs.contains mod.getRoot do continue
    if c.isInternal then continue
    let axs ← Lean.collectAxioms c
    let extra := axs.toList.filter (fun a => !standardAxioms.contains a)
    let mentions (e : Expr) := (e.find? fun x => x.isConstOf \`\`sorryAx).isSome
    let direct := mentions ci.type || ((ci.value? (allowOpaque := true)).map mentions).getD false
    let rng ← findDeclarationRanges? c
    let range : Json := match rng with
      | some r => Json.arr #[toJson r.range.pos.line, toJson r.range.pos.column, toJson r.range.endPos.line, toJson r.range.endPos.column]
      | none => Json.null
    IO.println (Json.compress (Json.mkObj [
      ("decl", toJson c.toString), ("module", toJson mod.toString), ("kind", toJson (kindOf ci)),
      ("direct", toJson direct), ("axioms", toJson (extra.map (·.toString))), ("range", range),
      ("type", toJson (toString ci.type))]))
`;

export function leanLibs(lakefile) {
  return [...lakefile.matchAll(/\[\[lean_lib\]\]\s*\n\s*name\s*=\s*"([^"]+)"/g)].map((m) => m[1]);
}

function inventory(root, out) {
  const libs = leanLibs(readFileSync(join(root, "lakefile.toml"), "utf8"));
  if (!libs.length) { console.log("lakefile.toml names no lean_lib"); process.exit(1); }
  const dir = mkdtempSync(join(tmpdir(), "lean-ruling-")), file = join(dir, "Inventory.lean");
  const head = ["import Lean", ...libs.map((l) => `import ${l}`), "", `def rulingLibs : List Lean.Name := [${libs.map((l) => "`" + l).join(", ")}]`];
  writeFileSync(file, head.join("\n") + "\n" + LEAN_BODY);
  let text;
  try { text = execFileSync("lake", ["env", "lean", file], { cwd: root, maxBuffer: 1 << 30 }).toString(); }
  catch (e) { console.log(`lean failed: ${(e.stdout || "").toString()}${(e.stderr || "").toString()}`.slice(0, 4000)); process.exit(1); }
  finally { rmSync(dir, { recursive: true, force: true }); }
  const lines = text.split("\n").filter((l) => l.startsWith("{"));
  writeFileSync(out, lines.join("\n") + "\n");
  console.log(`wrote ${out}: ${lines.length} declarations in ${libs.join(", ")}`);
}

export function parseInventory(text) {
  const m = new Map();
  for (const l of text.split("\n")) if (l.trim()) { const d = JSON.parse(l); m.set(d.decl, d); }
  return m;
}

const sha = (s) => createHash("sha256").update(s).digest("hex");
const restsOnSorry = (d) => d.axioms.includes(SORRY);

// The statement is the declaration's text with any leading doc comment removed, up to its first ":=" outside brackets, comments and strings.
export function statementText(src, range) {
  if (!range) return null;
  const [l1, c1, l2, c2] = range, lines = src.split("\n");
  if (l1 < 1 || l2 > lines.length) return null;
  const parts = [];
  for (let l = l1; l <= l2; l++) {
    const cps = [...lines[l - 1]];
    parts.push(cps.slice(l === l1 ? c1 : 0, l === l2 ? c2 : cps.length).join(""));
  }
  let t = parts.join("\n");
  const doc = /^\s*\/--[\s\S]*?-\/\s*/.exec(t);
  if (doc) t = t.slice(doc[0].length);
  let depth = 0, i = 0;
  const open = "([{⟨⦃", close = ")]}⟩⦄";
  while (i < t.length) {
    const two = t.slice(i, i + 2);
    if (two === "--") { const n = t.indexOf("\n", i); i = n < 0 ? t.length : n; continue; }
    if (two === "/-") {
      let nest = 1; i += 2;
      while (i < t.length && nest) { const w = t.slice(i, i + 2); if (w === "/-") { nest++; i += 2; } else if (w === "-/") { nest--; i += 2; } else i++; }
      continue;
    }
    if (t[i] === '"') { i++; while (i < t.length && t[i] !== '"') i += t[i] === "\\" ? 2 : 1; i++; continue; }
    if (open.includes(t[i])) depth++;
    else if (close.includes(t[i])) depth--;
    else if (depth === 0 && two === ":=") return t.slice(0, i).trimEnd();
    i++;
  }
  return t.trimEnd();
}

const pathOf = (mod) => mod.split(".").join("/") + ".lean";

export function judge(base, head, readBase, readHead) {
  const fails = [], notes = [], closed = [], changed = [];
  const baseNonStd = new Set([...base.values()].flatMap((d) => d.axioms.filter((a) => a !== SORRY)));
  for (const [n, d] of head) {
    const b = base.get(n);
    if (d.kind === "axiom" && !(b && b.kind === "axiom")) fails.push(`new axiom declaration: ${n} (${d.module})`);
    for (const a of d.axioms) if (a !== SORRY && !baseNonStd.has(a)) fails.push(`${n} rests on ${a}, an axiom no base declaration used`);
    if (d.direct && !(b && b.direct)) fails.push(`new sorry: ${n} (${d.module}) mentions sorryAx directly`);
    else if (restsOnSorry(d) && !(b && restsOnSorry(b))) fails.push(`${n} (${d.module}) newly rests on sorryAx through a sorry it uses`);
    if (!b || b.type !== d.type || b.axioms.join() !== d.axioms.join()) changed.push(d);
  }
  for (const [n, b] of base) {
    if (!b.direct) continue;
    const d = head.get(n);
    if (!d) { notes.push(`${n}: a sorry in the base, gone from the head (removed, not closed)`); continue; }
    if (restsOnSorry(d)) continue;
    const rec = { decl: n, typeSame: sha(b.type) === sha(d.type), textSame: null };
    const bs = statementText(readBase(pathOf(b.module)) ?? "", b.range), hs = statementText(readHead(pathOf(d.module)) ?? "", d.range);
    rec.textSame = bs !== null && hs !== null && bs === hs;
    rec.axioms = d.axioms;
    if (!rec.typeSame) fails.push(`closed sorry ${n}: its elaborated type differs from the sorry version`);
    if (!rec.textSame) fails.push(`closed sorry ${n}: its statement text is not byte-identical to the sorry version${bs === null || hs === null ? " (source range unreadable)" : ""}`);
    closed.push(rec);
  }
  return { fails, notes, closed, changed };
}

function report(r) {
  const out = [];
  out.push(`## Lean standing ruling`, "");
  out.push(`${r.fails.length ? "FAIL" : "PASS"}: ${r.closed.length} sorry closed, ${r.changed.length} declarations new or changed, ${r.fails.length} violation(s).`, "");
  for (const f of r.fails) out.push(`- FAIL ${f}`);
  for (const n of r.notes) out.push(`- note ${n}`);
  if (r.closed.length) { out.push("", "Closed sorries:"); for (const c of r.closed) out.push(`- ${c.decl}: type ${c.typeSame ? "same" : "CHANGED"}, statement text ${c.textSame ? "byte-identical" : "DIFFERS"}, axioms [${c.axioms.join(", ")}]`); }
  if (r.changed.length) {
    out.push("", "Axioms of new or changed declarations (beyond propext, Quot.sound, Classical.choice):");
    for (const d of r.changed.slice(0, 500)) out.push(`- ${d.decl}: [${d.axioms.join(", ")}]`);
    if (r.changed.length > 500) out.push(`- ... and ${r.changed.length - 500} more`);
  }
  return out.join("\n") + "\n";
}

function compare(args) {
  const root = resolve(args.root || ".");
  const base = parseInventory(readFileSync(args.base, "utf8")), head = parseInventory(readFileSync(args.head, "utf8"));
  const readHead = (p) => { try { return readFileSync(join(root, p), "utf8"); } catch { return null; } };
  const readBase = (p) => { try { return execFileSync("git", ["show", `${args["base-rev"]}:${p}`], { cwd: root, maxBuffer: 1 << 28 }).toString(); } catch { return null; } };
  const r = judge(base, head, readBase, readHead), text = report(r);
  process.stdout.write(text);
  if (process.env.GITHUB_STEP_SUMMARY) appendFileSync(process.env.GITHUB_STEP_SUMMARY, text);
  process.exit(r.fails.length ? 1 : 0);
}

// Invented declarations, named for what they test; none is a real Formalization declaration.
function selftest() {
  const d = (decl, o = {}) => ({ decl, module: "Fake.M", kind: "theorem", direct: false, axioms: [], range: [1, 0, 1, 40], type: "T", ...o });
  const src = (s) => () => s;
  const cases = [];
  const inv = (...ds) => new Map(ds.map((x) => [x.decl, x]));
  // 1. A sorry closed with the statement and type kept: pass.
  cases.push(["closed, kept", judge(inv(d("a", { direct: true, axioms: [SORRY] })), inv(d("a")), src("theorem a : 1 = 1 := by sorry"), src("theorem a : 1 = 1 := by rfl")), 0]);
  // 2. A sorry closed with the statement weakened: fail on text and type.
  cases.push(["closed, statement changed", judge(inv(d("a", { direct: true, axioms: [SORRY] })), inv(d("a", { type: "T2" })), src("theorem a : 1 = 1 := by sorry"), src("theorem a : True := by trivial")), 2]);
  // 3. A doc comment added above a closed sorry does not count as a statement change.
  cases.push(["closed, doc comment added", judge(inv(d("a", { direct: true, axioms: [SORRY] })), inv(d("a", { range: [1, 0, 2, 40] })), src("theorem a : 1 = 1 := by sorry"), src("/-- why -/\ntheorem a : 1 = 1 := by rfl")), 0]);
  // 4. A new sorry and a new axiom: two failures.
  cases.push(["new sorry and axiom", judge(inv(d("a")), inv(d("a"), d("b", { direct: true, axioms: [SORRY] }), d("ax", { kind: "axiom", axioms: ["ax"] })), src(""), src("")), 3]);
  // 5. A ":=" inside a binder default does not end the statement early.
  cases.push(["binder default", statementText("theorem a (h : Nat := 2) : h = h := rfl", [1, 0, 1, 99]) === "theorem a (h : Nat := 2) : h = h" ? judge(inv(), inv(), src(""), src("")) : { fails: ["statementText"] }, 0]);
  let bad = 0;
  for (const [name, r, want] of cases) { const ok = r.fails.length === want; if (!ok) bad++; console.log(`${ok ? "ok  " : "BAD "} ${name}: ${r.fails.length} failure(s), expected ${want}`); }
  console.log(bad ? `selftest: ${bad} case(s) misjudged` : `selftest: PASS (${cases.length} cases)`);
  process.exit(bad ? 1 : 0);
}

if (process.argv[1] && resolve(process.argv[1]) === fileURLToPath(import.meta.url)) {
  const [cmd, ...rest] = process.argv.slice(2), args = {};
  for (let i = 0; i < rest.length; i++) if (rest[i].startsWith("--")) { args[rest[i].slice(2)] = rest[i + 1]; i++; }
  if (cmd === "inventory") inventory(resolve(args.root || "."), args.out || "inventory.jsonl");
  else if (cmd === "compare") compare(args);
  else if (cmd === "--selftest") selftest();
  else { console.log("usage: lean-ruling.mjs inventory --out FILE | compare --base FILE --head FILE --base-rev SHA | --selftest"); process.exit(2); }
}
