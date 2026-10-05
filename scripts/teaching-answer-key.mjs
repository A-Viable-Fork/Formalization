// Role: checks Tutor's answer key in Lean. Reads tests/teaching-answer-key/samples.json (problems with the
//   answers Tutor's Java generators computed, copied from A-Viable-Fork/Tutor; see SOURCE.json there) and
//   writes a Lean file with one `example` per sample stating what its answer must satisfy, each closed by
//   `grind` (core Lean, no Mathlib, never native_decide).
// Contract: `node scripts/teaching-answer-key.mjs > F.lean` then `lake env lean F.lean`; any wrong answer is
//   an error there. Exits 1 if a sample's topic has no specification here, or if the copy's sha256 differs
//   from SOURCE.json.
// Invariant: each statement is the topic's defining property, not the generator's method: an equation's
//   answer is its only solution (an iff), roots come as a factorisation, an inequality's answer has exactly
//   the same solutions, a dual number is computed with Teaching's own Dual arithmetic.
import { readFileSync } from "node:fs";
import { createHash } from "node:crypto";
import { dirname, join } from "node:path";
import { fileURLToPath } from "node:url";

const DIR = join(dirname(fileURLToPath(import.meta.url)), "..", "tests", "teaching-answer-key");
const raw = readFileSync(join(DIR, "samples.json"));
const source = JSON.parse(readFileSync(join(DIR, "SOURCE.json"), "utf8"));
const hash = createHash("sha256").update(raw).digest("hex");
if (hash !== source.sha256) { console.error(`samples.json sha256 ${hash} differs from SOURCE.json ${source.sha256}`); process.exit(1); }
const { samples } = JSON.parse(raw);

// The question's notation to Lean's: × ÷ − ² ³, implicit products, negative powers.
const L = (e) => e.replace(/−/g, "-").replace(/×/g, "*").replace(/÷/g, "/").replace(/²/g, "^2").replace(/³/g, "^3")
  .replace(/(\d+)\^-(\d+)/g, "(1/$1^$2)")
  .replace(/(\d|\))\s*(?=[xy(])/g, "$1*");
const at = (e, v, val) => e.replace(new RegExp(v, "g"), `(${val})`);   // put a value in for a letter
const R = (s) => `(${s} : Rat)`;
const pow = (b, n) => (n.startsWith("-") ? `(1 / (${b} : Rat)^${n.slice(1)})` : `((${b} : Rat)^${n})`);
const rel = (r) => r;   // <, <=, >, >= read the same in Lean
const m = (re, q, t) => { const x = q.match(re); if (!x) throw new Error(`${t}: question not in the expected form: ${q}`); return x; };

/** The coefficients [c3, c2, c1, c0] of a polynomial written as the questions write it: 6x² - x - 2. */
function coeffs(f) {
  const c = [0, 0, 0, 0];
  const terms = f.replace(/−/g, "-").replace(/\s+/g, "").replace(/-/g, "+-").split("+").filter(Boolean);
  for (const t of terms) {
    const k = t.match(/^(-?\d*)x(³|²)?$/);
    if (k) { const co = k[1] === "" ? 1 : k[1] === "-" ? -1 : Number(k[1]); c[k[2] === "³" ? 0 : k[2] === "²" ? 1 : 2] += co; }
    else if (/^-?\d+$/.test(t)) c[3] += Number(t);
    else throw new Error(`cannot read the term ${t} of ${f}`);
  }
  return c;
}

/** Teaching's Dual arithmetic for a polynomial c3x³ + c2x² + c1x + c0 at a + ε. */
function dualPoly(f, a) {
  const [c3, c2, c1, c0] = coeffs(f);
  const c = [c0, c1, c2, c3];
  const P = `(⟨${a}, 1⟩ : Dual)`, k = (v) => `(⟨${v}, 0⟩ : Dual)`;
  return `dadd (dadd (Dual.mul ${k(c[3])} (Dual.pow ${P} 3)) (Dual.mul ${k(c[2])} (Dual.pow ${P} 2))) (dadd (Dual.mul ${k(c[1])} ${P}) ${k(c[0])})`;
}

function spec(s) {
  const q = s.question, a = s.answer, t = s.topic;
  switch (t) {
    case "int-add": case "int-mul": case "order-ops": case "frac-add": case "frac-mul": case "powers":
      return `${R(L(m(/^(.*) = \?$/, q, t)[1]))} = ${R(a[0])}`;
    case "roots": { const x = m(/^(√|∛)(\d+) = \?$/, q, t); return `${R(a[0])} ≥ 0 ∧ ${R(a[0])}^${x[1] === "√" ? 2 : 3} = ${x[2]}`; }
    case "percent": { const x = m(/^(\d+)% of (\d+) = \?$/, q, t); return `${R(`${x[1]} / 100 * ${x[2]}`)} = ${R(a[0])}`; }
    case "evaluate": { const x = m(/^If x = (-?\d+), what is (.*)\?$/, q, t); return `${R(at(L(x[2]), "x", x[1]))} = ${R(a[0])}`; }
    case "linear-1": case "linear-2": { const x = m(/^Solve for x: (.*) = (.*)$/, q, t); return `∀ x : Rat, ${L(x[1])} = ${L(x[2])} ↔ x = ${R(a[0])}`; }
    case "expand": { const x = m(/^Expand (\(.*\)\(.*\)) =/, q, t); return `∀ x : Rat, ${L(x[1])} = x^2 + ${R(a[0])} * x + ${R(a[1])}`; }
    case "dual": { const x = m(/^f\(x\) = (.*)\. Compute f\((-?\d+) \+ ε\)/, q, t); return `${dualPoly(x[1], x[2])} = (⟨${a[0]}, ${a[1]}⟩ : Dual)`; }
    case "quadratic-roots": {
      const x = m(/^Solve: (.*) = 0$/, q, t), r = a.length === 1 ? [a[0], a[0]] : a;
      return `∀ x : Rat, ${L(x[1])} = (x - ${R(r[0])}) * (x - ${R(r[1])})`;
    }
    case "inequality": { const x = m(/^Solve for x: (.*) (<=|>=|<|>) (-?\d+)$/, q, t); return `∀ x : Rat, ${L(x[1])} ${rel(x[2])} ${R(x[3])} ↔ x ${rel(s.relation)} ${R(a[0])}`; }
    case "system": {
      const x = m(/^Solve: (.*) and (.*)\. Give x, y\.$/, q, t);
      return `∀ x y : Rat, (${L(x[1])} ∧ ${L(x[2])}) ↔ (x = ${R(a[0])} ∧ y = ${R(a[1])})`;
    }
    case "f-eval": { const x = m(/^f\(x\) = (.*)\. What is f\((-?\d+)\)\?$/, q, t); return `${R(at(L(x[1]), "x", x[2]))} = ${R(a[0])}`; }
    case "slope": { const x = m(/\((-?\d+), (-?\d+)\) and \((-?\d+), (-?\d+)\)/, q, t); return `${R(x[4])} - ${R(x[2])} = ${R(a[0])} * (${R(x[3])} - ${R(x[1])})`; }
    case "intercept": {
      // Both points lie on one line through (0, b): (y₁ - b)x₂ = (y₂ - b)x₁, with x₁ ≠ x₂.
      const x = m(/\((-?\d+), (-?\d+)\) and \((-?\d+), (-?\d+)\)/, q, t);
      return `(${R(x[2])} - ${R(a[0])}) * ${R(x[3])} = (${R(x[4])} - ${R(a[0])}) * ${R(x[1])}`;
    }
    case "compose": { const x = m(/^f\(x\) = (.*) and g\(x\) = (.*)\. What is f\(g\((-?\d+)\)\)\?$/, q, t); return `${R(at(L(x[1]), "x", at(L(x[2]), "x", x[3])))} = ${R(a[0])}`; }
    case "inverse": { const x = m(/^f\(x\) = (.*)\. What is f⁻¹\((-?\d+)\)\?$/, q, t); return `${R(at(L(x[1]), "x", a[0]))} = ${R(x[2])}`; }
    case "vertex": {
      // The parabola is symmetric about x = h: its value at h + d and h - d agree for every d.
      const x = m(/^At what x does f\(x\) = (.*) reach its/, q, t), h = a[0];
      return `∀ d : Rat, ${at(L(x[1]), "x", `${R(h)} + d`)} = ${at(L(x[1]), "x", `${R(h)} - d`)}`;
    }
    case "exp-log": {
      const lg = q.match(/^log base (\d+) of (\S+) = \?$/), sv = q.match(/^Solve for x: (\d+)\^x = (\S+)$/), x = lg || sv;
      if (!x) throw new Error(`exp-log: question not in the expected form: ${q}`);
      return `${pow(x[1], a[0])} = ${R(x[2])}`;
    }
    case "factor-common": {
      // It expands back, a is positive, and a and b share no factor, so k is the greatest common factor.
      const x = m(/^Factor out the greatest common factor: (.*) = kx/, q, t);
      return `(∀ x : Rat, ${L(x[1])} = ${R(a[0])} * x * (${R(a[1])} * x + ${R(a[2])})) ∧ (0 : Int) < ${a[1]} ∧ Nat.gcd ${Math.abs(Number(a[1]))} ${Math.abs(Number(a[2]))} = 1`;
    }
    case "factor-trinomial": {
      const x = m(/^Factor (.*) = \(x \+ p\)/, q, t), r = a.length === 1 ? [a[0], a[0]] : a;
      return `∀ x : Rat, ${L(x[1])} = (x + ${R(r[0])}) * (x + ${R(r[1])})`;
    }
    case "diff-squares": {
      const x = m(/^Factor (.*) = \(ax/, q, t);
      return `(∀ x : Rat, ${L(x[1])} = (${R(a[0])} * x + ${R(a[1])}) * (${R(a[0])} * x - ${R(a[1])})) ∧ (0 : Rat) < ${a[0]} ∧ (0 : Rat) < ${a[1]}`;
    }
    case "complete-square": { const x = m(/^Write (.*) as \(x \+ h\)/, q, t); return `∀ x : Rat, ${L(x[1])} = (x + ${R(a[0])})^2 + ${R(a[1])}`; }
    case "quad-formula": {
      // A quadratic with leading coefficient A and these roots factors as A(x - r₁)(x - r₂): the roots are all of them.
      const x = m(/^Solve: (.*) = 0$/, q, t), A = coeffs(x[1])[1], r = a.length === 1 ? [a[0], a[0]] : a;
      return `∀ x : Rat, ${L(x[1])} = ${R(A)} * (x - ${R(r[0])}) * (x - ${R(r[1])})`;
    }
    case "discriminant": {
      const x = m(/^For (.*) = 0, give/, q, t), [, A, B, C] = coeffs(x[1]);
      return `(${R(`(${B})^2 - 4 * (${A}) * (${C})`)} = ${R(a[0])}) ∧ ((${R(a[0])} > 0 ∧ ${a[1]} = 2) ∨ (${R(a[0])} = 0 ∧ ${a[1]} = 1) ∨ (${R(a[0])} < 0 ∧ ${a[1]} = 0))`;
    }
    case "exp-rules": {
      // At x = 2 the sides agree only for the right n, since 2ⁿ is one-to-one.
      const x = m(/^(.*) = x\^n\. Give n\.$/, q, t);
      return `${R(L(x[1].replace(/x/g, "2")))} = ${pow(2, a[0])}`;
    }
    case "rational-expr": {
      const x = m(/^\((.*)\) ÷ \(x ([+-]) (\d+)\)/, q, t), pp = (x[2] === "-" ? "-" : "") + x[3];
      return `∀ x : Rat, ${L(x[1])} = (x + ${R(pp)}) * (x + ${R(a[0])})`;
    }
    case "abs-value": {
      // The two answers are exactly the solutions: omega decides it over the integers.
      const x = m(/^Solve \|(.*)\| = (\d+)$/, q, t);
      return `∀ x : Int, (${L(x[1])}).natAbs = ${x[2]} ↔ x = ${a[0]} ∨ x = ${a[1]}`;
    }
    default: throw new Error(`no specification for topic ${t}`);
  }
}

const out = [
  "-- Generated by scripts/teaching-answer-key.mjs from tests/teaching-answer-key/samples.json. Do not edit.",
  "import Teaching",
  "open Teaching.Foundations",
  "",
  "/-- Sum of dual numbers, for stating a polynomial at a + ε with Teaching's own product. -/",
  "def dadd (x y : Dual) : Dual := ⟨x.val + y.val, x.eps + y.eps⟩",
  "",
];
try {
  for (const s of samples) {
    const proof = s.topic === "dual" ? "by simp only [dadd, Dual.mul, Dual.pow, Dual.mk.injEq]; constructor <;> grind"
      : s.topic === "abs-value" ? "by omega"
      : s.topic === "factor-common" ? "by refine ⟨by grind, by decide, by decide⟩"
      : s.topic === "diff-squares" ? "by refine ⟨by grind, by grind, by grind⟩" : "by grind";
    out.push(`-- ${s.topic}: ${s.question}  [answer ${s.answer.join(", ")}${s.relation ? ", x " + s.relation : ""}]`);
    out.push(`example : ${spec(s)} := ${proof}`);
  }
} catch (e) { console.error(e.message); process.exit(1); }
out.push(`-- ${samples.length} samples`);
console.log(out.join("\n"));
