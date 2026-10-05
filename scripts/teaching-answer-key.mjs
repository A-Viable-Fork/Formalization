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
function dualPoly(f, a, P = `(⟨${a}, 1⟩ : Dual)`) {
  const [c3, c2, c1, c0] = coeffs(f);
  const c = [c0, c1, c2, c3];
  const k = (v) => `(⟨${v}, 0⟩ : Dual)`;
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
    case "pythagoras": {
      const lg = q.match(/legs (\d+) and (\d+)/), hl = q.match(/hypotenuse (\d+) and one leg (\d+)/);
      if (lg) return `(${lg[1]} : Rat)^2 + ${lg[2]}^2 = ${R(a[0])}^2 ∧ (0 : Rat) < ${a[0]}`;
      if (hl) return `(${hl[2]} : Rat)^2 + ${R(a[0])}^2 = ${hl[1]}^2 ∧ (0 : Rat) < ${a[0]}`;
      throw new Error(`pythagoras: question not in the expected form: ${q}`);
    }
    case "similar": { const x = m(/AB = (\d+), BC = (\d+) and DE = (\d+)/, q, t); return `${R(a[0])} * ${x[1]} = ${x[3]} * ${x[2]}`; }
    case "angles": {
      const tri = q.match(/triangle are (\d+)° and (\d+)°/), poly = q.match(/polygon with (\d+) sides/), sup = q.match(/one is (\d+)°/);
      if (tri) return `${R(tri[1])} + ${tri[2]} + ${R(a[0])} = 180`;
      if (poly) return `(${poly[1]} : Rat) * ${R(a[0])} = (${poly[1]} - 2) * 180`;
      if (sup) return `${R(sup[1])} + ${R(a[0])} = 180`;
      throw new Error(`angles: question not in the expected form: ${q}`);
    }
    case "area": {
      const tri = q.match(/base (\d+) and height (\d+)/), circ = q.match(/radius (\d+)/), rect = q.match(/is (\d+) by (\d+).* (\d+) times/);
      if (tri) return `2 * ${R(a[0])} = ${tri[1]} * ${tri[2]}`;
      if (circ) return `${R(a[0])} = (${circ[1]} : Rat)^2`;
      if (rect) return `${R(a[0])} = (${rect[3]} * ${rect[1]} : Rat) * (${rect[3]} * ${rect[2]})`;
      throw new Error(`area: question not in the expected form: ${q}`);
    }
    case "distance-midpoint": {
      const x = m(/\((-?\d+), (-?\d+)\) and \((-?\d+), (-?\d+)\)/, q, t);
      if (q.startsWith("What is the distance")) return `${R(a[0])}^2 = (${R(x[3])} - ${R(x[1])})^2 + (${R(x[4])} - ${R(x[2])})^2 ∧ (0 : Rat) < ${a[0]}`;
      return `2 * ${R(a[0])} = ${R(x[1])} + ${R(x[3])} ∧ 2 * ${R(a[1])} = ${R(x[2])} + ${R(x[4])}`;
    }
    case "trig-ratios": {
      // The ratios' definitions, in the right triangle the question names (its sides checked to be one).
      const x = m(/sides (\d+), (\d+) and (\d+), θ is the angle opposite the side (\d+)\. What is (sin|cos|tan) θ/, q, t);
      const opp = x[4], adj = opp === x[1] ? x[2] : x[1], hyp = x[3];
      const ratio = x[5] === "sin" ? `${opp} / ${hyp}` : x[5] === "cos" ? `${adj} / ${hyp}` : `${opp} / ${adj}`;
      return `(${x[1]} : Rat)^2 + ${x[2]}^2 = ${x[3]}^2 ∧ ${R(a[0])} = ${R(ratio)}`;
    }
    case "unit-circle": {
      // A second route, not a proof (core Lean has no sine): the special triangles give the square of the value
      // (0, 1/4 from half an equilateral triangle, 3/4, 1), and the quadrant gives its sign.
      const x = m(/^What is (sin|cos) (\d+)°\?$/, q, t), deg = Number(x[2]);
      const toRef = (d) => { const r = d % 180; return r > 90 ? 180 - r : r; };
      const ref = toRef(x[1] === "sin" ? deg : (90 - deg + 360) % 360);
      const sq = { 0: "0", 30: "1/4", 60: "3/4", 90: "1" }[ref];
      const sinAt = (d) => (d % 360 === 0 || d % 360 === 180 ? 0 : d % 360 < 180 ? 1 : -1);
      const sign = x[1] === "sin" ? sinAt(deg) : sinAt((90 - deg + 360) % 360);
      return `${R(a[0])}^2 = ${R(sq)} ∧ ${sign > 0 ? `(0 : Rat) < ${a[0]}` : sign < 0 ? `${R(a[0])} < 0` : `${R(a[0])} = 0`}`;
    }
    case "radians": {
      const d2r = q.match(/^Write (\S+)° in radians as kπ/), r2d = q.match(/^How many degrees is (\S+)π radians/);
      if (d2r) return `${R(a[0])} * 180 = ${R(d2r[1])}`;
      if (r2d) return `${R(a[0])} = ${R(r2d[1])} * 180`;
      throw new Error(`radians: question not in the expected form: ${q}`);
    }
    case "identities": {
      // sin² + cos² = 1 with the quadrant's signs; for tan, the missing value is recovered from the answer.
      const x = m(/^(sin|cos) θ = (-?\d+\/\d+), and θ is in quadrant (I|II|III|IV)\. What is (sin|cos|tan) θ\?$/, q, t);
      const quad = ["I", "II", "III", "IV"].indexOf(x[3]) + 1, sPos = quad <= 2, cPos = quad === 1 || quad === 4;
      const g = R(x[2]), A = R(a[0]);
      const sv = x[1] === "sin" ? g : x[4] === "sin" ? A : `(${A} * ${g})`;   // given cos, want tan: sin = tan · cos
      const cv = x[1] === "cos" ? g : x[4] === "cos" ? A : `(${g} / ${A})`;   // given sin, want tan: cos = sin / tan
      return `${sv}^2 + ${cv}^2 = 1 ∧ ${sPos ? `(0 : Rat) < ${sv}` : `${sv} < 0`} ∧ ${cPos ? `(0 : Rat) < ${cv}` : `${cv} < 0`}${x[4] === "tan" ? ` ∧ ${A} ≠ 0` : ""}`;
    }
    case "vectors": {
      const len = q.match(/^How long is the vector \((-?\d+), (-?\d+)\)/);
      if (len) return `${R(a[0])}^2 = ${R(len[1])}^2 + ${R(len[2])}^2 ∧ (0 : Rat) < ${a[0]}`;
      const uv = m(/u = \((-?\d+), (-?\d+)\)(?: and v = \((-?\d+), (-?\d+)\))?\. What is (u \+ v|-?\d+u|the dot product)/, q, t);
      if (uv[5] === "u + v") return `${R(a[0])} = ${R(uv[1])} + ${R(uv[3])} ∧ ${R(a[1])} = ${R(uv[2])} + ${R(uv[4])}`;
      if (uv[5].endsWith("u")) { const k = uv[5].slice(0, -1); return `${R(a[0])} = ${R(k)} * ${R(uv[1])} ∧ ${R(a[1])} = ${R(k)} * ${R(uv[2])}`; }
      return `${R(a[0])} = ${R(uv[1])} * ${R(uv[3])} + ${R(uv[2])} * ${R(uv[4])}`;
    }
    case "dual-product": case "dual-quotient": {
      const ds = [...q.matchAll(/\((-?\d+) ([+-]) (\d*)ε\)/g)].map((x) => [x[1], (x[2] === "-" ? "-" : "") + (x[3] || "1")]);
      if (t === "dual-product") return `Dual.mul (⟨${ds[0][0]}, ${ds[0][1]}⟩ : Dual) ⟨${ds[1][0]}, ${ds[1][1]}⟩ = ⟨${a[0]}, ${a[1]}⟩`;
      return `Dual.mul (⟨${ds[0][0]}, ${ds[0][1]}⟩ : Dual) ⟨${a[0]}, ${a[1]}⟩ = ⟨1, 0⟩`;   // the answer is the inverse: it multiplies to 1
    }
    case "dual-second": {
      const x = m(/^f\(x\) = (.*)\. Compute f\((-?\d+) \+ ε\)/, q, t), [c3, c2, c1, c0] = coeffs(x[1]);
      const P = `(⟨${x[2]}, 1, 0⟩ : Dual2)`, k = (v) => `(⟨${v}, 0, 0⟩ : Dual2)`;
      return `d2add (d2add (Dual2.mul ${k(c3)} (Dual2.pow ${P} 3)) (Dual2.mul ${k(c2)} (Dual2.pow ${P} 2))) (d2add (Dual2.mul ${k(c1)} ${P}) ${k(c0)}) = (⟨${a[0]}, ${a[1]}, ${a[2]}⟩ : Dual2)`;
    }
    case "dual-chain": {
      const x = m(/^g\(x\) = (.*) and f\(x\) = (.*)\. Compute f\(g\((-?\d+) \+ ε\)\)/, q, t);
      return `${dualPoly(x[2], null, `(${dualPoly(x[1], x[3])})`)} = (⟨${a[0]}, ${a[1]}⟩ : Dual)`;   // f evaluated on the dual number g(a + ε)
    }
    case "dual-tangent": {
      const x = m(/^f\(x\) = (.*)\. Use f\((-?\d+) \+ ε\)/, q, t);
      return `${dualPoly(x[1], x[2])} = (⟨${R(a[0])} * ${x[2]} + ${R(a[1])}, ${a[0]}⟩ : Dual)`;   // the line's value and slope at a
    }
    case "dual-newton": {
      const x = m(/^f\(x\) = x² - (\d+)\. Starting at x = (\d+)/, q, t), N = Number(x[1]), A = Number(x[2]), fa = A * A - N, sl = 2 * A;
      return `${dualPoly(`x² - ${N}`, A)} = (⟨${fa}, ${sl}⟩ : Dual) ∧ ${R(fa)} + ${sl} * (${R(a[0])} - ${A}) = 0`;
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
  "/-- Sum of second-order dual numbers (ε³ = 0). -/",
  "def d2add (x y : Dual2) : Dual2 := ⟨x.val + y.val, x.d1 + y.d1, x.d2 + y.d2⟩",
  "",
];
try {
  for (const s of samples) {
    const proof = ["dual", "dual-product", "dual-quotient", "dual-chain", "dual-tangent"].includes(s.topic) ? "by simp only [dadd, Dual.mul, Dual.pow, Dual.mk.injEq]; constructor <;> grind"
      : s.topic === "dual-newton" ? "by refine ⟨by simp only [dadd, Dual.mul, Dual.pow, Dual.mk.injEq]; constructor <;> grind, by grind⟩"
      : s.topic === "dual-second" ? "by simp only [d2add, Dual2.mul, Dual2.pow, Dual2.mk.injEq]; refine ⟨?_, ?_, ?_⟩ <;> grind"
      : s.topic === "abs-value" ? "by omega"
      : s.topic === "factor-common" ? "by refine ⟨by grind, by decide, by decide⟩"
      : s.topic === "diff-squares" ? "by refine ⟨by grind, by grind, by grind⟩" : "by grind";
    out.push(`-- ${s.topic}: ${s.question}  [answer ${s.answer.join(", ")}${s.relation ? ", x " + s.relation : ""}]`);
    out.push(`example : ${spec(s)} := ${proof}`);
  }
} catch (e) { console.error(e.message); process.exit(1); }
out.push(`-- ${samples.length} samples`);
console.log(out.join("\n"));
