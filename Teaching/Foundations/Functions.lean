/-
Teaching library, foundations rung 3: functions. As in Number.lean and Algebra.lean: each theorem is
the fact a Tutor practice topic rests on (Tutor courses/math-foundations/tutorials.json, by topic id),
proved step by step with each step commented, then by one automatic tactic for comparison. Core Lean
only.

Crux record (CONTRACT.md), one per theorem below.
-/
import Teaching.Foundations.Algebra

namespace Teaching.Foundations

/-! ## f-eval: a function is a rule -/

/-- In Lean a function is a rule written `fun x => ...`; `f 3` applies it. The tutorial's example. -/
theorem f_eval_example : (fun x : Int => x ^ 2 - 2 * x + 5) (-1) = 8 := by
  show (-1) ^ 2 - 2 * (-1) + 5 = (8 : Int)   -- applying the rule is putting -1 in for x
  decide                                     -- 1 + 2 + 5

/-! ## slope: rise over run -/

/-- Every two points on the line y = m x + k give the same rise over run, m.
Crux: that the slope does not depend on which two points are chosen. Disposition: proved; the rise
is m times the run, so dividing by the run (not zero) leaves m. -/
theorem slope_of_line (m k x₁ x₂ : Rat) (h : x₁ ≠ x₂) :
    ((m * x₂ + k) - (m * x₁ + k)) / (x₂ - x₁) = m := by
  have run : x₂ - x₁ ≠ 0 := by grind                                   -- the run is not zero
  calc ((m * x₂ + k) - (m * x₁ + k)) / (x₂ - x₁)
      = (m * (x₂ - x₁)) / (x₂ - x₁) := by grind                        -- the k cancels; m factors out
    _ = m := by grind                                                  -- divide by the run

example : ((11 : Rat) - 2) / (4 - 1) = 3 := by grind   -- the tutorial's example

/-! ## intercept: where the line crosses the y-axis -/

/-- If (x₁, y₁) is on y = m x + k, then k = y₁ - m x₁: the intercept from one point and the slope.
Crux: solving for k. Disposition: proved; take m x₁ from both sides. -/
theorem intercept_from_point (m k x₁ y₁ : Rat) (h : y₁ = m * x₁ + k) : k = y₁ - m * x₁ := by grind

example : (7 : Rat) - 2 * 2 = 3 := by grind   -- the tutorial's example: m = 2 through (2, 7)

/-! ## compose: chaining functions -/

/-- f(g(x)) is g first, then f: composition, `f ∘ g`, works inside out.
Crux: the order. Disposition: proved; it is the definition of `Function.comp`. -/
theorem comp_inside_out (f g : Int → Int) (x : Int) : (f ∘ g) x = f (g x) := rfl

example : ((fun x : Int => 2 * x + 1) ∘ (fun x => x - 3)) 5 = 5 := by decide   -- the tutorial's example: f(g(5)) = f(2) = 5

/-! ## inverse: running a function backwards -/

/-- For f(x) = a x + b with a ≠ 0, g(y) = (y - b)/a undoes f, both ways round.
Crux: that g undoes f and f undoes g. Disposition: proved; each direction is one calculation. -/
theorem linear_inverse (a b : Rat) (ha : a ≠ 0) :
    (∀ x, (a * x + b - b) / a = x) ∧ (∀ y, a * ((y - b) / a) + b = y) := by
  constructor
  · intro x; grind      -- g(f(x)): take b off, divide by a, back to x
  · intro y; grind      -- f(g(y)): times a, add b, back to y

example : (3 : Rat) * 4 - 2 = 10 := by grind   -- the tutorial's example, its check: f(4) = 10, so f⁻¹(10) = 4

/-! ## vertex: the turning point of a parabola -/

/-- f(x) = a x² + b x + c takes the same value at x = 0 and at x = -b/a.
Crux: finding two equal heights without trying values. Disposition: proved; at -b/a the x terms
factor as x(ax + b), and ax + b is zero there. -/
theorem same_height (a b c : Rat) (ha : a ≠ 0) :
    a * (-b / a) ^ 2 + b * (-b / a) + c = a * 0 ^ 2 + b * 0 + c := by
  have zero : a * (-b / a) + b = 0 := by grind     -- a times -b/a is -b
  calc a * (-b / a) ^ 2 + b * (-b / a) + c
      = (-b / a) * (a * (-b / a) + b) + c := by grind   -- factor out x = -b/a
    _ = c := by rw [zero]; grind                        -- the bracket is zero
    _ = a * 0 ^ 2 + b * 0 + c := by grind                -- and c is f(0)

/-- The parabola is symmetric about x = -b/(2a): equal heights at equal distances either side.
So the vertex, the one point with no partner, is at -b/(2a), halfway between 0 and -b/a.
Crux: the symmetry. Disposition: proved; both sides expand to the same polynomial in t. -/
theorem symmetric_about_vertex (a b c t : Rat) (ha : a ≠ 0) :
    let h := -b / (2 * a)
    a * (h + t) ^ 2 + b * (h + t) + c = a * (h - t) ^ 2 + b * (h - t) + c := by
  intro h
  have : 2 * a * h + b = 0 := by grind      -- 2a times -b/(2a) is -b
  grind                                     -- the difference is 2t(2ah + b), which is 0

-- the tutorial's example: 2x² - 8x + 3 has the same height at 2 + d and 2 - d, so its vertex is at x = 2
example (d : Rat) : 2 * (2 + d) ^ 2 - 8 * (2 + d) + 3 = 2 * (2 - d) ^ 2 - 8 * (2 - d) + 3 := by grind

/-! ## exp-log: a logarithm undoes a power -/

/-- For a base of at least 2, powers are distinct: b^m = b^n only when m = n. That is what lets a
logarithm be "the" exponent.
Crux: injectivity. Disposition: proved; powers of such a base strictly increase
(`Nat.pow_lt_pow_right`), so a smaller exponent can never give the same power as a larger one. -/
theorem pow_inj (b m n : Nat) (hb : 2 ≤ b) (h : b ^ m = b ^ n) : m = n := by
  have one_lt : 1 < b := by omega
  rcases Nat.lt_trichotomy m n with lt | eq | gt
  · have : b ^ m < b ^ n := Nat.pow_lt_pow_right one_lt lt   -- smaller exponent, smaller power
    omega                                                    -- contradicts b^m = b^n
  · exact eq
  · have : b ^ n < b ^ m := Nat.pow_lt_pow_right one_lt gt   -- the same the other way round
    omega

/-- The core library's one-line form of the same fact. -/
example (b m n : Nat) (hb : 1 < b) : b ^ m = b ^ n ↔ m = n := Nat.pow_right_inj hb

example : (2 : Nat) ^ 3 = 8 := by decide   -- so log base 2 of 8 is 3

example : (1 / 4 : Rat) = 1 / 2 ^ 2 := by grind   -- the tutorial's example: 1/4 = 2⁻², so log base 2 of 1/4 is -2

/-! ## dual-chain: slopes multiply through a composition -/

/-- (u + vε)ⁿ⁺¹ = uⁿ⁺¹ + (n + 1)uⁿv ε: putting a value u carrying slope v into xⁿ⁺¹ multiplies the slope by
the derivative (n + 1)uⁿ. The chain rule, for powers.
Crux: the induction step carries v along unchanged. Disposition: proved by induction on n. -/
theorem dual_pow_slope (u v : Rat) (n : Nat) : Dual.pow ⟨u, v⟩ (n + 1) = ⟨u ^ (n + 1), (n + 1) * u ^ n * v⟩ := by
  induction n with
  | zero =>
    simp only [Dual.pow, Dual.mul, Dual.mk.injEq]
    constructor <;> grind                 -- (1 + 0ε)(u + vε) = u + vε
  | succ k ih =>
    rw [Dual.pow, ih]
    simp only [Dual.mul, Dual.mk.injEq]
    constructor
    · grind                               -- uᵏ⁺¹ · u
    · push_cast; grind                    -- uᵏ⁺¹v + (k + 1)uᵏv · u = (k + 2)uᵏ⁺¹v

-- the tutorial's example: g(1 + ε) = 3 + 2ε, and f(x) = x² gives (3 + 2ε)² = 9 + 12ε
example : Dual.pow ⟨3, 2⟩ 2 = ⟨9, 12⟩ := (dual_pow_slope 3 2 1).trans (by simp only [Dual.mk.injEq]; constructor <;> grind)

/-! ## dual-tangent: a point and a slope make the tangent line -/

/-- The line through (a, v) with slope m is y = mx + (v - ma).
Crux: c is not f(0) but the line's own crossing. Disposition: proved. -/
theorem tangent_line (v m a x : Rat) : v + m * (x - a) = m * x + (v - m * a) := by
  grind                                   -- distribute m and regroup

example (x : Rat) : 9 + 6 * (x - 3) = 6 * x - 9 := by grind   -- the tutorial's example: f(x) = x² at x = 3

/-! ## dual-newton: slide down the tangent to zero -/

/-- The tangent at a, with height h and slope s ≠ 0, is zero at x = a - h/s: Newton's step.
Crux: solving one linear equation, which needs s ≠ 0 (a flat tangent never reaches zero). Disposition:
proved. -/
theorem newton_step (h s a : Rat) (hs : s ≠ 0) : h + s * ((a - h / s) - a) = 0 := by
  grind                                   -- s · (-h/s) = -h

-- the tutorial's example: x² - 2 from x = 1 has height -1 and slope 2, so the step lands at 3/2
example : (-1 : Rat) + 2 * ((3 / 2) - 1) = 0 := by grind

end Teaching.Foundations
