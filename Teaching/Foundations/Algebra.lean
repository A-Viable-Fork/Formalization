/-
Teaching library, foundations rung 2: algebra. As in Number.lean: each theorem is the fact a Tutor
practice topic rests on (Tutor courses/math-foundations/tutorials.json, by topic id), proved step by
step with each step commented, then by one automatic tactic for comparison. Core Lean only.

Crux record (CONTRACT.md), one per theorem below.
-/
namespace Teaching.Foundations

/-! ## evaluate: putting a number in for x -/

/-- The tutorial's expression as a function, so "put -2 in for x" is applying it. -/
def evalEx (x : Int) : Int := 3 * x ^ 2 - 4 * x + 1

/-- Crux: keeping the sign of a negative input through the square. Disposition: proved, by unfolding
the definition and computing; Lean keeps the brackets around -2 for us. -/
theorem evalEx_neg_two : evalEx (-2) = 21 := by
  unfold evalEx   -- 3 * (-2)^2 - 4 * (-2) + 1
  decide          -- 12 + 8 + 1

example : evalEx (-2) = 21 := evalEx_neg_two   -- the tutorial's example: if x = -2, 3x² - 4x + 1 is 21

/-! ## linear-1: solving ax + b = c -/

/-- When a ≠ 0, ax + b = c exactly when x = (c - b)/a.
Crux: undoing in reverse order (the constant first, then the coefficient). Disposition: proved; each
direction is two moves of the balance, each justified by `grind`. -/
theorem solve_linear (a b c x : Rat) (ha : a ≠ 0) : a * x + b = c ↔ x = (c - b) / a := by
  constructor
  · intro h
    have h1 : a * x = c - b := by grind      -- take b from both sides
    calc x = (a * x) / a := by grind         -- multiplying by a then dividing by a changes nothing
      _ = (c - b) / a := by rw [h1]          -- so divide both sides by a
  · intro h
    rw [h]                                   -- put the answer back in: the check
    grind

example (x : Rat) : 4 * x - 7 = 9 ↔ x = 4 := by grind   -- the tutorial's example, one tactic

/-! ## linear-2: x on both sides -/

/-- When a ≠ c, ax + b = cx + d exactly when x = (d - b)/(a - c).
Crux: gathering the x terms on one side. Disposition: proved; it becomes linear-1 with coefficient
a - c, which is not zero. -/
theorem solve_both_sides (a b c d x : Rat) (hac : a ≠ c) :
    a * x + b = c * x + d ↔ x = (d - b) / (a - c) := by
  have hne : a - c ≠ 0 := by grind               -- a ≠ c, so a - c ≠ 0
  have gather : a * x + b = c * x + d ↔ (a - c) * x + b = d := by
    constructor <;> intro h <;> grind            -- take cx from both sides
  rw [gather]
  exact solve_linear (a - c) b d x hne           -- now it is a one-step equation

example (x : Rat) : 5 * x + 2 = 2 * x + 11 ↔ x = 3 := by grind   -- the tutorial's example

/-! ## expand: (x + a)(x + b) -/

/-- (x + a)(x + b) = x² + (a + b)x + ab.
Crux: the two cross terms combining into the middle term. Disposition: proved, by distributing once
on each side (`Int.add_mul`, `Int.mul_add`) and collecting. -/
theorem expand_product (x a b : Int) : (x + a) * (x + b) = x ^ 2 + (a + b) * x + a * b := by
  calc (x + a) * (x + b)
      = x * (x + b) + a * (x + b) := by rw [Int.add_mul]          -- distribute (x + a)
    _ = (x * x + x * b) + (a * x + a * b) := by rw [Int.mul_add, Int.mul_add]  -- distribute each
    _ = x ^ 2 + (a + b) * x + a * b := by grind                   -- x*x is x²; xb + ax is (a+b)x

example (x : Int) : (x - 4) * (x + 1) = x ^ 2 - 3 * x - 4 := by grind   -- the tutorial's example

/-! ## quadratic-roots: a product is zero only when a factor is -/

/-- (x - p)(x - q) = 0 exactly when x = p or x = q.
Crux: the zero-product property, which turns one quadratic equation into two linear ones.
Disposition: cited, `Int.mul_eq_zero` from core Lean. -/
theorem roots_of_factored (x p q : Int) : (x - p) * (x - q) = 0 ↔ x = p ∨ x = q := by
  rw [Int.mul_eq_zero]   -- a product is zero exactly when one factor is
  omega                  -- x - p = 0 is x = p, and x - q = 0 is x = q

/-- The tutorial's example: x² - x - 6 = (x - 3)(x + 2), so x = 3 or x = -2. -/
example (x : Int) : x ^ 2 - x - 6 = 0 ↔ x = 3 ∨ x = -2 := by
  have : x ^ 2 - x - 6 = (x - 3) * (x - (-2)) := by grind   -- factor
  rw [this, roots_of_factored]

/-! ## inequality: dividing by a negative flips the sign -/

/-- Multiplying both sides of a < b by a negative number reverses the inequality.
Crux: why the flip. Disposition: proved; multiplying by -c, which is positive, keeps the order
(`Rat.mul_lt_mul_right`), and then taking the opposite of both sides reverses it. -/
theorem lt_flip_of_neg (a b c : Rat) (hc : c < 0) (h : a < b) : b * c < a * c := by
  have pos : 0 < -c := by grind                        -- -c is positive
  have keep : a * -c < b * -c := (Rat.mul_lt_mul_right pos).mpr h   -- a positive factor keeps the order
  grind                                                -- negate both sides: the order reverses

/-- The tutorial's example: -3x + 4 < 10 gives x > -2. Here `grind` does it in one step, since it
is linear. -/
example (x : Rat) (h : -3 * x + 4 < 10) : x > -2 := by grind

/-! ## system: two equations, two unknowns -/

/-- Adding two true equations gives a true equation: the move elimination is built on.
Crux: that adding equations loses no solutions. Disposition: proved; equals added to equals. -/
theorem add_equations (a b c d : Int) (h1 : a = b) (h2 : c = d) : a + c = b + d := by
  rw [h1, h2]

/-- The tutorial's example, solved by elimination: adding the equations gives 2x = 6. -/
theorem system_example (x y : Int) : x + y = 5 ∧ x - y = 1 ↔ x = 3 ∧ y = 2 := by
  constructor
  · intro ⟨h1, h2⟩
    have sum : (x + y) + (x - y) = 5 + 1 := add_equations _ _ _ _ h1 h2  -- add the equations
    have hx : x = 3 := by omega                                          -- 2x = 6
    exact ⟨hx, by omega⟩                                                 -- then y = 5 - 3
  · intro ⟨hx, hy⟩
    subst hx hy
    decide                                                               -- the check

/-! ## dual: numbers with ε² = 0 carry a value and a slope -/

/-- a + bε, kept as the pair (value, ε coefficient). The one rule is ε² = 0. -/
structure Dual where
  val : Rat
  eps : Rat

namespace Dual

/-- (a + bε)(c + dε) = ac + (ad + bc)ε + bdε², and the last term is dropped because ε² = 0. -/
def mul (x y : Dual) : Dual := ⟨x.val * y.val, x.val * y.eps + x.eps * y.val⟩

/-- x to the power n, by repeated multiplication. -/
def pow (x : Dual) : Nat → Dual
  | 0 => ⟨1, 0⟩
  | n + 1 => mul (pow x n) x

end Dual

/-- ε itself squares to zero: the rule the whole topic rests on.
Crux: none; it is the definition of the product read at (0 + 1ε)(0 + 1ε). Disposition: proved by
computing both coordinates. -/
theorem eps_sq_zero : Dual.mul ⟨0, 1⟩ ⟨0, 1⟩ = ⟨0, 0⟩ := by
  simp only [Dual.mul]                    -- the product's two coordinates
  congr 1 <;> grind                       -- 0·0 = 0 and 0·1 + 1·0 = 0

/-- The product rule hides in the ε coefficient: the slope of a product is ad + bc.
Crux: reading b and d as slopes. Disposition: proved; it is the definition, stated as the learner meets it. -/
theorem dual_product (a b c d : Rat) : Dual.mul ⟨a, b⟩ ⟨c, d⟩ = ⟨a * c, a * d + b * c⟩ := by
  rfl                                     -- exactly the rule for multiplying

/-- (a + ε)ⁿ⁺¹ = aⁿ⁺¹ + (n + 1)aⁿ ε: the ε coefficient is the power rule's slope.
Crux: the induction step, where the slope grows by one more copy of aⁿ. Disposition: proved by
induction on n. -/
theorem dual_pow (a : Rat) (n : Nat) : Dual.pow ⟨a, 1⟩ (n + 1) = ⟨a ^ (n + 1), (n + 1) * a ^ n⟩ := by
  induction n with
  | zero =>
    simp only [Dual.pow, Dual.mul]        -- (1 + 0ε)(a + ε)
    congr 1 <;> grind                     -- value a, slope 1
  | succ k ih =>
    rw [Dual.pow, ih]                     -- one more factor of (a + ε) on what we had
    simp only [Dual.mul]
    congr 1
    · grind                               -- aᵏ⁺¹ · a = aᵏ⁺²
    · push_cast; grind                    -- aᵏ⁺¹ · 1 + (k + 1)aᵏ · a = (k + 2)aᵏ⁺¹

-- (2 + ε)³ = 8 + 12ε: 12 is 3x² at x = 2, the tutorial's example
example : Dual.pow ⟨2, 1⟩ 3 = ⟨8, 12⟩ := (dual_pow 2 2).trans (by congr 1 <;> grind)

end Teaching.Foundations
