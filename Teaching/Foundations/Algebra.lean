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

/-! ## dual-product: the product rule in the ε coefficient -/

/-- The ε coefficient of a product is ad + bc: the product rule, (uv)′ = uv′ + u′v.
Crux: none beyond the definition of the product; the lesson is reading b and d as slopes. Disposition:
proved, by computing. -/
theorem product_rule_slope (a b c d : Rat) : (Dual.mul ⟨a, b⟩ ⟨c, d⟩).eps = a * d + b * c := rfl

/-- Order does not matter: (a + bε)(c + dε) = (c + dε)(a + bε).
Crux: the cross terms ad and bc swap places. Disposition: proved, by computing both coordinates. -/
theorem dual_mul_comm (x y : Dual) : Dual.mul x y = Dual.mul y x := by
  simp only [Dual.mul, Dual.mk.injEq]     -- compare value and ε parts
  constructor <;> grind                   -- ac = ca, ad + bc = cb + da

-- the tutorial's example: (3 + 2ε)(5 - ε) = 15 + 7ε
example : Dual.mul ⟨3, 2⟩ ⟨5, -1⟩ = ⟨15, 7⟩ := by
  simp only [Dual.mul, Dual.mk.injEq]; constructor <;> grind

/-! ## dual-quotient: 1/(a + bε) = 1/a - (b/a²)ε -/

/-- For a ≠ 0, (a + bε)(1/a - (b/a²)ε) = 1: so 1/(a + bε) = 1/a - (b/a²)ε, and the slope of 1/x is -1/x².
Crux: solving for the inverse coordinate by coordinate. Disposition: proved, using a ≠ 0. -/
theorem dual_inv (a b : Rat) (ha : a ≠ 0) : Dual.mul ⟨a, b⟩ ⟨1 / a, -b / a ^ 2⟩ = ⟨1, 0⟩ := by
  simp only [Dual.mul, Dual.mk.injEq]
  constructor
  · grind                                 -- a · (1/a) = 1
  · grind                                 -- a · (-b/a²) + b · (1/a) = -b/a + b/a = 0

-- the tutorial's example: 1/(2 + ε) = 1/2 - (1/4)ε
example : Dual.mul ⟨2, 1⟩ ⟨1 / 2, -1 / 4⟩ = ⟨1, 0⟩ := by
  simp only [Dual.mul, Dual.mk.injEq]; constructor <;> grind

/-! ## dual-second: with ε³ = 0, the ε² coefficient keeps the bend -/

/-- a + bε + cε², with the rule ε³ = 0. -/
structure Dual2 where
  val : Rat
  d1 : Rat
  d2 : Rat

namespace Dual2

/-- (a + bε + cε²)(d + eε + fε²), dropping ε³ and ε⁴. -/
def mul (x y : Dual2) : Dual2 :=
  ⟨x.val * y.val, x.val * y.d1 + x.d1 * y.val, x.val * y.d2 + x.d1 * y.d1 + x.d2 * y.val⟩

def pow (x : Dual2) : Nat → Dual2
  | 0 => ⟨1, 0, 0⟩
  | n + 1 => mul (pow x n) x

end Dual2

/-- (a + ε)ⁿ⁺² = aⁿ⁺² + (n + 2)aⁿ⁺¹ε + ((n + 2)(n + 1)/2)aⁿε², with ε³ = 0: the ε² coefficient is half the
second derivative of xⁿ⁺².
Crux: the induction step, where the ε² coefficient gathers (n + 2)aⁿ⁺¹ from the slope times ε. Disposition:
proved by induction on n. -/
theorem dual2_pow (a : Rat) (n : Nat) :
    Dual2.pow ⟨a, 1, 0⟩ (n + 2) = ⟨a ^ (n + 2), (n + 2) * a ^ (n + 1), (n + 2) * (n + 1) / 2 * a ^ n⟩ := by
  induction n with
  | zero =>
    simp only [Dual2.pow, Dual2.mul, Dual2.mk.injEq]   -- (a + ε)² = a² + 2aε + ε²
    refine ⟨?_, ?_, ?_⟩ <;> grind
  | succ k ih =>
    rw [Dual2.pow, ih]                    -- one more factor of (a + ε)
    simp only [Dual2.mul, Dual2.mk.injEq]
    refine ⟨?_, ?_, ?_⟩
    · grind                               -- the value: aᵏ⁺³
    · push_cast; grind                    -- the slope: aᵏ⁺² + (k + 2)aᵏ⁺² = (k + 3)aᵏ⁺²
    · push_cast; grind                    -- the bend: (k + 2)aᵏ⁺¹ + ((k + 2)(k + 1)/2)aᵏ⁺¹ = ((k + 3)(k + 2)/2)aᵏ⁺¹

-- the tutorial's example: (2 + ε)³ = 8 + 12ε + 6ε² when ε³ = 0
example : Dual2.pow ⟨2, 1, 0⟩ 3 = ⟨8, 12, 6⟩ := (dual2_pow 2 1).trans (by simp only [Dual2.mk.injEq]; refine ⟨?_, ?_, ?_⟩ <;> grind)

/-! ## factor-common: taking out the greatest common factor -/

/-- Factoring undoes expanding: kx(ax + b) = kax² + kbx.
Crux: none beyond distributing; the work in practice is finding k. Disposition: proved, by distributing
(`Int.mul_add`) and collecting. -/
theorem factor_out (k a b x : Int) : k * x * (a * x + b) = k * a * x ^ 2 + k * b * x := by
  rw [Int.mul_add]                        -- kx·ax + kx·b
  grind                                   -- kx·ax is kax², kx·b is kbx

example (x : Int) : 6 * x ^ 2 + 9 * x = 3 * x * (2 * x + 3) := by grind   -- the tutorial's example

/-! ## factor-trinomial: two numbers with sum b and product c -/

/-- If p + q = b and pq = c, then x² + bx + c = (x + p)(x + q).
Crux: seeing that the middle coefficient is a sum and the constant a product. Disposition: proved, by
substituting b and c and expanding. -/
theorem factor_sum_product (x p q b c : Int) (hb : p + q = b) (hc : p * q = c) :
    x ^ 2 + b * x + c = (x + p) * (x + q) := by
  subst hb hc                             -- b is p + q, c is pq
  grind                                   -- (x + p)(x + q) = x² + (p + q)x + pq

example (x : Int) : x ^ 2 - x - 12 = (x + 3) * (x - 4) := by grind   -- the tutorial's example

/-! ## diff-squares: A² - B² = (A + B)(A - B) -/

/-- A² - B² = (A + B)(A - B).
Crux: the cross terms AB and -AB cancelling. Disposition: proved, by expanding the right side. -/
theorem diff_sq (A B : Int) : A ^ 2 - B ^ 2 = (A + B) * (A - B) := by
  calc A ^ 2 - B ^ 2
      = A * A - B * B := by grind                      -- a square is a number times itself
    _ = (A * A - A * B) + (B * A - B * B) := by grind  -- add AB and take it away again
    _ = (A + B) * (A - B) := by grind                  -- the two halves are A(A - B) and B(A - B)

example (x : Int) : 4 * x ^ 2 - 25 = (2 * x + 5) * (2 * x - 5) := by grind   -- the tutorial's example

/-! ## complete-square: x² + bx + c = (x + b/2)² + (c - (b/2)²) -/

/-- Every monic quadratic is a shifted square: x² + bx + c = (x + b/2)² + (c - (b/2)²).
Crux: halving b, because the square's middle term is 2·(b/2)·x. Disposition: proved, by expanding. -/
theorem complete_sq (x b c : Rat) : x ^ 2 + b * x + c = (x + b / 2) ^ 2 + (c - (b / 2) ^ 2) := by
  grind                                   -- (x + b/2)² = x² + bx + (b/2)²; the (b/2)² cancel

example (x : Rat) : x ^ 2 + 6 * x + 2 = (x + 3) ^ 2 - 7 := by grind   -- the tutorial's example

/-! ## quad-formula: x = (-b ± √(b² - 4ac)) / 2a -/

/-- With d² = b² - 4ac and a ≠ 0, ax² + bx + c = 0 exactly when x = (-b + d)/2a or x = (-b - d)/2a.
Core Lean has no square root on the rationals, so the root of the discriminant is named d and given by
its square: the formula as it is used when b² - 4ac is a perfect square.
Crux: 4a(ax² + bx + c) = (2ax + b)² - d², a difference of squares. Disposition: proved, by that identity,
a product being zero, and solving each linear factor. -/
theorem quad_formula (a b c d x : Rat) (ha : a ≠ 0) (hd : d ^ 2 = b ^ 2 - 4 * a * c) :
    a * x ^ 2 + b * x + c = 0 ↔ x = (-b + d) / (2 * a) ∨ x = (-b - d) / (2 * a) := by
  have key : 4 * a * (a * x ^ 2 + b * x + c) = (2 * a * x + b - d) * (2 * a * x + b + d) := by
    grind                                 -- completing the square, then a difference of squares
  constructor
  · intro h
    have zero : (2 * a * x + b - d) * (2 * a * x + b + d) = 0 := by rw [← key, h]; grind
    rcases Rat.mul_eq_zero.mp zero with h1 | h2   -- a product is zero only when a factor is
    · left; grind                         -- 2ax + b - d = 0, so x = (-b + d)/2a
    · right; grind                        -- 2ax + b + d = 0, so x = (-b - d)/2a
  · intro h
    have : (2 * a * x + b - d) * (2 * a * x + b + d) = 0 := by
      rcases h with h | h <;> subst h <;> grind   -- each value makes one factor zero
    have h4 : 4 * a * (a * x ^ 2 + b * x + c) = 0 := by rw [key]; exact this
    rcases Rat.mul_eq_zero.mp h4 with h5 | h5
    · grind                               -- 4a is not zero
    · exact h5

-- the tutorial's example: 6x² - x - 2 = 0, with b² - 4ac = 49 = 7²
example (x : Rat) : 6 * x ^ 2 - x - 2 = 0 ↔ x = 2 / 3 ∨ x = -1 / 2 := by
  have h := quad_formula 6 (-1) (-2) 7 x (by decide) (by grind)   -- a = 6, b = -1, c = -2, d = 7
  have e1 : (-(-1 : Rat) + 7) / (2 * 6) = 2 / 3 := by grind        -- (1 + 7)/12
  have e2 : (-(-1 : Rat) - 7) / (2 * 6) = -1 / 2 := by grind       -- (1 - 7)/12
  have e3 : (6 : Rat) * x ^ 2 + -1 * x + -2 = 6 * x ^ 2 - x - 2 := by grind
  rw [e1, e2, e3] at h
  exact h

/-! ## discriminant: a negative b² - 4ac means no real solution -/

/-- A square is never negative: the fact behind "no real solutions". -/
theorem sq_nonneg' (y : Rat) : 0 ≤ y * y := by
  rcases @Rat.le_total 0 y with h | h
  · exact Rat.mul_nonneg h h              -- both factors non-negative
  · have hn : 0 ≤ -y := by grind          -- y ≤ 0, so -y ≥ 0
    have := Rat.mul_nonneg hn hn          -- (-y)(-y) ≥ 0
    grind                                 -- and (-y)(-y) is y·y

/-- If b² - 4ac < 0 then ax² + bx + c is never 0.
Crux: (2ax + b)² = b² - 4ac + 4a(ax² + bx + c), so a zero would make a square negative. Disposition:
proved, by that identity and `sq_nonneg'`. -/
theorem no_real_root (a b c x : Rat) (hD : b ^ 2 - 4 * a * c < 0) : a * x ^ 2 + b * x + c ≠ 0 := by
  intro h
  have key : (2 * a * x + b) * (2 * a * x + b) = b ^ 2 - 4 * a * c + 4 * a * (a * x ^ 2 + b * x + c) := by
    grind                                 -- the same completing-the-square identity
  have := sq_nonneg' (2 * a * x + b)
  rw [key, h] at this
  grind                                   -- b² - 4ac ≥ 0 contradicts b² - 4ac < 0

example (x : Rat) : x ^ 2 + 2 * x + 5 ≠ 0 := by   -- the tutorial's example: b² - 4ac = 4 - 20 = -16
  have := no_real_root 1 2 5 x (by grind)
  grind

/-! ## exp-rules: counting copies of x -/

/-- Multiplying adds exponents: xᵐ · xⁿ = xᵐ⁺ⁿ.
Crux: none beyond counting the copies of x. Disposition: proved, by the core library's `Int.pow_add`. -/
theorem pow_mul_pow (x : Int) (m n : Nat) : x ^ m * x ^ n = x ^ (m + n) := by
  rw [Int.pow_add]                        -- m + n copies is m copies times n copies

/-- A power of a power multiplies exponents: (xᵐ)ⁿ = xᵐⁿ.
Crux: n groups of m copies. Disposition: proved, by the core library's `Int.pow_mul`. -/
theorem pow_pow (x : Int) (m n : Nat) : (x ^ m) ^ n = x ^ (m * n) := by
  rw [Int.pow_mul]                        -- mn copies is n groups of m

-- the tutorial's example: x⁵ · x³ ÷ x² = x⁶, stated without division as x⁵ · x³ = x⁶ · x²
example (x : Int) : x ^ 5 * x ^ 3 = x ^ 6 * x ^ 2 := by
  rw [pow_mul_pow, pow_mul_pow]           -- both sides are x⁸

/-! ## rational-expr: cancelling a common factor -/

/-- (x + p)(x + q) ÷ (x + p) = x + q, when x + p ≠ 0.
Crux: the excluded value: cancelling divides by x + p, which must not be zero. Disposition: proved, using
the hypothesis that x + p ≠ 0. -/
theorem cancel_factor (x p q : Rat) (h : x + p ≠ 0) : (x + p) * (x + q) / (x + p) = x + q := by
  grind                                   -- divide by the non-zero factor

example (x : Rat) (h : x + 3 ≠ 0) : (x ^ 2 - 9) / (x + 3) = x - 3 := by grind   -- the tutorial's example

/-! ## abs-value: |y| = c means y = c or y = -c -/

/-- |y| = n exactly when y = n or y = -n.
Crux: the distance from zero has two sides. Disposition: proved, by the core library's
`Int.natAbs_eq_iff`; Lean writes |y| for integers as `y.natAbs`. -/
theorem abs_eq_two_cases (y : Int) (n : Nat) : y.natAbs = n ↔ y = n ∨ y = -n := Int.natAbs_eq_iff

example (x : Int) : (x - 3).natAbs = 5 ↔ x = 8 ∨ x = -2 := by omega   -- the tutorial's example

end Teaching.Foundations
