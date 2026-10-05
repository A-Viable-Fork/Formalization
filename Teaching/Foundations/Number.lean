/-
Teaching library, foundations rung 1: number. Each theorem is the fact a Tutor practice topic rests
on (A-Viable-Fork/Tutor, courses/math-foundations/tutorials.json, by topic id), proved twice: first
step by step, each step a named lemma of core Lean with a comment saying what it does, so the proof
reads as the method; then by one automatic tactic, to show what the automation hides. Core Lean only
(no Mathlib): Int, Nat and Rat as the toolchain ships them.

Crux record (CONTRACT.md), one per theorem below. The facts are elementary; the hard step named is
the one a learner meets, and its disposition is how the step-by-step proof handles it.
-/
namespace Teaching.Foundations

/-! ## int-add: subtracting is adding the opposite -/

/-- `a - b = a + (-b)`, and so subtracting a negative adds: `a - (-b) = a + b`.
Crux: the double sign. Disposition: proved, by `Int.neg_neg` (the opposite of the opposite). -/
theorem sub_neg_eq_add (a b : Int) : a - (-b) = a + b := by
  rw [Int.sub_eq_add_neg]   -- subtracting -b is adding the opposite of -b: a + -(-b)
  rw [Int.neg_neg]          -- the opposite of the opposite of b is b: a + b

/-- The tutorial's example: -7 - (-3) = -4. -/
example : (-7 : Int) - (-3) = -4 := by
  rw [sub_neg_eq_add]       -- -7 + 3
  rfl                       -- Lean computes the sum

/-- The same fact by one tactic: `omega` decides linear integer arithmetic outright. -/
example (a b : Int) : a - (-b) = a + b := by omega

/-! ## int-mul: the signs of a product -/

/-- Two negatives multiply to a positive.
Crux: why the second minus cancels the first. Disposition: proved, by moving each minus out of
the product in turn (`Int.neg_mul`, `Int.mul_neg`) and cancelling the two (`Int.neg_neg`). -/
theorem neg_mul_neg' (a b : Int) : (-a) * (-b) = a * b := by
  rw [Int.neg_mul]          -- (-a) * (-b) = -(a * (-b)): a minus in front comes out
  rw [Int.mul_neg]          -- a * (-b) = -(a * b): so does a minus behind
  rw [Int.neg_neg]          -- -(-(a * b)) = a * b: two minuses cancel

/-- One negative makes the product negative. -/
theorem neg_mul' (a b : Int) : (-a) * b = -(a * b) := Int.neg_mul a b

example : (-6 : Int) * (-4) = 24 := by rw [neg_mul_neg']; rfl   -- the tutorial's example   -- the tutorial's example

/-! ## order-ops: the order in which an expression is read -/

-- Lean reads expressions with the same precedence as the tutorial: powers, then products,
-- then sums. These are checked by computation (`decide`).
example : (2 : Int) + 3 * 4 = 14 := by decide       -- the product first
example : ((2 : Int) + 3) * 4 = 20 := by decide     -- brackets change it
example : -(3 : Int) ^ 2 = -9 := by decide          -- the power binds before the minus
example : (-3 : Int) ^ 2 = 9 := by decide           -- unless the minus is inside brackets
example : (5 : Int) - 2 * 3 ^ 2 = -13 := by decide  -- the tutorial's example

/-! ## frac-add: adding fractions over a common denominator -/

/-- `a/b + c/d = (a*d + c*b)/(b*d)` when neither denominator is zero.
Crux: rewriting each fraction over the common denominator. Disposition: proved, step by step,
each step justified by `grind`, which knows field arithmetic in core Lean's `Rat`. -/
theorem div_add_div' (a b c d : Rat) (hb : b ≠ 0) (hd : d ≠ 0) :
    a / b + c / d = (a * d + c * b) / (b * d) := by
  calc a / b + c / d
      = (a * d) / (b * d) + c / d := by grind              -- top and bottom of a/b times d
    _ = (a * d) / (b * d) + (c * b) / (b * d) := by grind  -- top and bottom of c/d times b
    _ = (a * d + c * b) / (b * d) := by grind              -- same denominator: add the tops

example : (2 : Rat) / 3 - 1 / 4 = 5 / 12 := by grind      -- the tutorial's example

/-! ## frac-mul: multiplying and dividing fractions -/

/-- Dividing by a fraction is multiplying by its reciprocal.
Crux: why the flip. Disposition: proved; `Rat.div_def` says dividing is multiplying by the inverse,
and the inverse of c/d is d/c. -/
theorem div_div_eq_mul_flip (a b c d : Rat) (hc : c ≠ 0) (hd : d ≠ 0) :
    (a / b) / (c / d) = (a / b) * (d / c) := by
  rw [Rat.div_def (a / b)]  -- (a/b) / (c/d) = (a/b) * (c/d)⁻¹
  congr 1                   -- leave a/b alone; show (c/d)⁻¹ = d/c
  grind                     -- the inverse of c/d is d/c

/-- Tops multiply, bottoms multiply. -/
theorem div_mul_div' (a b c d : Rat) : (a / b) * (c / d) = (a * c) / (b * d) := by grind

example : ((3 : Rat) / 4) / (9 / 8) = 2 / 3 := by grind  -- the tutorial's example

/-! ## powers: the laws of exponents count factors -/

/-- `a^(m+n) = a^m * a^n`: m factors and n more are m+n factors.
Crux: why exponents add. Disposition: proved, by induction on n, one factor at a time. -/
theorem pow_add' (a m n : Nat) : a ^ (m + n) = a ^ m * a ^ n := by
  induction n with
  | zero => simp                       -- a^(m+0) = a^m = a^m * 1
  | succ k ih =>
    rw [← Nat.add_assoc]               -- a^(m + k + 1)
    rw [Nat.pow_succ, Nat.pow_succ]    -- one more factor on each side
    rw [ih]                            -- the induction hypothesis for k
    rw [Nat.mul_assoc]                 -- regroup the product

/-- The core library's own name for the same law, for comparison. -/
example (a m n : Nat) : a ^ (m + n) = a ^ m * a ^ n := Nat.pow_add a m n

example : (3 : Nat) ^ 6 / 3 ^ 4 = 9 := by decide   -- the tutorial's example: 3^(6-4)

/-! ## roots: a root undoes a power -/

/-- A natural number has at most one square root: if k*k = n and j*j = n then k = j.
Crux: uniqueness, which is what lets us say "the" square root. Disposition: proved, because squaring
is strictly increasing on the natural numbers (`Nat.mul_self_inj`). -/
theorem sqrt_unique (k j n : Nat) (hk : k * k = n) (hj : j * j = n) : k = j := by
  have h : k * k = j * j := by rw [hk, hj]   -- both squares are n
  exact Nat.mul_self_inj.mp h                -- equal squares, equal numbers

example : 4 * 4 * 4 = (64 : Nat) := by decide   -- the tutorial's example: the cube root of 64 is 4

/-! ## percent: per cent means per hundred -/

/-- p% of n is p/100 of n, and percentages add: (a + b)% of n = a% of n + b% of n.
Crux: the shortcut of building 15% from 10% and 5%. Disposition: proved, it is distributivity. -/
theorem percent_add (a b n : Rat) : (a + b) / 100 * n = a / 100 * n + b / 100 * n := by grind

example : (15 : Rat) / 100 * 60 = 9 := by grind   -- the tutorial's example

end Teaching.Foundations
