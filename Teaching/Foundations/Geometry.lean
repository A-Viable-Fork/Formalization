/-
Teaching library, foundations rung 4: geometry and trigonometry. As in the other files: each theorem is
the fact a Tutor practice topic rests on (Tutor courses/math-foundations/tutorials.json, by topic id),
proved step by step where the steps teach, with each step commented. Core Lean only.

Core Lean has no Euclidean plane and no sine function, so this file proves the algebra each topic rests
on, not the geometry itself: the theorem that a right triangle's sides satisfy a² + b² = c², or that
sin 30° = 1/2, is recorded in a crux as assumed, awaiting Mathlib's Euclidean geometry and real analysis.
What is proved is what the problems compute with: Pythagorean triples, scaling, the identities.

Crux record (CONTRACT.md), one per theorem below.
-/
import Teaching.Foundations.Algebra

namespace Teaching.Foundations

/-! ## pythagoras: the triples a² + b² = c² -/

/-- Euclid's formula: (m² - n²)² + (2mn)² = (m² + n²)², so every m, n give a Pythagorean triple.
Crux: the geometric theorem (in a right triangle, a² + b² = c²) needs a Euclidean plane, which core Lean
lacks. Disposition: assumed for the geometry, awaiting Mathlib; proved for the triples the problems use,
by expanding both sides (the cross terms ±2m²n² cancel on the left). -/
theorem euclid_triple (m n : Int) : (m ^ 2 - n ^ 2) ^ 2 + (2 * m * n) ^ 2 = (m ^ 2 + n ^ 2) ^ 2 := by
  grind                                   -- m⁴ - 2m²n² + n⁴ + 4m²n² = m⁴ + 2m²n² + n⁴

example : (6 : Int) ^ 2 + 8 ^ 2 = 10 ^ 2 := by decide   -- the tutorial's example: legs 6 and 8, hypotenuse 10

/-! ## similar: one scale factor for every side -/

/-- Scaling both sides of a ratio by k ≠ 0 leaves it unchanged: (ka)/(kb) = a/b.
Crux: why one factor serves every side: ratios of sides survive scaling. Disposition: proved. -/
theorem scale_ratio (k a b : Rat) (hk : k ≠ 0) (hb : b ≠ 0) : (k * a) / (k * b) = a / b := by
  grind                                   -- cancel k, which is not zero

example : (6 : Rat) * (10 / 4) = 15 := by grind   -- the tutorial's example: EF = BC × DE/AB

/-! ## angles: the angle sums -/

/-- If the interior angles of an n-gon total (n - 2)·180°, the exterior angles total 360°: each interior
and exterior pair makes a straight line, 180°.
Crux: the triangle sum 180° is Euclid's parallel postulate at work, not in core Lean. Disposition: assumed
for the geometry; proved for the arithmetic that follows from it. -/
theorem exterior_sum (n : Int) : 180 * n - (n - 2) * 180 = 360 := by
  grind                                   -- 180n - 180n + 360

example : ((6 : Rat) - 2) * 180 / 6 = 120 := by grind   -- the tutorial's example: a regular hexagon

/-! ## area: lengths times k, area times k² -/

/-- Scaling both sides of a rectangle by k scales its area by k².
Crux: area is a product of two lengths, so the factor enters twice. Disposition: proved. -/
theorem area_scales (k w l : Rat) : (k * w) * (k * l) = k ^ 2 * (w * l) := by
  grind                                   -- k·w·k·l, with the two k's together

example : (4 * 9 * 3 ^ 2 : Nat) = 324 := by decide   -- the tutorial's example

/-! ## distance-midpoint: the midpoint is as far from each end -/

/-- The midpoint of two points is the same distance (squared) from each.
Crux: (a + b)/2 - a and (a + b)/2 - b are opposites, so their squares agree. Disposition: proved. -/
theorem midpoint_equidistant (x₁ y₁ x₂ y₂ : Rat) :
    ((x₁ + x₂) / 2 - x₁) ^ 2 + ((y₁ + y₂) / 2 - y₁) ^ 2 = ((x₁ + x₂) / 2 - x₂) ^ 2 + ((y₁ + y₂) / 2 - y₂) ^ 2 := by
  grind                                   -- each difference is ±(x₂ - x₁)/2

example : (4 - 1 : Int) ^ 2 + (6 - 2) ^ 2 = 5 ^ 2 := by decide   -- the tutorial's example: (1, 2) to (4, 6)

/-! ## trig-ratios: the ratios of a right triangle -/

/-- If a² + b² = c² and c ≠ 0 then (a/c)² + (b/c)² = 1: the sine and cosine of an angle in a right triangle
square to 1 together.
Crux: dividing a² + b² = c² through by c². Disposition: proved. -/
theorem ratios_on_circle (a b c : Rat) (hc : c ≠ 0) (h : a ^ 2 + b ^ 2 = c ^ 2) : (a / c) ^ 2 + (b / c) ^ 2 = 1 := by
  grind                                   -- (a² + b²)/c² = c²/c² = 1

example : (3 / 5 : Rat) ^ 2 + (4 / 5) ^ 2 = 1 := by grind   -- the tutorial's example: cos θ = 4/5 with sin θ = 3/5

/-! ## unit-circle: points on the circle of radius 1 -/

/-- Every rational t gives a rational point on the unit circle: ((1 - t²)/(1 + t²), 2t/(1 + t²)).
Crux: 1 + t² is never zero, by `sq_nonneg'`. Sine and cosine themselves are not in core Lean, so the
special values (sin 30° = 1/2) are assumed, awaiting Mathlib; this is the circle they lie on. Disposition:
proved for the points. -/
theorem rational_circle_point (t : Rat) : ((1 - t ^ 2) / (1 + t ^ 2)) ^ 2 + (2 * t / (1 + t ^ 2)) ^ 2 = 1 := by
  have := sq_nonneg' t                    -- t² ≥ 0
  have hne : 1 + t ^ 2 ≠ 0 := by grind    -- so 1 + t² ≥ 1
  grind                                   -- (1 - t²)² + 4t² = (1 + t²)²

-- the tutorial's example: at 150° the point has y = 1/2, so its x satisfies x² = 3/4 (x = -√3/2)
example (x : Rat) (h : x ^ 2 + (1 / 2 : Rat) ^ 2 = 1) : x ^ 2 = 3 / 4 := by grind

/-! ## radians: 180° is π -/

/-- Degrees to radians and back is lossless: (θ·180/p)·(p/180) = θ, for p (standing for π) not zero.
Crux: none; the conversion is one multiplication and its inverse. Disposition: proved. -/
theorem deg_rad_inverse (θ p : Rat) (hp : p ≠ 0) : (θ * 180 / p) * (p / 180) = θ := by
  grind                                   -- p and 180 cancel

example : (120 : Rat) / 180 = 2 / 3 := by grind   -- the tutorial's example: 120° = 2π/3

/-! ## identities: sin² + cos² = 1 and what follows -/

/-- From s² + c² = 1 and c ≠ 0: tan² + 1 = 1/cos², with tan = s/c.
Crux: dividing the identity by c². Disposition: proved. -/
theorem tan_sq_add_one (s c : Rat) (hc : c ≠ 0) (h : s ^ 2 + c ^ 2 = 1) : (s / c) ^ 2 + 1 = 1 / c ^ 2 := by
  grind                                   -- (s² + c²)/c² = 1/c²

example : (3 / 5 : Rat) ^ 2 + (-4 / 5) ^ 2 = 1 := by grind   -- the tutorial's example: sin θ = 3/5, cos θ = -4/5

/-! ## vectors: steps in the plane -/

/-- |u + v|² = |u|² + 2 u·v + |v|².
Crux: the cross term is twice the dot product. Disposition: proved, by expanding. -/
theorem norm_add_sq (ux uy vx vy : Rat) :
    (ux + vx) ^ 2 + (uy + vy) ^ 2 = (ux ^ 2 + uy ^ 2) + 2 * (ux * vx + uy * vy) + (vx ^ 2 + vy ^ 2) := by
  grind

/-- Pythagoras for vectors: if u · v = 0 then |u + v|² = |u|² + |v|².
Crux: a zero dot product removes the cross term; this is the right angle, in algebra. Disposition: proved
from `norm_add_sq`. -/
theorem perp_pythagoras (ux uy vx vy : Rat) (h : ux * vx + uy * vy = 0) :
    (ux + vx) ^ 2 + (uy + vy) ^ 2 = (ux ^ 2 + uy ^ 2) + (vx ^ 2 + vy ^ 2) := by
  rw [norm_add_sq, h]                     -- the cross term is 2 · 0
  grind

example : (2 : Int) * 3 + (-1) * 4 = 2 := by decide   -- the tutorial's example: u · v for u = (2, -1), v = (3, 4)

end Teaching.Foundations
