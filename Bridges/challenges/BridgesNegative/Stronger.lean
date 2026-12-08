/-
Negative control: `laplace_cexp_neg_mul` without its region hypothesis, a statement stronger than
the one proved (and false where the integral diverges). Comparator must reject it.
-/
import Mathlib.Analysis.MellinInversion
import Mathlib.Analysis.Convolution

open Real Complex Set MeasureTheory Filter Topology

noncomputable section

namespace Bridges.Laplace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The two-sided Laplace transform, `∫ e^{-st} f(t) dt` over the whole line (Math_Map D2-028). -/
def bilaplace (f : ℝ → E) (s : ℂ) : E := ∫ t : ℝ, cexp (-s * t) • f t

/-- The one-sided Laplace transform, `∫_0^∞ e^{-st} f(t) dt` (Math_Map D6-086). -/
def laplace (f : ℝ → E) (s : ℂ) : E := ∫ t in Ioi (0 : ℝ), cexp (-s * t) • f t

/-- The two-sided integral converges absolutely at `s`. -/
def BilaplaceConvergent (f : ℝ → E) (s : ℂ) : Prop :=
  Integrable (fun t : ℝ => cexp (-s * t) • f t)

/-- The one-sided integral converges absolutely at `s`. -/
def LaplaceConvergent (f : ℝ → E) (s : ℂ) : Prop :=
  IntegrableOn (fun t : ℝ => cexp (-s * t) • f t) (Ioi 0)

/-- The Bromwich integral along the line `re s = σ` (Math_Map D6-073). -/
def bromwich (σ : ℝ) (F : ℂ → E) (t : ℝ) : E :=
  (1 / (2 * π)) • ∫ y : ℝ, cexp ((σ + y * I) * t) • F (σ + y * I)

/-- Convolution of complex functions on the line, `(f ⋆ g)(t) = ∫ f(τ) g(t - τ) dτ`. -/
abbrev conv (f g : ℝ → ℂ) : ℝ → ℂ := convolution f g (ContinuousLinearMap.mul ℂ ℂ) volume

theorem laplace_cexp_neg_mul (a s : ℂ) :
    laplace (fun t : ℝ => cexp (-a * t)) s = 1 / (s + a) := by
  sorry

end Bridges.Laplace
