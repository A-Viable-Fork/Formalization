/-
Challenge for Bridges/Bridges/Laplace.lean: the definitions in full and the claims with `sorry`
proofs. Names, namespaces and universe parameters are the solution's, because comparator matches by
full name; no definition is a hole, so comparator compares each one and its whole closure, Mathlib's
included, against the solution's. A change here is a change to what the repository claims.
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

theorem laplaceConvergent_of_le_exp {f : ℝ → E} {C a : ℝ} {s : ℂ}
    (hm : AEStronglyMeasurable f (volume.restrict (Ioi 0)))
    (hb : ∀ t ∈ Ioi (0 : ℝ), ‖f t‖ ≤ C * rexp (a * t)) (hs : a < s.re) :
    LaplaceConvergent f s := by
  sorry

theorem LaplaceConvergent.mono_re {f : ℝ → E} {s s' : ℂ} (hf : LaplaceConvergent f s)
    (hss' : s.re ≤ s'.re) : LaplaceConvergent f s' := by
  sorry

theorem laplace_add {f g : ℝ → E} {s : ℂ} (hf : LaplaceConvergent f s)
    (hg : LaplaceConvergent g s) : laplace (f + g) s = laplace f s + laplace g s := by
  sorry

theorem laplace_sub {f g : ℝ → E} {s : ℂ} (hf : LaplaceConvergent f s)
    (hg : LaplaceConvergent g s) : laplace (f - g) s = laplace f s - laplace g s := by
  sorry

theorem laplace_const_smul (c : ℂ) (f : ℝ → E) (s : ℂ) :
    laplace (c • f) s = c • laplace f s := by
  sorry

theorem bilaplace_eq_mellin (f : ℝ → E) (s : ℂ) :
    bilaplace f s = mellin (fun x => f (-Real.log x)) s := by
  sorry

theorem bilaplaceConvergent_iff_mellinConvergent (f : ℝ → E) (s : ℂ) :
    BilaplaceConvergent f s ↔ MellinConvergent (fun x => f (-Real.log x)) s := by
  sorry

theorem bromwich_eq_mellinInv (σ : ℝ) (F : ℂ → E) (t : ℝ) :
    bromwich σ F t = mellinInv σ F (rexp (-t)) := by
  sorry

theorem bromwich_bilaplace [CompleteSpace E] {σ : ℝ} {f : ℝ → E} {t : ℝ}
    (hf : BilaplaceConvergent f σ) (hF : VerticalIntegrable (bilaplace f) σ)
    (ht : ContinuousAt f t) : bromwich σ (bilaplace f) t = f t := by
  sorry

theorem laplace_eq_bilaplace_indicator (f : ℝ → E) (s : ℂ) :
    laplace f s = bilaplace ((Ioi (0 : ℝ)).indicator f) s := by
  sorry

theorem bromwich_laplace_of_pos [CompleteSpace E] {σ : ℝ} {f : ℝ → E} {t : ℝ}
    (hf : LaplaceConvergent f σ) (hF : VerticalIntegrable (laplace f) σ)
    (ht : ContinuousAt f t) (htpos : 0 < t) : bromwich σ (laplace f) t = f t := by
  sorry

theorem bromwich_laplace_of_neg [CompleteSpace E] {σ : ℝ} {f : ℝ → E} {t : ℝ}
    (hf : LaplaceConvergent f σ) (hF : VerticalIntegrable (laplace f) σ) (htneg : t < 0) :
    bromwich σ (laplace f) t = 0 := by
  sorry

theorem bilaplace_conv {f g : ℝ → ℂ} {s : ℂ} (hf : BilaplaceConvergent f s)
    (hg : BilaplaceConvergent g s) : bilaplace (conv f g) s = bilaplace f s * bilaplace g s := by
  sorry

theorem conv_eq_integral_Ioo {f g : ℝ → ℂ} (hf : ∀ t ≤ 0, f t = 0) (hg : ∀ t ≤ 0, g t = 0)
    (t : ℝ) : conv f g t = ∫ τ in Ioo 0 t, f τ * g (t - τ) := by
  sorry

theorem laplace_conv {f g : ℝ → ℂ} {s : ℂ} (hf0 : ∀ t ≤ 0, f t = 0) (hg0 : ∀ t ≤ 0, g t = 0)
    (hf : LaplaceConvergent f s) (hg : LaplaceConvergent g s) :
    laplace (conv f g) s = laplace f s * laplace g s := by
  sorry

theorem laplace_deriv {f f' : ℝ → ℂ} {s : ℂ}
    (hd : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt f (f' t) t) (h0 : ContinuousWithinAt f (Ioi 0) 0)
    (hf : LaplaceConvergent f s) (hf' : LaplaceConvergent f' s)
    (hlim : Tendsto (fun t : ℝ => cexp (-s * t) * f t) atTop (𝓝 0)) :
    laplace f' s = s * laplace f s - f 0 := by
  sorry

theorem tendsto_mul_laplace_nhdsGT_zero {f : ℝ → ℂ} {L : ℂ} {C : ℝ} (hm : Measurable f)
    (hb : ∀ t, ‖f t‖ ≤ C) (hlim : Tendsto f atTop (𝓝 L)) :
    Tendsto (fun s : ℝ => (s : ℂ) * laplace f s) (𝓝[>] 0) (𝓝 L) := by
  sorry

theorem tendsto_mul_laplace_atTop {f : ℝ → ℂ} {L : ℂ} {C : ℝ} (hm : Measurable f)
    (hb : ∀ t, ‖f t‖ ≤ C) (hlim : Tendsto f (𝓝[>] 0) (𝓝 L)) :
    Tendsto (fun s : ℝ => (s : ℂ) * laplace f s) atTop (𝓝 L) := by
  sorry

theorem laplace_cexp_neg_mul (a s : ℂ) (h : -a.re < s.re) :
    laplace (fun t : ℝ => cexp (-a * t)) s = 1 / (s + a) := by
  sorry

theorem laplace_cexp_mul_I {s : ℂ} (hs : 0 < s.re) :
    laplace (fun t : ℝ => cexp (I * t)) s = 1 / (s - I) := by
  sorry

theorem not_tendsto_cexp_mul_I (L : ℂ) : ¬ Tendsto (fun t : ℝ => cexp (I * t)) atTop (𝓝 L) := by
  sorry

theorem tendsto_mul_laplace_cexp_mul_I :
    Tendsto (fun s : ℝ => (s : ℂ) * laplace (fun t : ℝ => cexp (I * t)) s) (𝓝[>] 0) (𝓝 0) := by
  sorry

theorem laplace_example_inv :
    let f : ℝ → ℂ := fun t => cexp (-1 * t) - cexp (-2 * t)
    (∀ t : ℝ, 0 < t → bromwich 0 (laplace f) t = f t) ∧
    (∀ t : ℝ, t < 0 → bromwich 0 (laplace f) t = 0) := by
  sorry

end Bridges.Laplace
