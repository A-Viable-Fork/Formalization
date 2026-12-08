/-
The Laplace transform (Math_Map D6-086, its inverse D6-073, and the two-sided form D2-028), built on
Mathlib's Mellin transform at 380f2aa. Mathlib has no Laplace transform at this pin; the two-sided
transform is the Mellin transform after the substitution x = e^{-t}, so Bromwich inversion follows from
`mellinInv_mellin_eq`.
-/
import Mathlib.Analysis.MellinInversion
import Mathlib.Analysis.Convolution

open Real Complex Set MeasureTheory Filter Topology

noncomputable section

namespace Bridges.Laplace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-! ## Definitions -/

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

/-- The Bromwich integral along the line `re s = σ` (Math_Map D6-073):
`(1/2π) ∫ e^{(σ+iy)t} F(σ+iy) dy`, which is `(1/2πi) ∫_{σ-i∞}^{σ+i∞} F(s) e^{st} ds`. -/
def bromwich (σ : ℝ) (F : ℂ → E) (t : ℝ) : E :=
  (1 / (2 * π)) • ∫ y : ℝ, cexp ((σ + y * I) * t) • F (σ + y * I)

theorem norm_cexp_neg_mul (s : ℂ) (t : ℝ) : ‖cexp (-s * t)‖ = rexp (-s.re * t) := by
  rw [Complex.norm_exp]; simp

/-! ## The region of convergence (D6-086, input and output)

The entry's input is "a function on [0, ∞) with exponential growth bound" and its output "F(s) in the
region of convergence". Stated: a measurable function bounded by `C e^{at}` has an absolutely
convergent transform on the half-plane `re s > a`, and absolute convergence at `s` gives it on the whole
half-plane to the right of `s`. The region depends on the input: the output's type is dependent. -/

theorem laplaceConvergent_of_le_exp {f : ℝ → E} {C a : ℝ} {s : ℂ}
    (hm : AEStronglyMeasurable f (volume.restrict (Ioi 0)))
    (hb : ∀ t ∈ Ioi (0 : ℝ), ‖f t‖ ≤ C * rexp (a * t)) (hs : a < s.re) :
    LaplaceConvergent f s := by
  have hint : IntegrableOn (fun t : ℝ => C * rexp (-(s.re - a) * t)) (Ioi 0) :=
    (exp_neg_integrableOn_Ioi 0 (sub_pos.2 hs)).const_mul C
  refine Integrable.mono' hint ?_ ?_
  · exact (Continuous.aestronglyMeasurable (by fun_prop)).smul hm
  · rw [ae_restrict_iff' measurableSet_Ioi]
    refine Eventually.of_forall fun t ht => ?_
    rw [norm_smul, norm_cexp_neg_mul]
    calc rexp (-s.re * t) * ‖f t‖ ≤ rexp (-s.re * t) * (C * rexp (a * t)) :=
          mul_le_mul_of_nonneg_left (hb t ht) (exp_pos _).le
      _ = C * rexp (-(s.re - a) * t) := by
          rw [mul_left_comm, ← Real.exp_add]; ring_nf

theorem LaplaceConvergent.mono_re {f : ℝ → E} {s s' : ℂ} (hf : LaplaceConvergent f s)
    (hss' : s.re ≤ s'.re) : LaplaceConvergent f s' := by
  have hm : AEStronglyMeasurable (fun t : ℝ => cexp (-s' * t) • f t) (volume.restrict (Ioi 0)) := by
    have : (fun t : ℝ => cexp (-s' * t) • f t) =
        fun t : ℝ => cexp (-(s' - s) * t) • (cexp (-s * t) • f t) := by
      funext t; rw [smul_smul, ← Complex.exp_add]; ring_nf
    rw [this]
    exact (Continuous.aestronglyMeasurable (by fun_prop)).smul hf.aestronglyMeasurable
  refine Integrable.mono hf hm ?_
  rw [ae_restrict_iff' measurableSet_Ioi]
  refine Eventually.of_forall fun t (ht : 0 < t) => ?_
  rw [norm_smul, norm_smul, norm_cexp_neg_mul, norm_cexp_neg_mul]
  gcongr

/-! ## Linearity (D6-086, preserved) -/

theorem laplace_add {f g : ℝ → E} {s : ℂ} (hf : LaplaceConvergent f s)
    (hg : LaplaceConvergent g s) : laplace (f + g) s = laplace f s + laplace g s := by
  simp only [laplace, Pi.add_apply, smul_add]
  exact integral_add hf hg

theorem laplace_const_smul (c : ℂ) (f : ℝ → E) (s : ℂ) :
    laplace (c • f) s = c • laplace f s := by
  simp only [laplace, Pi.smul_apply]
  rw [← integral_smul]
  congr 1; funext t; rw [smul_comm]

theorem laplace_sub {f g : ℝ → E} {s : ℂ} (hf : LaplaceConvergent f s)
    (hg : LaplaceConvergent g s) : laplace (f - g) s = laplace f s - laplace g s := by
  simp only [laplace, Pi.sub_apply, smul_sub]
  exact integral_sub hf hg

theorem LaplaceConvergent.sub {f g : ℝ → E} {s : ℂ} (hf : LaplaceConvergent f s)
    (hg : LaplaceConvergent g s) : LaplaceConvergent (f - g) s :=
  (Integrable.sub hf hg).congr (Eventually.of_forall fun t => by simp [smul_sub])

/-! ## The two-sided transform is a Mellin transform -/

private theorem rexp_neg_deriv_aux :
    ∀ x ∈ univ, HasDerivWithinAt (rexp ∘ Neg.neg) (-rexp (-x)) univ x :=
  fun x _ ↦ mul_neg_one (rexp (-x)) ▸
    ((Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x)).hasDerivWithinAt

private theorem rexp_neg_image_aux : rexp ∘ Neg.neg '' univ = Ioi 0 := by
  rw [Set.image_comp, Set.image_univ_of_surjective neg_surjective, Set.image_univ, Real.range_exp]

private theorem rexp_neg_injOn_aux : univ.InjOn (rexp ∘ Neg.neg) :=
  Real.exp_injective.injOn.comp neg_injective.injOn (univ.mapsTo_univ _)

private theorem rexp_cexp_aux (x : ℝ) (s : ℂ) (f : E) :
    rexp (-x) • cexp (-↑x) ^ (s - 1) • f = cexp (-s * ↑x) • f := by
  change (rexp (-x) : ℂ) • _ = _ • f
  rw [← smul_assoc, smul_eq_mul]
  push_cast
  conv in cexp _ * _ => lhs; rw [← cpow_one (cexp _)]
  rw [← cpow_add _ _ (Complex.exp_ne_zero _), cpow_def_of_ne_zero (Complex.exp_ne_zero _),
    Complex.log_exp (by simp [pi_pos]) (by simpa using pi_nonneg)]
  ring_nf

/-- Mellin's integral over `(0, ∞)` after `x = e^{-u}`. -/
theorem mellin_eq_integral_exp (g : ℝ → E) (s : ℂ) :
    mellin g s = ∫ u : ℝ, cexp (-s * u) • g (rexp (-u)) := by
  rw [mellin, ← rexp_neg_image_aux, integral_image_eq_integral_abs_deriv_smul
    MeasurableSet.univ rexp_neg_deriv_aux rexp_neg_injOn_aux]
  simp [rexp_cexp_aux]

theorem mellinConvergent_iff_integrable_exp (g : ℝ → E) (s : ℂ) :
    MellinConvergent g s ↔ Integrable (fun u : ℝ => cexp (-s * u) • g (rexp (-u))) := by
  rw [MellinConvergent, ← rexp_neg_image_aux, integrableOn_image_iff_integrableOn_abs_deriv_smul
    MeasurableSet.univ rexp_neg_deriv_aux rexp_neg_injOn_aux, integrableOn_univ]
  simp [rexp_cexp_aux]

theorem bilaplace_eq_mellin (f : ℝ → E) (s : ℂ) :
    bilaplace f s = mellin (fun x => f (-Real.log x)) s := by
  rw [mellin_eq_integral_exp, bilaplace]
  simp [Real.log_exp]

theorem bilaplaceConvergent_iff_mellinConvergent (f : ℝ → E) (s : ℂ) :
    BilaplaceConvergent f s ↔ MellinConvergent (fun x => f (-Real.log x)) s := by
  rw [mellinConvergent_iff_integrable_exp, BilaplaceConvergent]
  simp [Real.log_exp]

theorem bromwich_eq_mellinInv (σ : ℝ) (F : ℂ → E) (t : ℝ) :
    bromwich σ F t = mellinInv σ F (rexp (-t)) := by
  rw [bromwich, mellinInv]
  congr 2; funext y; congr 1
  rw [Complex.ofReal_exp, cpow_def_of_ne_zero (Complex.exp_ne_zero _),
    Complex.log_exp (by simp [pi_pos]) (by simpa using pi_nonneg)]
  congr 1; push_cast; ring

/-! ## Inversion (D6-073, preserved: "exact inversion")

The entry says the Bromwich integral recovers the function. Stated: on a line `re s = σ` where the
transform converges absolutely and is integrable along the line, the Bromwich integral returns `f t` at
every point of continuity. For the one-sided transform it returns `f t` for `t > 0` and `0` for
`t < 0`: the inverse only sees the half-line, which is the "causality" the two-sided entry D2-028 says
is lost unless the strip is specified. -/

theorem bromwich_bilaplace [CompleteSpace E] {σ : ℝ} {f : ℝ → E} {t : ℝ}
    (hf : BilaplaceConvergent f σ) (hF : VerticalIntegrable (bilaplace f) σ)
    (ht : ContinuousAt f t) : bromwich σ (bilaplace f) t = f t := by
  have hmel : mellin (fun x => f (-Real.log x)) = bilaplace f :=
    funext fun s => (bilaplace_eq_mellin f s).symm
  have hcont : ContinuousAt (fun x => f (-Real.log x)) (rexp (-t)) := by
    refine ContinuousAt.comp_of_eq ht ?_ (by simp [Real.log_exp])
    exact (Real.continuousAt_log (exp_pos _).ne').neg
  have := mellinInv_mellin_eq σ (fun x => f (-Real.log x)) (exp_pos (-t))
    ((bilaplaceConvergent_iff_mellinConvergent f σ).1 hf) (hmel ▸ hF) hcont
  rw [bromwich_eq_mellinInv, ← hmel, this]
  simp [Real.log_exp]

theorem laplace_eq_bilaplace_indicator (f : ℝ → E) (s : ℂ) :
    laplace f s = bilaplace ((Ioi (0 : ℝ)).indicator f) s := by
  rw [laplace, bilaplace, ← integral_indicator measurableSet_Ioi]
  congr 1; funext t
  by_cases ht : t ∈ Ioi (0 : ℝ) <;> simp [ht]

theorem laplaceConvergent_iff_indicator (f : ℝ → E) (s : ℂ) :
    LaplaceConvergent f s ↔ BilaplaceConvergent ((Ioi (0 : ℝ)).indicator f) s := by
  rw [LaplaceConvergent, BilaplaceConvergent, ← integrable_indicator_iff measurableSet_Ioi]
  apply integrable_congr
  refine Eventually.of_forall fun t => ?_
  by_cases ht : t ∈ Ioi (0 : ℝ) <;> simp [ht]

theorem bromwich_laplace_of_pos [CompleteSpace E] {σ : ℝ} {f : ℝ → E} {t : ℝ}
    (hf : LaplaceConvergent f σ) (hF : VerticalIntegrable (laplace f) σ)
    (ht : ContinuousAt f t) (htpos : 0 < t) : bromwich σ (laplace f) t = f t := by
  have heq : laplace f = bilaplace ((Ioi (0 : ℝ)).indicator f) :=
    funext (laplace_eq_bilaplace_indicator f)
  have hc : ContinuousAt ((Ioi (0 : ℝ)).indicator f) t := by
    refine ht.congr ?_
    filter_upwards [Ioi_mem_nhds htpos] with u hu
    simp [indicator_of_mem hu]
  rw [heq, bromwich_bilaplace ((laplaceConvergent_iff_indicator f σ).1 hf) (heq ▸ hF) hc,
    indicator_of_mem (show t ∈ Ioi (0 : ℝ) from htpos)]

theorem bromwich_laplace_of_neg [CompleteSpace E] {σ : ℝ} {f : ℝ → E} {t : ℝ}
    (hf : LaplaceConvergent f σ) (hF : VerticalIntegrable (laplace f) σ) (htneg : t < 0) :
    bromwich σ (laplace f) t = 0 := by
  have heq : laplace f = bilaplace ((Ioi (0 : ℝ)).indicator f) :=
    funext (laplace_eq_bilaplace_indicator f)
  have hc : ContinuousAt ((Ioi (0 : ℝ)).indicator f) t := by
    refine (continuousAt_const (y := (0 : E))).congr ?_
    filter_upwards [Iio_mem_nhds htneg] with u hu
    simp [indicator_of_notMem (show u ∉ Ioi (0 : ℝ) by
      simp only [mem_Ioi, not_lt]; exact (mem_Iio.1 hu).le)]
  rw [heq, bromwich_bilaplace ((laplaceConvergent_iff_indicator f σ).1 hf) (heq ▸ hF) hc,
    indicator_of_notMem (show t ∉ Ioi (0 : ℝ) from not_lt.2 htneg.le)]

/-! ## Convolution to product (D6-086, preserved: "convolution->multiplication")

For the one-sided transform the convolution is `∫_0^t f(τ) g(t - τ) dτ`. Stated over Mathlib's
convolution on the line: two-sided for any pair converging absolutely at `s`, and one-sided for
functions vanishing on `(-∞, 0]`, where the line convolution is the integral over `(0, t)`. -/

/-- Convolution of complex functions on the line, `(f ⋆ g)(t) = ∫ f(τ) g(t - τ) dτ`. -/
abbrev conv (f g : ℝ → ℂ) : ℝ → ℂ := convolution f g (ContinuousLinearMap.mul ℂ ℂ) volume

theorem conv_apply (f g : ℝ → ℂ) (t : ℝ) : conv f g t = ∫ τ, f τ * g (t - τ) := by
  simp [conv, convolution_def]

theorem bilaplace_conv {f g : ℝ → ℂ} {s : ℂ} (hf : BilaplaceConvergent f s)
    (hg : BilaplaceConvergent g s) : bilaplace (conv f g) s = bilaplace f s * bilaplace g s := by
  let F : ℝ → ℂ := fun t => cexp (-s * t) * f t
  let G : ℝ → ℂ := fun t => cexp (-s * t) * g t
  have hpt : ∀ t : ℝ, cexp (-s * t) • conv f g t = conv F G t := by
    intro t
    rw [conv_apply, conv_apply, smul_eq_mul, ← integral_const_mul]
    congr 1; funext τ
    have : cexp (-s * t) = cexp (-s * τ) * cexp (-s * ↑(t - τ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    simp only [F, G]; rw [this]; ring
  have hF : Integrable F := hf
  have hG : Integrable G := hg
  simp only [bilaplace]
  simp_rw [hpt]
  rw [integral_convolution (ContinuousLinearMap.mul ℂ ℂ) hF hG]
  simp [F, G, smul_eq_mul]

/-- For functions vanishing on `(-∞, 0]`, the line convolution is `∫_0^t f(τ) g(t - τ) dτ`. -/
theorem conv_eq_integral_Ioo {f g : ℝ → ℂ} (hf : ∀ t ≤ 0, f t = 0) (hg : ∀ t ≤ 0, g t = 0)
    (t : ℝ) : conv f g t = ∫ τ in Ioo 0 t, f τ * g (t - τ) := by
  rw [conv_apply, setIntegral_eq_integral_of_forall_compl_eq_zero]
  intro τ hτ
  rcases le_or_gt τ 0 with h | h
  · simp [hf τ h]
  · have : t ≤ τ := by
      by_contra hlt; exact hτ ⟨h, lt_of_not_ge hlt⟩
    simp [hg (t - τ) (by linarith)]

theorem conv_eq_zero_of_nonpos {f g : ℝ → ℂ} (hf : ∀ t ≤ 0, f t = 0) (hg : ∀ t ≤ 0, g t = 0)
    {t : ℝ} (ht : t ≤ 0) : conv f g t = 0 := by
  rw [conv_eq_integral_Ioo hf hg, Ioo_eq_empty (not_lt.2 ht), Measure.restrict_empty,
    integral_zero_measure]

theorem laplace_eq_bilaplace_of_nonpos {f : ℝ → E} (hf : ∀ t ≤ 0, f t = 0) (s : ℂ) :
    laplace f s = bilaplace f s := by
  rw [laplace_eq_bilaplace_indicator]
  congr 1; funext t
  by_cases ht : t ∈ Ioi (0 : ℝ)
  · simp [ht]
  · simp [ht, hf t (not_lt.1 ht)]

theorem bilaplaceConvergent_of_nonpos {f : ℝ → E} (hf : ∀ t ≤ 0, f t = 0) {s : ℂ}
    (h : LaplaceConvergent f s) : BilaplaceConvergent f s := by
  refine (integrable_congr (Eventually.of_forall fun t => ?_)).1
    ((laplaceConvergent_iff_indicator f s).1 h)
  by_cases ht : t ∈ Ioi (0 : ℝ)
  · simp [ht]
  · simp [ht, hf t (not_lt.1 ht)]

theorem laplace_conv {f g : ℝ → ℂ} {s : ℂ} (hf0 : ∀ t ≤ 0, f t = 0) (hg0 : ∀ t ≤ 0, g t = 0)
    (hf : LaplaceConvergent f s) (hg : LaplaceConvergent g s) :
    laplace (conv f g) s = laplace f s * laplace g s := by
  rw [laplace_eq_bilaplace_of_nonpos (fun t ht => conv_eq_zero_of_nonpos hf0 hg0 ht),
    laplace_eq_bilaplace_of_nonpos hf0, laplace_eq_bilaplace_of_nonpos hg0,
    bilaplace_conv (bilaplaceConvergent_of_nonpos hf0 hf) (bilaplaceConvergent_of_nonpos hg0 hg)]

/-! ## Differentiation to multiplication by `s` (D6-086, description: "Reduces ODEs to algebraic")

No field of the entry states the rule that makes the description true: `L(f') = s L(f) - f(0)`. -/

theorem hasDerivAt_cexp_neg_mul (s : ℂ) (t : ℝ) :
    HasDerivAt (fun u : ℝ => cexp (-s * u)) (-s * cexp (-s * t)) t := by
  have := (((hasDerivAt_id (t : ℂ)).const_mul (-s)).cexp).comp_ofReal
  simpa [mul_comm] using this

theorem laplace_deriv {f f' : ℝ → ℂ} {s : ℂ}
    (hd : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt f (f' t) t) (h0 : ContinuousWithinAt f (Ioi 0) 0)
    (hf : LaplaceConvergent f s) (hf' : LaplaceConvergent f' s)
    (hlim : Tendsto (fun t : ℝ => cexp (-s * t) * f t) atTop (𝓝 0)) :
    laplace f' s = s * laplace f s - f 0 := by
  have hu : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt (fun u : ℝ => cexp (-s * u)) (-s * cexp (-s * t)) t :=
    fun t _ => hasDerivAt_cexp_neg_mul s t
  have huv' : IntegrableOn ((fun u : ℝ => cexp (-s * u)) * f') (Ioi 0) := hf'
  have hu'v : IntegrableOn ((fun t : ℝ => -s * cexp (-s * t)) * f) (Ioi 0) := by
    have h1 : IntegrableOn (fun t : ℝ => cexp (-s * t) * f t) (Ioi 0) := hf
    exact (h1.const_mul (-s)).congr (Eventually.of_forall fun t => by
      simp only [Pi.mul_apply]; ring)
  have hz : Tendsto ((fun u : ℝ => cexp (-s * u)) * f) (𝓝[>] 0) (𝓝 (f 0)) := by
    have hc : Tendsto (fun u : ℝ => cexp (-s * u)) (𝓝[>] 0) (𝓝 1) := by
      have : Continuous (fun u : ℝ => cexp (-s * u)) := by fun_prop
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    have := hc.mul h0
    rw [one_mul] at this
    exact this
  have key := integral_Ioi_mul_deriv_eq_deriv_mul hu hd huv' hu'v hz hlim
  simp only [laplace, smul_eq_mul]
  rw [key]
  have : ∫ t in Ioi (0 : ℝ), -s * cexp (-s * t) * f t = -s * ∫ t in Ioi (0 : ℝ), cexp (-s * t) * f t := by
    rw [← integral_const_mul]; congr 1; funext t; ring
  rw [this]; ring

/-! ## Initial and final value theorems (D6-086, preserved: "initial/final value theorems")

The entry files two theorems under "preserved". Each says how a limit of `f` corresponds to a limit
of `s F(s)`, in one direction and under hypotheses: `t → ∞` with `s → 0⁺` (final value), `t → 0⁺`
with `s → ∞` (initial value). Stated for bounded measurable `f`. The non-degeneracy section below
shows the final value theorem has no converse. -/

theorem mul_laplace_eq {f : ℝ → ℂ} {s : ℝ} (hs : 0 < s) :
    (s : ℂ) * laplace f s = ∫ u in Ioi (0 : ℝ), cexp (-(u : ℂ)) * f (u / s) := by
  have h := integral_comp_mul_left_Ioi (fun u : ℝ => cexp (-(u : ℂ)) * f (u / s)) 0 hs
  simp only [mul_zero] at h
  have hl : laplace f s = ∫ t in Ioi (0 : ℝ), cexp (-((s * t : ℝ) : ℂ)) * f (s * t / s) := by
    simp only [laplace, smul_eq_mul]
    congr 1; funext t
    rw [mul_div_cancel_left₀ _ hs.ne']; push_cast; ring_nf
  rw [hl, h, Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hs.ne',
    Complex.ofReal_one, one_mul]

private theorem integral_cexp_neg_mul_const (L : ℂ) :
    ∫ u in Ioi (0 : ℝ), cexp (-(u : ℂ)) * L = L := by
  rw [integral_mul_const]
  have : ∫ u in Ioi (0 : ℝ), cexp (-(u : ℂ)) = 1 := by
    simpa using integral_exp_mul_complex_Ioi (a := -1) (by simp) 0
  rw [this, one_mul]

private theorem tendsto_mul_laplace_aux {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {f : ℝ → ℂ} {L : ℂ} {C : ℝ} (hm : Measurable f) (hb : ∀ t, ‖f t‖ ≤ C)
    {r : ι → ℝ} (hpos : ∀ᶠ i in l, 0 < r i)
    (hpt : ∀ u : ℝ, 0 < u → Tendsto (fun i => f (u / r i)) l (𝓝 L)) :
    Tendsto (fun i => (r i : ℂ) * laplace f (r i)) l (𝓝 L) := by
  have hint : Tendsto (fun i => ∫ u in Ioi (0 : ℝ), cexp (-(u : ℂ)) * f (u / r i)) l
      (𝓝 (∫ u in Ioi (0 : ℝ), cexp (-(u : ℂ)) * L)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun u => C * rexp (-u)) ?_ ?_ ?_ ?_
    · refine Eventually.of_forall fun i => ?_
      exact ((by fun_prop : Continuous fun u : ℝ => cexp (-(u : ℂ))).measurable.mul
        (hm.comp (measurable_id.div_const _))).aestronglyMeasurable
    · refine Eventually.of_forall fun i => Eventually.of_forall fun u => ?_
      rw [norm_mul, Complex.norm_exp]
      simp only [neg_re, ofReal_re]
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (hb _) (exp_pos _).le
    · exact (integrableOn_exp_neg_Ioi 0).const_mul C
    · rw [ae_restrict_iff' measurableSet_Ioi]
      exact Eventually.of_forall fun u hu => tendsto_const_nhds.mul (hpt u hu)
  rw [integral_cexp_neg_mul_const] at hint
  refine hint.congr' ?_
  filter_upwards [hpos] with i hi
  exact (mul_laplace_eq hi).symm

/-- Final value theorem: if `f(t) → L` as `t → ∞`, then `s F(s) → L` as `s → 0⁺`. -/
theorem tendsto_mul_laplace_nhdsGT_zero {f : ℝ → ℂ} {L : ℂ} {C : ℝ} (hm : Measurable f)
    (hb : ∀ t, ‖f t‖ ≤ C) (hlim : Tendsto f atTop (𝓝 L)) :
    Tendsto (fun s : ℝ => (s : ℂ) * laplace f s) (𝓝[>] 0) (𝓝 L) := by
  refine tendsto_mul_laplace_aux (r := id) hm hb self_mem_nhdsWithin fun u hu => ?_
  refine hlim.comp ?_
  simp only [id, div_eq_mul_inv]
  exact tendsto_inv_nhdsGT_zero.const_mul_atTop hu

/-- Initial value theorem: if `f(t) → L` as `t → 0⁺`, then `s F(s) → L` as `s → ∞`. -/
theorem tendsto_mul_laplace_atTop {f : ℝ → ℂ} {L : ℂ} {C : ℝ} (hm : Measurable f)
    (hb : ∀ t, ‖f t‖ ≤ C) (hlim : Tendsto f (𝓝[>] 0) (𝓝 L)) :
    Tendsto (fun s : ℝ => (s : ℂ) * laplace f s) atTop (𝓝 L) := by
  refine tendsto_mul_laplace_aux (r := id) hm hb (eventually_gt_atTop 0) fun u hu => ?_
  refine hlim.comp ?_
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · simpa using (tendsto_const_nhds (x := u)).div_atTop tendsto_id
  · filter_upwards [eventually_gt_atTop 0] with s hs
    exact div_pos hu hs

/-! ## Non-degeneracy

Each statement above is instantiated on a concrete function: its hypotheses can be met and its
conclusion is not vacuous. The last group shows the final value theorem has no converse: for
`f(t) = e^{it}` the limit of `s F(s)` as `s → 0⁺` exists (it is 0) while `f` has no limit, so the
entry's "preserved: final value theorem" cannot be read as a two-way correspondence of limits. -/

section NonDegeneracy

/-- `L(e^{-at})(s) = 1/(s + a)` on `re s > -re a`. -/
theorem laplace_cexp_neg_mul (a s : ℂ) (h : -a.re < s.re) :
    laplace (fun t : ℝ => cexp (-a * t)) s = 1 / (s + a) := by
  have hre : (-(s + a)).re < 0 := by simp; linarith
  have hne : s + a ≠ 0 := by
    intro h0; have := congrArg Complex.re h0; simp at this; linarith
  simp only [laplace, smul_eq_mul]
  rw [show (fun t : ℝ => cexp (-s * t) * cexp (-a * t)) = fun t : ℝ => cexp (-(s + a) * t) by
    funext t; rw [← Complex.exp_add]; ring_nf]
  rw [integral_exp_mul_complex_Ioi hre 0]
  simp only [ofReal_zero, mul_zero, Complex.exp_zero]
  rw [show -(s + a) = -(s + a) from rfl, neg_div_neg_eq]

theorem laplaceConvergent_cexp_neg_mul (a s : ℂ) (h : -a.re < s.re) :
    LaplaceConvergent (fun t : ℝ => cexp (-a * t)) s := by
  have hre : (-(s + a)).re < 0 := by simp; linarith
  refine (integrableOn_exp_mul_complex_Ioi hre 0).congr_fun (fun t _ => ?_) measurableSet_Ioi
  rw [smul_eq_mul, ← Complex.exp_add]; ring_nf

/-- The exponential-bound theorem applies to a constant, with `a = 0`. -/
example (s : ℂ) (hs : 0 < s.re) : LaplaceConvergent (fun _ : ℝ => (1 : ℂ)) s :=
  laplaceConvergent_of_le_exp (C := 1) (a := 0) aestronglyMeasurable_const
    (fun t _ => by simp) hs

/-- Convolution: with `f = g = e^{-t}` on `t > 0` and `0` elsewhere, `f ⋆ g = t e^{-t}`, and the
statement gives `L(f ⋆ g)(s) = 1/(s + 1)^2`. -/
example (s : ℂ) (hs : -1 < s.re) :
    let f : ℝ → ℂ := (Ioi (0 : ℝ)).indicator fun t => cexp (-1 * t)
    laplace (conv f f) s = 1 / (s + 1) ^ 2 := by
  intro f
  have h0 : ∀ t ≤ 0, f t = 0 := fun t ht =>
    indicator_of_notMem (show t ∉ Ioi (0 : ℝ) from not_lt.2 ht) _
  have hl : laplace f s = laplace (fun t : ℝ => cexp (-1 * t)) s := by
    simp only [laplace]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    simp [f, indicator_of_mem ht]
  have hc : LaplaceConvergent f s := by
    have := laplaceConvergent_cexp_neg_mul 1 s (by simpa using hs)
    exact this.congr_fun (fun t ht => by simp [f, indicator_of_mem ht]) measurableSet_Ioi
  rw [laplace_conv h0 h0 hc hc, hl, laplace_cexp_neg_mul 1 s (by simpa using hs),
    div_mul_div_comm, one_mul, ← sq]

/-- Differentiation: `f = e^{-t}` meets every hypothesis of `laplace_deriv` on `re s > -1`. -/
example (s : ℂ) (hs : -1 < s.re) :
    laplace (fun t : ℝ => -cexp (-1 * t)) s = s * laplace (fun t : ℝ => cexp (-1 * t)) s - 1 := by
  have hd : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt (fun t : ℝ => cexp (-1 * t)) (-cexp (-1 * t)) t :=
    fun t _ => by simpa using hasDerivAt_cexp_neg_mul 1 t
  have hc : LaplaceConvergent (fun t : ℝ => cexp (-1 * t)) s :=
    laplaceConvergent_cexp_neg_mul 1 s (by simpa using hs)
  have hc' : LaplaceConvergent (fun t : ℝ => -cexp (-1 * t)) s := by
    have := hc.neg
    exact this.congr (Eventually.of_forall fun t => by simp)
  have hlim : Tendsto (fun t : ℝ => cexp (-s * t) * cexp (-1 * t)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have : (fun t : ℝ => ‖cexp (-s * t) * cexp (-1 * t)‖) = fun t => rexp (-(s.re + 1) * t) := by
      funext t; rw [norm_mul, norm_cexp_neg_mul, show (-1 : ℂ) = -((1 : ℝ) : ℂ) by simp,
        norm_cexp_neg_mul, ← Real.exp_add]; simp; ring_nf
    rw [this]
    exact tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (by linarith : -(s.re + 1) < 0))
  have hcont : ContinuousWithinAt (fun t : ℝ => cexp (-1 * t)) (Ioi 0) 0 :=
    (by fun_prop : Continuous fun t : ℝ => cexp (-1 * t)).continuousWithinAt
  simpa using laplace_deriv hd hcont hc hc' hlim

/-- Final value theorem, hypotheses met: a constant. -/
example : Tendsto (fun s : ℝ => (s : ℂ) * laplace (fun _ : ℝ => (1 : ℂ)) s) (𝓝[>] 0) (𝓝 1) :=
  tendsto_mul_laplace_nhdsGT_zero (C := 1) measurable_const (fun _ => by simp) tendsto_const_nhds

/-- Initial value theorem, hypotheses met: a constant. -/
example : Tendsto (fun s : ℝ => (s : ℂ) * laplace (fun _ : ℝ => (1 : ℂ)) s) atTop (𝓝 1) :=
  tendsto_mul_laplace_atTop (C := 1) measurable_const (fun _ => by simp) tendsto_const_nhds

theorem laplace_cexp_mul_I {s : ℂ} (hs : 0 < s.re) :
    laplace (fun t : ℝ => cexp (I * t)) s = 1 / (s - I) := by
  have := laplace_cexp_neg_mul (-I) s (by simpa using hs)
  simpa [sub_eq_add_neg] using this

/-- `e^{it}` has no limit as `t → ∞`. -/
theorem not_tendsto_cexp_mul_I (L : ℂ) : ¬ Tendsto (fun t : ℝ => cexp (I * t)) atTop (𝓝 L) := by
  intro h
  have h1 : Tendsto (fun n : ℕ => (2 * π * n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity)
  have h2 : Tendsto (fun n : ℕ => (2 * π * n + π : ℝ)) atTop atTop :=
    tendsto_atTop_add_const_right _ π h1
  have e1 : ∀ n : ℕ, cexp (I * ((2 * π * n : ℝ) : ℂ)) = 1 := fun n => by
    rw [← exp_nat_mul_two_pi_mul_I n]; congr 1; push_cast; ring
  have e2 : ∀ n : ℕ, cexp (I * ((2 * π * n + π : ℝ) : ℂ)) = -1 := fun n => by
    have : I * ((2 * π * n + π : ℝ) : ℂ) = n * (2 * π * I) + π * I := by push_cast; ring
    rw [this, Complex.exp_add, exp_nat_mul_two_pi_mul_I, exp_pi_mul_I, one_mul]
  have l1 := h.comp h1
  have l2 := h.comp h2
  simp only [Function.comp_def, e1] at l1
  simp only [Function.comp_def, e2] at l2
  have := (tendsto_nhds_unique tendsto_const_nhds l1).trans (tendsto_nhds_unique tendsto_const_nhds l2).symm
  norm_num at this

/-- Yet `s L(e^{it})(s) = s/(s - i) → 0` as `s → 0⁺`: the final value theorem has no converse. -/
theorem tendsto_mul_laplace_cexp_mul_I :
    Tendsto (fun s : ℝ => (s : ℂ) * laplace (fun t : ℝ => cexp (I * t)) s) (𝓝[>] 0) (𝓝 0) := by
  have hne : ((0 : ℝ) : ℂ) - I ≠ 0 := by simp [Complex.I_ne_zero]
  have hc : ContinuousAt (fun s : ℝ => (s : ℂ) * (1 / ((s : ℂ) - I))) 0 :=
    continuous_ofReal.continuousAt.mul
      (continuousAt_const.div (continuous_ofReal.continuousAt.sub continuousAt_const) hne)
  have h0 : ((0 : ℝ) : ℂ) * (1 / (((0 : ℝ) : ℂ) - I)) = 0 := by simp
  have := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  rw [h0] at this
  refine this.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  rw [laplace_cexp_mul_I (by simpa using hs)]

/-- Inversion, hypotheses met: `f(t) = e^{-t} - e^{-2t}` on the line `re s = 0`. Its transform
`1/((s+1)(s+2))` is integrable along the line, and the Bromwich integral returns `f` for `t > 0`
and `0` for `t < 0`. -/
theorem laplace_example_inv :
    let f : ℝ → ℂ := fun t => cexp (-1 * t) - cexp (-2 * t)
    (∀ t : ℝ, 0 < t → bromwich 0 (laplace f) t = f t) ∧
    (∀ t : ℝ, t < 0 → bromwich 0 (laplace f) t = 0) := by
  intro f
  have hc1 : ∀ s : ℂ, -1 < s.re → LaplaceConvergent (fun t : ℝ => cexp (-1 * t)) s :=
    fun s hs => laplaceConvergent_cexp_neg_mul 1 s (by simpa using hs)
  have hc2 : ∀ s : ℂ, -1 < s.re → LaplaceConvergent (fun t : ℝ => cexp (-2 * t)) s :=
    fun s hs => laplaceConvergent_cexp_neg_mul 2 s (by simp; linarith)
  have hF : ∀ s : ℂ, -1 < s.re → laplace f s = 1 / (s + 1) - 1 / (s + 2) := by
    intro s hs
    rw [show f = (fun t : ℝ => cexp (-1 * t)) - (fun t : ℝ => cexp (-2 * t)) from rfl,
      laplace_sub (hc1 s hs) (hc2 s hs), laplace_cexp_neg_mul 1 s (by simpa using hs),
      laplace_cexp_neg_mul 2 s (by simp; linarith)]
  have hconv : LaplaceConvergent f ((0 : ℝ) : ℂ) := (hc1 _ (by simp)).sub (hc2 _ (by simp))
  have hvert : VerticalIntegrable (laplace f) 0 := by
    have hb : ∀ y : ℝ, ‖laplace f ((0 : ℝ) + y * I)‖ ≤ (1 + y ^ 2)⁻¹ := by
      intro y
      have hy1 : ‖(y * I + 1 : ℂ)‖ ^ 2 = 1 + y ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
      have hy2 : ‖(y * I + 2 : ℂ)‖ ^ 2 = 4 + y ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
      have hn1 : (y * I + 1 : ℂ) ≠ 0 := by
        intro h0; have := congrArg Complex.re h0; simp at this
      have hn2 : (y * I + 2 : ℂ) ≠ 0 := by
        intro h0; have := congrArg Complex.re h0; simp at this
      have hle : ‖(y * I + 1 : ℂ)‖ ≤ ‖(y * I + 2 : ℂ)‖ := by
        have := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1
          (by rw [hy1, hy2]; linarith : ‖(y * I + 1 : ℂ)‖ ^ 2 ≤ ‖(y * I + 2 : ℂ)‖ ^ 2)
        exact this
      have heq : laplace f ((0 : ℝ) + y * I) = 1 / ((y * I + 1) * (y * I + 2)) := by
        rw [hF _ (by simp)]
        simp only [ofReal_zero, zero_add]
        rw [div_sub_div _ _ hn1 hn2]
        congr 1; ring
      rw [heq, norm_div, norm_one, norm_mul, ← hy1, sq]
      have hp : 0 < ‖(y * I + 1 : ℂ)‖ := norm_pos_iff.2 hn1
      rw [one_div]
      exact inv_anti₀ (mul_pos hp hp) (mul_le_mul_of_nonneg_left hle hp.le)
    refine Integrable.mono' integrable_inv_one_add_sq ?_ (Eventually.of_forall hb)
    have : ContinuousOn (fun y : ℝ => laplace f ((0 : ℝ) + y * I)) univ := by
      have heq : ∀ y : ℝ, laplace f ((0 : ℝ) + y * I) = 1 / ((0 : ℝ) + y * I + 1) - 1 / ((0 : ℝ) + y * I + 2) :=
        fun y => hF _ (by simp)
      simp_rw [heq]
      refine ContinuousOn.sub ?_ ?_ <;> refine continuousOn_const.div (by fun_prop) fun y _ => ?_ <;>
        (intro h0; have := congrArg Complex.re h0; simp at this)
    exact (continuousOn_univ.1 this).aestronglyMeasurable
  have hcont : ∀ t, ContinuousAt f t := fun t => by fun_prop
  exact ⟨fun t ht => bromwich_laplace_of_pos hconv hvert (hcont t) ht,
    fun t ht => bromwich_laplace_of_neg hconv hvert ht⟩

end NonDegeneracy

end Bridges.Laplace
