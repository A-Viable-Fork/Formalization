/-
Universe-level predicates of the Lean 4 kernel, proved exact.

The kernel decides "this sort is Prop" with `normalizes_to_zero` and "this inductive type is not
an inductive predicate for any universe assignment" with `is_not_zero` (src/kernel/level.cpp at
commit 470d5ce, receipts K077 and K078). Two 2026 soundness bugs (#14613, #14807) came from
deciding Prop-ness wrongly. This file models kernel levels, mirrors the two C++ functions case
for case, and proves each is exact against the level semantics, with `imax` as in Lean's own
`Nat.imax` (receipt K079):

* `normalizesToZero l = true ↔ ∀ σ, eval σ l = 0`
* `isNotZero l = true ↔ ∀ σ, eval σ l ≠ 0`

Scope. Level metavariables are omitted: declarations containing them are rejected before type
checking. Parameters are indexed by `Nat`; the semantics does not depend on the name type. What
is verified is the mirror, not the C++: the mirror's faithfulness rests on reading the receipted
source, and the C++ still runs on the runtime (TRUSTED-BASE.md, TB-RUNTIME).

Crux record (CONTRACT.md). Hard step: the `max` case of `isNotZero_iff`, where "always nonzero"
must follow from neither side alone being shown nonzero. Disposition: proved, by monotonicity of
`eval` in the assignment, which reduces both sides to the all-zero assignment.
-/
namespace Formalization.Kernel.Level

/-- Kernel universe levels (src/kernel/level.h), without metavariables. -/
inductive Level where
  | zero
  | succ (l : Level)
  | max (a b : Level)
  | imax (a b : Level)
  | param (n : Nat)
  deriving Repr, DecidableEq, Inhabited


/-- Value of a level under an assignment of naturals to its parameters. -/
def eval (σ : Nat → Nat) : Level → Nat
  | .zero => 0
  | .succ l => eval σ l + 1
  | .max a b => Nat.max (eval σ a) (eval σ b)
  | .imax a b => if eval σ b = 0 then 0 else Nat.max (eval σ a) (eval σ b)
  | .param n => σ n

/-- Mirror of `normalizes_to_zero` (receipt K078). -/
def normalizesToZero : Level → Bool
  | .zero => true
  | .param _ => false
  | .succ _ => false
  | .max a b => normalizesToZero a && normalizesToZero b
  | .imax _ b => normalizesToZero b

/-- Mirror of `is_not_zero` (receipt K077). -/
def isNotZero : Level → Bool
  | .zero => false
  | .param _ => false
  | .succ _ => true
  | .max a b => isNotZero a || isNotZero b
  | .imax _ b => isNotZero b

/-- `eval` is monotone in the assignment. -/
theorem eval_mono {σ τ : Nat → Nat} (h : ∀ n, σ n ≤ τ n) : ∀ l, eval σ l ≤ eval τ l
  | .zero => Nat.le_refl _
  | .succ l => Nat.succ_le_succ (eval_mono h l)
  | .param n => h n
  | .max a b => by
      have ha := eval_mono h a
      have hb := eval_mono h b
      simp only [eval, Nat.max_def]
      split <;> split <;> omega
  | .imax a b => by
      have ha := eval_mono h a
      have hb := eval_mono h b
      simp only [eval, Nat.max_def]
      split <;> split <;> (try split) <;> (try split) <;> omega

/-- The all-zero assignment is below every assignment. -/
theorem eval_zero_le (σ : Nat → Nat) (l : Level) : eval (fun _ => 0) l ≤ eval σ l :=
  eval_mono (fun _ => Nat.zero_le _) l

theorem normalizesToZero_iff : ∀ l, normalizesToZero l = true ↔ ∀ σ, eval σ l = 0
  | .zero => by simp [normalizesToZero, eval]
  | .succ l => by simp [normalizesToZero, eval]
  | .param n => by
      simp only [normalizesToZero, eval, Bool.false_eq_true, false_iff]
      intro h
      exact absurd (h fun _ => 1) (by decide)
  | .max a b => by
      have iha := normalizesToZero_iff a
      have ihb := normalizesToZero_iff b
      simp only [normalizesToZero, Bool.and_eq_true, iha, ihb, eval, Nat.max_def]
      constructor
      · intro ⟨ha, hb⟩ σ
        have := ha σ; have := hb σ
        split <;> omega
      · intro h
        constructor
        · intro σ; have := h σ; split at this <;> omega
        · intro σ; have := h σ; split at this <;> omega
  | .imax a b => by
      have ihb := normalizesToZero_iff b
      simp only [normalizesToZero, ihb, eval, Nat.max_def]
      constructor
      · intro hb σ
        simp [hb σ]
      · intro h σ
        have := h σ
        split at this
        · assumption
        · split at this <;> omega

theorem isNotZero_iff : ∀ l, isNotZero l = true ↔ ∀ σ, eval σ l ≠ 0
  | .zero => by simp [isNotZero, eval]
  | .succ l => by simp [isNotZero, eval]
  | .param n => by
      simp only [isNotZero, eval, Bool.false_eq_true, false_iff]
      intro h
      exact h (fun _ => 0) rfl
  | .max a b => by
      have iha := isNotZero_iff a
      have ihb := isNotZero_iff b
      simp only [isNotZero, Bool.or_eq_true, iha, ihb, eval, Nat.max_def]
      constructor
      · intro h σ
        cases h with
        | inl ha => have := ha σ; split <;> omega
        | inr hb => have := hb σ; split <;> omega
      · intro h
        -- Neither side always nonzero: both vanish somewhere, hence at the all-zero assignment.
        apply Classical.byContradiction
        intro hn
        have hna : ¬ ∀ σ, eval σ a ≠ 0 := fun ha => hn (Or.inl ha)
        have hnb : ¬ ∀ σ, eval σ b ≠ 0 := fun hb => hn (Or.inr hb)
        have ⟨σa, hσa⟩ : ∃ σ, eval σ a = 0 :=
          Classical.byContradiction fun hc => hna fun σ he => hc ⟨σ, he⟩
        have ⟨σb, hσb⟩ : ∃ σ, eval σ b = 0 :=
          Classical.byContradiction fun hc => hnb fun σ he => hc ⟨σ, he⟩
        have za := eval_zero_le σa a
        have zb := eval_zero_le σb b
        have := h (fun _ => 0)
        split at this <;> omega
  | .imax a b => by
      have ihb := isNotZero_iff b
      simp only [isNotZero, ihb, eval, Nat.max_def]
      constructor
      · intro hb σ
        have := hb σ
        simp only [this, ite_false]
        split <;> omega
      · intro h σ hb
        exact h σ (by simp [hb])

/-! Non-degeneracy (CONTRACT.md, Statement fidelity): both predicates take both values, on the
cases the 2026 bugs turned on. `imax 1 0` is `Prop` without being syntactically `zero` (#14613). -/
example : normalizesToZero (.imax (.succ .zero) .zero) = true := rfl
example : normalizesToZero (.param 0) = false := rfl
example : normalizesToZero (.imax (.param 0) (.param 0)) = false := rfl
example : isNotZero (.max (.param 0) (.succ .zero)) = true := rfl
example : isNotZero (.imax (.succ .zero) (.param 0)) = false := rfl
example : eval (fun _ => 0) (.imax (.succ .zero) (.param 0)) = 0 := rfl

end Formalization.Kernel.Level
