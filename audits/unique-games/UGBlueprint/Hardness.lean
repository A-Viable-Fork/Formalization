/-
Role: the step from openai/math's `theorem11` to the Unique Games Conjecture as an NP-hardness
statement, with the two premises the theorem does not state carried as named liabilities.
Contract: `ugHard` is proved from `theorem11` and the two floors below; each floor is a `sorry`,
listed by `#print axioms ugHard` (UGBlueprint/Axioms.lean) and in the audit README.

`theorem11` gives, for each pair of errors, one polynomial-time reduction from binary 3SAT to
Unique Games with that gap. The conjecture asks that the gap problem be NP-hard. The two are
joined by two premises (Math_Map D8-X09, conditions; Philosophy reviews/MM-DR-002-REVIEW.md):
binary 3SAT is NP-hard in this machine model (Cook-Levin), and polynomial-time reductions in this
machine model compose. Both are stated here over Mathlib's `Turing.FinTM2`, with every tape
alphabet finite, the guard `theorem11` itself adds (`FiniteAlphabet`), since Mathlib's `FinTM2`
asks finiteness of the input alphabet only.

Crux record (CONTRACT.md):
- `ugHard`: hard step, the gap reduction; disposition cited (`theorem11`, judged by the gold
  standard in this audit). Remaining steps are bookkeeping: shrinking the errors to (0, 1/2) and
  precomposing with the Cook-Levin reduction.
- `cookLevin`: hard step, encoding a polynomial-time TM2 verifier's run as a 3-CNF; open.
- `polyComputable_comp`: hard step, running two TM2 machines in sequence on disjoint stacks with
  the time bound `p (q n)` plus copying; open.
-/
import OAI.Computability.UniqueGames.Theorem

namespace Formalization.Audit.UniqueGames

open Turing
open OAI.UniqueGamesTheorem
open OAI.UniqueGamesTheorem.Foundations

/-! ## The machine model -/

/-- `f`, read on raw bits, is computed in polynomial time by a TM2 machine whose every tape
alphabet is finite, with its output encoded by `eb`. -/
def PolyComputable {β βΓ : Type} (eb : β → List βΓ) (f : List Bool → β) : Prop :=
  ∃ c : TM2ComputableInPolyTime (id : List Bool → List Bool) eb f,
    Complexity.MachineFiniteAlphabet.FiniteAlphabet c.tm

/-- Polynomial-time many-one reduction between languages of bit strings. -/
def PolyReduces (L L' : List Bool → Prop) : Prop :=
  ∃ f : List Bool → List Bool, PolyComputable (id : List Bool → List Bool) f ∧ ∀ x, L x ↔ L' (f x)

/-- An instance and a witness on one tape, with a separator. -/
def pairCode (p : List Bool × List Bool) : List (Option Bool) :=
  p.1.map some ++ none :: p.2.map some

/-- NP, in the verifier form: a polynomial bound on witnesses and a verifier computed in
polynomial time (in the length of instance and witness) by a TM2 machine with finite alphabets. -/
def InNP (L : List Bool → Prop) : Prop :=
  ∃ (p : Polynomial ℕ) (V : List Bool × List Bool → Bool)
    (c : TM2ComputableInPolyTime pairCode (fun b : Bool => [b]) V),
    Complexity.MachineFiniteAlphabet.FiniteAlphabet c.tm ∧
    ∀ x, L x ↔ ∃ w : List Bool, w.length ≤ p.eval x.length ∧ V (x, w) = true

/-- Every NP language reduces to `L`. -/
def NPHard (L : List Bool → Prop) : Prop := ∀ L', InNP L' → PolyReduces L' L

/-- The fraction of constraints a labeling satisfies. -/
noncomputable def value {q : Nat} (g : Target.Instance q) (labeling : Fin g.vertices → Fin q) : ℝ :=
  (Target.countSatisfied labeling g.constraints : ℝ) / g.constraints.length

/-- Khot's conjecture for one pair of errors, as NP-hardness of the gap: one alphabet size `q`
such that every NP language reduces in polynomial time to Unique Games over `q` labels, with
instances of the language sent to games of value at least `1 - ε` and the rest to games of
value at most `δ`. The games are general permutation games. -/
def UGHard (ε δ : ℝ) : Prop :=
  ∃ q : Nat, ∀ L, InNP L → ∃ construct : List Bool → Target.Instance q,
    PolyComputable Complexity.gameBits construct ∧
    (∀ x, L x → ∃ labeling, 1 - ε ≤ value (construct x) labeling) ∧
    (∀ x, ¬ L x → ∀ labeling, value (construct x) labeling ≤ δ)

/-! ## The two floors -/

/-- Cook-Levin for binary 3SAT under openai/math's codec, in the TM2 model. Floor: open. -/
theorem cookLevin : NPHard BinaryLanguage.language := by
  sorry

/-- Polynomial-time computations compose. Floor: open. -/
theorem polyComputable_comp {β βΓ : Type} {eb : β → List βΓ} {f : List Bool → List Bool}
    {g : List Bool → β} (hf : PolyComputable (id : List Bool → List Bool) f)
    (hg : PolyComputable eb g) : PolyComputable eb (g ∘ f) := by
  sorry

/-! ## The conjecture from `theorem11` and the floors -/

/-- The Unique Games Conjecture, in the NP-hardness form above, for every pair of positive
errors. -/
theorem ugHard (ε δ : ℝ) (hε : 0 < ε) (hδ : 0 < δ) : UGHard ε δ := by
  have hε' : 0 < min ε (1 / 4) := lt_min hε (by norm_num)
  have hδ' : 0 < min δ (1 / 4) := lt_min hδ (by norm_num)
  obtain ⟨R⟩ := theorem11 (min ε (1 / 4)) (min δ (1 / 4)) hε'
    (lt_of_le_of_lt (min_le_right _ _) (by norm_num)) hδ'
    (lt_of_le_of_lt (min_le_right _ _) (by norm_num))
  refine ⟨R.alphabet, fun L hL => ?_⟩
  obtain ⟨f, hf, hLf⟩ := cookLevin L hL
  refine ⟨R.construct ∘ f, polyComputable_comp hf ⟨R.computation, R.finiteAlphabet⟩, ?_, ?_⟩
  · intro x hx
    obtain ⟨labeling, h⟩ := R.completeness (f x) ((hLf x).1 hx)
    exact ⟨labeling, le_trans (by linarith [min_le_left ε (1 / 4)]) h⟩
  · intro x hx labeling
    have h := R.soundness (f x) (fun h => hx ((hLf x).2 h)) labeling
    exact le_trans h (min_le_left _ _)

/-! ## Non-degeneracy (CONTRACT.md, Statement fidelity) -/

/-- The source language is not empty: the empty formula, encoded as `[false]`, is satisfiable. -/
example : BinaryLanguage.language [false] := by
  exact ⟨⟨[]⟩, rfl, ⟨fun _ => true, by simp⟩⟩

/-- The source language is not everything: `[]` decodes to no formula. -/
example : ¬ BinaryLanguage.language [] := by
  rintro ⟨F, hF, -⟩
  cases hF

end Formalization.Audit.UniqueGames
