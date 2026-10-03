/-
`is_prop` (src/kernel/type_checker.cpp at 470d5ce, receipts K057, K058), proved exact given its
oracles. It decides "this type is a proposition" for proof irrelevance (`is_def_eq_proof_irrel`),
for projections out of proofs (`infer_proj`), for structure eta in recursor reduction
(`to_cnstr_when_structure`, inductive.h) and for the theorem check (`add_theorem`).

    expr type_checker::ensure_sort_core(expr e, expr const & s) {
        if (is_sort(e)) return e;
        auto new_e = whnf(e);
        if (is_sort(new_e)) return new_e;
        else throw type_expected_exception(env(), m_lctx, s);
    }
    bool type_checker::is_prop(expr const & e) {
        expr s = ensure_sort(infer_type(e));
        return normalizes_to_zero(sort_level(s));
    }

Terms are abstract (`E`). Type inference, `whnf` and the sort test with its level are an oracle
(`Oracle`); a thrown exception is `none`. The theorems:

* `isProp_eq_some_iff`: `is_prop` answers exactly when inference succeeds and `ensure_sort` finds a
  sort, and then answers `normalizes_to_zero` of that sort's level.
* `isProp_true_iff`, `isProp_false_iff`: given the sort `ensure_sort` returns, `is_prop` answers
  true iff its level is zero under every assignment, and false iff some assignment makes it
  nonzero. Both directions matter: a false positive identifies proofs of a non-proposition, a
  false negative lets `infer_proj` and structure eta take data out of a proof.
* `isProp_none_of_not_sort`: on a type that is not a sort and does not reduce to one, `is_prop`
  throws; it never answers.
* `normalizesToZero_congr`: the answer depends only on the level's value, so it is the same for
  any level the reduction might have produced that is equal under every assignment, in
  particular any level `is_equivalent` identifies with it (`isProp_congr_equiv`).
* `bug14613_shape`, `bug14807_shape`: the two 2026 bug shapes, as the ledger describes them, are
  not exact in this model: zero tested syntactically misses `imax 1 0`, and a type not reduced to
  a sort is answered `false` for a proposition.

What this does not cover. Whether `infer_type` returns the type of `e`, and whether `whnf`
preserves meaning and exposes a sort whenever one is reachable: both are hypotheses of the model,
not results (TB-K-DEFEQ). A `whnf` that misses a sort makes `is_prop` throw, which rejects; a
`whnf` that returns a wrong sort makes it answer about the wrong level. Nor does it cover the
callers' use of the answer. As elsewhere, what is proved is the mirror; its faithfulness rests on
reading the receipted source and on tests/IsPropDiff.lean.

Crux record (CONTRACT.md). Hard step: Prop up to universe normalization, the `imax 1 0` case
behind #14613. Disposition: cited, from `normalizesToZero_iff` (Level.lean, TB-K-LEVEL). Second
hard step: deciding whether the type is a sort at all (#14807). Disposition: pre-empted by choice
of object; with `whnf` an oracle, the remaining content is the case split of `ensure_sort`, which
is proved here, and the semantic question moves to `whnf` (TB-K-DEFEQ).
-/
import Formalization.Kernel.LevelNormalize

namespace Formalization.Kernel.IsProp

open Formalization.Kernel.Level (Level eval normalizesToZero normalizesToZero_iff)
open Formalization.Kernel.LevelNormalize (isEquivalentK isEquivalentK_sound)

/-- What `is_prop` uses from the type checker, over terms `E`. `none` is a thrown exception. -/
structure Oracle (E : Type) where
  /-- `infer_type`. -/
  infer : E → Option E
  /-- `whnf`. -/
  whnf : E → Option E
  /-- `is_sort(e)`, and then `sort_level(e)`. -/
  sortLevel : E → Option Level

variable {E : Type}

/-- `ensure_sort`: the level of `t` if it is a sort, else of its weak head normal form if that is
a sort, else an exception. -/
def ensureSort (O : Oracle E) (t : E) : Option Level :=
  match O.sortLevel t with
  | some l => some l
  | none => (O.whnf t).bind O.sortLevel

/-- `is_prop`. -/
def isProp (O : Oracle E) (e : E) : Option Bool :=
  (O.infer e).bind fun t => (ensureSort O t).map normalizesToZero

theorem ensureSort_eq_some_iff (O : Oracle E) (t : E) (l : Level) :
    ensureSort O t = some l ↔
      O.sortLevel t = some l ∨ (O.sortLevel t = none ∧ ∃ t', O.whnf t = some t' ∧ O.sortLevel t' = some l) := by
  unfold ensureSort
  cases h : O.sortLevel t with
  | some l' => simp
  | none => simp [Option.bind_eq_some_iff]

theorem isProp_eq_some_iff (O : Oracle E) (e : E) (b : Bool) :
    isProp O e = some b ↔
      ∃ t l, O.infer e = some t ∧ ensureSort O t = some l ∧ normalizesToZero l = b := by
  unfold isProp
  simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff]
  exact ⟨fun ⟨t, ht, l, hl, hb⟩ => ⟨t, l, ht, hl, hb⟩, fun ⟨t, l, ht, hl, hb⟩ => ⟨t, ht, l, hl, hb⟩⟩

theorem isProp_eq {O : Oracle E} {e t : E} {l : Level} (ht : O.infer e = some t)
    (hl : ensureSort O t = some l) : isProp O e = some (normalizesToZero l) := by
  simp [isProp, ht, hl]

/-- Given the sort `ensure_sort` returns, `is_prop` answers true exactly when its level is zero
under every assignment. -/
theorem isProp_true_iff {O : Oracle E} {e t : E} {l : Level} (ht : O.infer e = some t)
    (hl : ensureSort O t = some l) : isProp O e = some true ↔ ∀ σ, eval σ l = 0 := by
  rw [isProp_eq ht hl, Option.some.injEq, normalizesToZero_iff]

/-- Given the sort `ensure_sort` returns, `is_prop` answers false exactly when some assignment
makes its level nonzero. -/
theorem isProp_false_iff {O : Oracle E} {e t : E} {l : Level} (ht : O.infer e = some t)
    (hl : ensureSort O t = some l) : isProp O e = some false ↔ ∃ σ, eval σ l ≠ 0 := by
  rw [isProp_eq ht hl, Option.some.injEq]
  constructor
  · intro h
    apply Classical.byContradiction
    intro hn
    have : normalizesToZero l = true :=
      (normalizesToZero_iff l).2 fun σ => Classical.byContradiction fun hσ => hn ⟨σ, hσ⟩
    rw [h] at this; exact Bool.noConfusion this
  · intro ⟨σ, hσ⟩
    cases h : normalizesToZero l
    · rfl
    · exact absurd ((normalizesToZero_iff l).1 h σ) hσ

/-- On a type that is not a sort and does not reduce to one, `is_prop` throws. -/
theorem isProp_none_of_not_sort {O : Oracle E} {e t : E} (ht : O.infer e = some t)
    (h1 : O.sortLevel t = none) (h2 : ∀ t', O.whnf t = some t' → O.sortLevel t' = none) :
    isProp O e = none := by
  cases h : isProp O e with
  | none => rfl
  | some b =>
    obtain ⟨t0, l, ht0, hl, _⟩ := (isProp_eq_some_iff O e b).1 h
    rw [ht] at ht0; cases ht0
    rcases (ensureSort_eq_some_iff O t l).1 hl with h' | ⟨_, t', hw, hs⟩
    · rw [h1] at h'; cases h'
    · rw [h2 t' hw] at hs; cases hs

/-- The answer depends only on the level's value under every assignment. -/
theorem normalizesToZero_congr {l l' : Level} (h : ∀ σ, eval σ l = eval σ l') :
    normalizesToZero l = normalizesToZero l' := by
  cases h1 : normalizesToZero l <;> cases h2 : normalizesToZero l'
  · rfl
  · have := (normalizesToZero_iff l').1 h2
    have : normalizesToZero l = true := (normalizesToZero_iff l).2 fun σ => (h σ).trans (this σ)
    rw [h1] at this; exact Bool.noConfusion this
  · have := (normalizesToZero_iff l).1 h1
    have : normalizesToZero l' = true :=
      (normalizesToZero_iff l').2 fun σ => (h σ).symm.trans (this σ)
    rw [h2] at this; exact Bool.noConfusion this
  · rfl

/-- Two sorts the kernel identifies by `is_equivalent` get the same answer. -/
theorem isProp_congr_equiv {l l' : Level} (h : isEquivalentK l l' = true) :
    normalizesToZero l = normalizesToZero l' :=
  normalizesToZero_congr (isEquivalentK_sound h)

/-! ## The 2026 bug shapes

The ledger describes #14613 as "sorts were recognized as Prop only syntactically" and #14807 as
"is_prop did not require a sort" (trusted-base/bugs.js). The pre-fix C++ is not receipted here;
the two functions below are those descriptions in this model, not transcriptions. Each answers
differently from `isProp` on an oracle the model allows. -/

/-- Zero tested syntactically (the #14613 shape). -/
def isPropSyntactic (O : Oracle E) (e : E) : Option Bool :=
  (O.infer e).bind fun t => (ensureSort O t).map (· == .zero)

/-- No sort required: the inferred type is not reduced, and a non-sort answers false (the #14807
shape). -/
def isPropNoSort (O : Oracle E) (e : E) : Option Bool :=
  (O.infer e).map fun t =>
    match O.sortLevel t with
    | some l => normalizesToZero l
    | none => false

/-- The #14613 shape: a type in `Sort (imax 1 0)` is a proposition, and the syntactic test says
it is not. -/
theorem bug14613_shape :
    ∃ (O : Oracle Level) (e : Level), isProp O e = some true ∧ isPropSyntactic O e = some false :=
  ⟨⟨fun _ => some (.imax (.succ .zero) .zero), some, some⟩, .zero, rfl, rfl⟩

/-- The #14807 shape: a type whose type reduces to `Prop` without being a sort is a proposition,
and the shape without `ensure_sort` says it is not. Terms are `Option Level`, `none` standing for
a non-sort that `whnf` reduces to `Sort 0`. -/
theorem bug14807_shape :
    ∃ (O : Oracle (Option Level)) (e : Option Level),
      isProp O e = some true ∧ isPropNoSort O e = some false :=
  ⟨⟨fun _ => some none, fun t => some (t.getD .zero |> some), id⟩, some .zero, rfl, rfl⟩

/-! Non-degeneracy (CONTRACT.md, Statement fidelity): on one oracle `is_prop` answers true through
the `whnf` branch, false on a parameter, and throws on a non-sort that stays one. -/
example : isProp (E := Option Level) ⟨fun _ => some none, fun _ => some (some .zero), id⟩ (some .zero) =
    some true := rfl
example : isProp (E := Option Level) ⟨fun _ => some (some (.param 0)), some, id⟩ none = some false := rfl
example : isProp (E := Option Level) ⟨fun _ => some none, some, id⟩ none = none := rfl

end Formalization.Kernel.IsProp
