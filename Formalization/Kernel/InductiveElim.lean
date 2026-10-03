/-
Floor IND-ELIM, closed: the universe gates of inductive.cpp, decided exactly
(src/kernel/inductive.cpp at 470d5ce, sha256 ad549d9a…c7d6; the receipted excerpt is K062/K063's
source, the functions mirrored here are `elim_only_at_universe_zero`, `init_K_target` and the
field-universe test in `check_constructors`).

Three decisions in inductive.cpp read only universe levels and a little shape:

* `elim_only_at_universe_zero`: may the recursor of an inductive predicate eliminate into every
  universe (large elimination), or only into Prop? Getting this wrong lets a proof carry data: with
  large elimination for `Or`, `Or.rec` could map `Or.inl trivial` and `Or.inr trivial` to `true` and
  `false`, and proof irrelevance identifies the two proofs, so `true = false`.
* `init_K_target`: may the recursor reduce by K (treat any proof of the major premise as the
  constructor)? K-like reduction on a predicate with a field would invent a constructor
  application with fields it does not have.
* the field-universe test: a constructor field may live in a universe at most the inductive's
  (`is_geq`), unless the inductive is a predicate (`normalizes_to_zero`). Without it,
  `inductive T : Type | mk : Type → T` embeds Type in Type (Girard).

Each is mirrored over a `Shape`: the levels and occurrence facts the C++ computes with
`infer_type`, `ensure_type` and `whnf` before it decides. Proved here: each mirror decides exactly
the criterion stated in the C++ comments, against the level semantics of
Formalization/Kernel/Level.lean (`eval`).

Scope and honesty. What is proved is that the decision matches its documented criterion. That the
criterion is the right one (singleton elimination is consistent with proof irrelevance; K is
sound for nullary predicates; the universe bound blocks Girard) is metatheory: it is cited to
the theory behind Lean's inductive types (TRUSTED-BASE.md, receipt K022: "implementation
mistakes, not gaps in the theory"), not proved; stating it needs a typing judgment for inductive
declarations, which neither this repository nor lean4lean (`VInductDecl.WF` is `sorry` at
8223d22) has. The `Shape` is filled by type inference; its faithfulness is the type checker's
(TB-K-DEFEQ, TB-K-PROP), not this file's.

Crux record (CONTRACT.md). Hard step: the `Sort u` case, where a level is neither always nor never
zero, so neither `is_not_zero` nor `normalizes_to_zero` settles it. Disposition: pre-empted by
choice of object. Stating the criterion with "for every assignment" quantifiers makes the two
exactness theorems of TB-K-LEVEL (`isNotZero_iff`, `normalizesToZero_iff`) carry it entirely; the
field-universe test uses `isGeq_sound` (TB-K-LEVELGEQ).

Status: no sorry. Written in the blueprint (reports/2026-10-03-inductive-blueprint.md) and moved
to the closed library with only its namespace changed (reports/2026-10-03-expr-data.md).
-/
import Formalization.Kernel.Level
import Formalization.Kernel.LevelGeq

namespace Formalization.Kernel.InductiveElim

open Formalization.Kernel.Level (Level eval normalizesToZero isNotZero normalizesToZero_iff
  isNotZero_iff)
open Formalization.Kernel.LevelGeq (isGeq SortSpec isGeq_sound)

/-- A non-parameter field of a constructor, as `elim_only_at_universe_zero` sees it after
instantiating every binder with a fresh free variable: `level` is `sort_level` of `ensure_type`
of the binder domain, `inResult` is whether the field's free variable is one of the arguments of
the constructor's result type (`std::find(result_args, arg)`). -/
structure Field where
  level : Level
  inResult : Bool
  deriving Repr, DecidableEq

/-- A constructor: its non-parameter fields, in order. -/
structure Ctor where
  fields : List Field
  deriving Repr, DecidableEq

/-- What the three decisions read: `m_result_level`, `m_ind_types.size()`, and the constructors
of `m_ind_types[0]`. -/
structure Shape where
  resultLevel : Level
  ntypes : Nat
  ctors : List Ctor
  deriving Repr, DecidableEq

/-- A field that blocks large elimination: not in Prop under every assignment, and not among the
result's arguments (`to_check` in the C++). -/
def blocks (f : Field) : Bool := !normalizesToZero f.level && !f.inResult

/-- Mirror of `elim_only_at_universe_zero`. `m_is_not_zero` is `is_not_zero(m_result_level)`. -/
def elimOnlyAtZero (s : Shape) : Bool :=
  if isNotZero s.resultLevel then false
  else if 1 < s.ntypes then true
  else match s.ctors with
    | [] => false
    | [c] => c.fields.any blocks
    | _ :: _ :: _ => true

/-- Mirror of `init_K_target`: one type, a predicate, one constructor, no fields. -/
def kTarget (s : Shape) : Bool :=
  s.ntypes == 1 && normalizesToZero s.resultLevel &&
    match s.ctors with
    | [c] => c.fields.isEmpty
    | _ => false

/-- Mirror of the field-universe test in `check_constructors`:
`is_geq(m_result_level, sort_level(s)) || normalizes_to_zero(m_result_level)`. -/
def fieldLevelOk (sort : List Level → List Level) (fuel : Nat) (result field : Level) : Bool :=
  isGeq sort fuel result field || normalizesToZero result

/-! ## The criteria, as the comments in inductive.cpp state them -/

/-- Large elimination is allowed when the type is never a proposition, or it is a single
predicate with no constructor, or with one constructor each of whose fields is a proof or
occurs in the result type (the comment: "this information is not a *secret*"). -/
def LargeElim (s : Shape) : Prop :=
  (∀ σ, eval σ s.resultLevel ≠ 0) ∨
  (s.ntypes ≤ 1 ∧ (s.ctors = [] ∨ ∃ c, s.ctors = [c] ∧
    ∀ f ∈ c.fields, (∀ σ, eval σ f.level = 0) ∨ f.inResult = true))

/-- K-like reduction is allowed for a single predicate whose single constructor has no fields. -/
def KTarget (s : Shape) : Prop :=
  s.ntypes = 1 ∧ (∀ σ, eval σ s.resultLevel = 0) ∧ ∃ c, s.ctors = [c] ∧ c.fields = []

/-! ## Exactness -/

theorem blocks_eq_false (f : Field) :
    blocks f = false ↔ (∀ σ, eval σ f.level = 0) ∨ f.inResult = true := by
  rw [← normalizesToZero_iff]
  unfold blocks
  cases normalizesToZero f.level <;> cases f.inResult <;> simp

theorem any_blocks_eq_false (fs : List Field) :
    fs.any blocks = false ↔ ∀ f ∈ fs, (∀ σ, eval σ f.level = 0) ∨ f.inResult = true := by
  simp only [List.any_eq_false, Bool.not_eq_true]
  exact ⟨fun h f hf => (blocks_eq_false f).1 (h f hf), fun h f hf => (blocks_eq_false f).2 (h f hf)⟩

/-- `elim_only_at_universe_zero` answers false (large elimination) exactly on the criterion. -/
theorem elimOnlyAtZero_eq_false_iff (s : Shape) : elimOnlyAtZero s = false ↔ LargeElim s := by
  unfold elimOnlyAtZero LargeElim
  by_cases hz : isNotZero s.resultLevel = true
  · simp only [hz, ite_true, true_iff]
    exact Or.inl ((isNotZero_iff _).1 hz)
  · have hnz : ¬ ∀ σ, eval σ s.resultLevel ≠ 0 := fun h => hz ((isNotZero_iff _).2 h)
    simp only [hz, Bool.false_eq_true, ite_false]
    by_cases hn : 1 < s.ntypes
    · simp only [hn, ite_true, Bool.true_eq_false, false_iff, not_or]
      exact ⟨hnz, fun h => absurd h.1 (Nat.not_le_of_gt hn)⟩
    · have hle : s.ntypes ≤ 1 := Nat.le_of_not_gt hn
      simp only [hn, ite_false]
      constructor
      · intro h
        refine Or.inr ⟨hle, ?_⟩
        match hc : s.ctors, h with
        | [], _ => exact Or.inl rfl
        | [c], h => exact Or.inr ⟨c, rfl, (any_blocks_eq_false _).1 h⟩
        | _ :: _ :: _, h => exact absurd h (by simp)
      · intro h
        rcases h with h | ⟨_, h⟩
        · exact absurd h hnz
        · rcases h with h | ⟨c, hc, hf⟩
          · simp [h]
          · simp only [hc]; exact (any_blocks_eq_false _).2 hf

/-- Pointwise reading: where the type is a proposition and large elimination was granted, it
is a single predicate whose fields are proofs or are determined by the result type. -/
theorem largeElim_at {s : Shape} (h : elimOnlyAtZero s = false) (σ : Nat → Nat)
    (hσ : eval σ s.resultLevel = 0) :
    s.ntypes ≤ 1 ∧ (s.ctors = [] ∨ ∃ c, s.ctors = [c] ∧
      ∀ f ∈ c.fields, eval σ f.level = 0 ∨ f.inResult = true) := by
  rcases (elimOnlyAtZero_eq_false_iff s).1 h with h | ⟨hn, h⟩
  · exact absurd hσ (h σ)
  · refine ⟨hn, ?_⟩
    rcases h with h | ⟨c, hc, hf⟩
    · exact Or.inl h
    · exact Or.inr ⟨c, hc, fun f hm => (hf f hm).imp (fun h => h σ) id⟩

/-- `init_K_target` answers true exactly on the criterion. -/
theorem kTarget_iff (s : Shape) : kTarget s = true ↔ KTarget s := by
  unfold kTarget KTarget
  rw [← normalizesToZero_iff]
  simp only [Bool.and_eq_true, beq_iff_eq]
  constructor
  · intro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨h1, h2, ?_⟩
    match hc : s.ctors, h3 with
    | [c], h3 => exact ⟨c, rfl, List.isEmpty_iff.1 h3⟩
  · intro ⟨h1, h2, c, hc, hf⟩
    refine ⟨⟨h1, h2⟩, ?_⟩
    simp [hc, hf]

/-- Every K target eliminates into every universe (as `Eq` does). -/
theorem kTarget_largeElim {s : Shape} (h : kTarget s = true) : elimOnlyAtZero s = false := by
  obtain ⟨h1, h2, c, hc, hf⟩ := (kTarget_iff s).1 h
  refine (elimOnlyAtZero_eq_false_iff s).2 (Or.inr ⟨Nat.le_of_eq h1, Or.inr ⟨c, hc, ?_⟩⟩)
  intro f hm
  rw [hf] at hm
  exact absurd hm (List.not_mem_nil)

/-- The field-universe test is sound: an accepted field lives at most in the inductive's universe
under every assignment, or the inductive is a predicate under every assignment. -/
theorem fieldLevelOk_sound {sort : List Level → List Level} (hs : SortSpec sort) {fuel : Nat}
    {r l : Level} (h : fieldLevelOk sort fuel r l = true) :
    (∀ σ, eval σ l ≤ eval σ r) ∨ ∀ σ, eval σ r = 0 := by
  unfold fieldLevelOk at h
  rcases Bool.or_eq_true_iff.1 h with h | h
  · exact Or.inl (isGeq_sound hs fuel h)
  · exact Or.inr ((normalizesToZero_iff r).1 h)

/-! ## Non-degeneracy: the criteria are met and missed by the shapes of familiar types -/

section Examples


private def u : Level := .param 0
private def one : Level := .succ .zero

/-- `Eq : α → α → Prop`, `refl` has no fields: a K target, and eliminates large. -/
example : kTarget ⟨.zero, 1, [⟨[]⟩]⟩ = true := by decide
example : elimOnlyAtZero ⟨.zero, 1, [⟨[]⟩]⟩ = false := by decide

/-- `Or`: two constructors, so small elimination only. -/
example : elimOnlyAtZero ⟨.zero, 1, [⟨[⟨.zero, false⟩]⟩, ⟨[⟨.zero, false⟩]⟩]⟩ = true := by decide

/-- `And`: one constructor, both fields proofs: large elimination. -/
example : elimOnlyAtZero ⟨.zero, 1, [⟨[⟨.zero, false⟩, ⟨.zero, false⟩]⟩]⟩ = false := by decide

/-- `Exists`: the witness lives in `Sort u` and is not in the result: small elimination. -/
example : elimOnlyAtZero ⟨.zero, 1, [⟨[⟨u, false⟩, ⟨.zero, false⟩]⟩]⟩ = true := by decide

/-- `Acc`-like: the non-proof field `x` occurs in the result type: large elimination. -/
example : elimOnlyAtZero ⟨.zero, 1, [⟨[⟨u, true⟩, ⟨.zero, false⟩]⟩]⟩ = false := by decide

/-- A `Sort u` type with two constructors may be Prop at `u = 0`: small elimination. -/
example : elimOnlyAtZero ⟨u, 1, [⟨[]⟩, ⟨[]⟩]⟩ = true := by decide

/-- A predicate at `Sort (imax 1 0)`, Prop only up to normalization (#14613, #14615): it is a
predicate for both gates, so a `Type`-valued field is admitted and K applies when nullary. -/
example : normalizesToZero (.imax one .zero) = true := by decide
example : kTarget ⟨.imax one .zero, 1, [⟨[]⟩]⟩ = true := by decide

end Examples

end Formalization.Kernel.InductiveElim
