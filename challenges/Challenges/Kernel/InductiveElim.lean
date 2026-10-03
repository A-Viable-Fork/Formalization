/-
Challenge for Formalization/Kernel/InductiveElim.lean (the universe gates of inductive.cpp at
470d5ce: `elim_only_at_universe_zero`, `init_K_target`, the field-universe test in
`check_constructors`; drafted for TB-K-INDELIM under TB-K-INDUCTIVE).

Written by hand. The claims: the large-elimination gate answers false exactly on its documented
criterion, stated with "for every assignment" quantifiers (`elimOnlyAtZero_eq_false_iff`,
pointwise `largeElim_at`); the K gate answers true exactly on nullary single-constructor
predicates (`kTarget_iff`), which all eliminate into every universe (`kTarget_largeElim`); the
field-universe test is sound against level evaluation (`fieldLevelOk_sound`). The `Shape` and the
criteria are written out in full. No definition holes.
-/
import Challenges.Kernel.LevelGeq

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

theorem elimOnlyAtZero_eq_false_iff (s : Shape) : elimOnlyAtZero s = false ↔ LargeElim s := sorry

theorem largeElim_at {s : Shape} (h : elimOnlyAtZero s = false) (σ : Nat → Nat)
    (hσ : eval σ s.resultLevel = 0) :
    s.ntypes ≤ 1 ∧ (s.ctors = [] ∨ ∃ c, s.ctors = [c] ∧
      ∀ f ∈ c.fields, eval σ f.level = 0 ∨ f.inResult = true) := sorry

theorem kTarget_iff (s : Shape) : kTarget s = true ↔ KTarget s := sorry

theorem kTarget_largeElim {s : Shape} (h : kTarget s = true) : elimOnlyAtZero s = false := sorry

theorem fieldLevelOk_sound {sort : List Level → List Level} (hs : SortSpec sort) {fuel : Nat}
    {r l : Level} (h : fieldLevelOk sort fuel r l = true) :
    (∀ σ, eval σ l ≤ eval σ r) ∨ ∀ σ, eval σ r = 0 := sorry

end Formalization.Kernel.InductiveElim
