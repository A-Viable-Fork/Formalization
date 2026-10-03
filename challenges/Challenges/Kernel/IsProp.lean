/-
Challenge for Formalization/Kernel/IsProp.lean (draft node for `is_prop`).

Written by hand: the mirror of `is_prop` and `ensure_sort` (src/kernel/type_checker.cpp at
470d5ce) over an abstract oracle for inference, `whnf` and the sort test, the two 2026 bug shapes,
and the claims. All definitions are compared in full by comparator, none is a hole (see
Challenges/Kernel/Level.lean).
-/
import Challenges.Kernel.LevelNormalize

namespace Formalization.Kernel.IsProp

open Formalization.Kernel.Level (Level eval normalizesToZero)
open Formalization.Kernel.LevelNormalize (isEquivalentK)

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

/-! The claims. -/

theorem ensureSort_eq_some_iff (O : Oracle E) (t : E) (l : Level) :
    ensureSort O t = some l ↔
      O.sortLevel t = some l ∨ (O.sortLevel t = none ∧ ∃ t', O.whnf t = some t' ∧ O.sortLevel t' = some l) :=
  sorry

theorem isProp_eq_some_iff (O : Oracle E) (e : E) (b : Bool) :
    isProp O e = some b ↔
      ∃ t l, O.infer e = some t ∧ ensureSort O t = some l ∧ normalizesToZero l = b := sorry

theorem isProp_true_iff {O : Oracle E} {e t : E} {l : Level} (ht : O.infer e = some t)
    (hl : ensureSort O t = some l) : isProp O e = some true ↔ ∀ σ, eval σ l = 0 := sorry

theorem isProp_false_iff {O : Oracle E} {e t : E} {l : Level} (ht : O.infer e = some t)
    (hl : ensureSort O t = some l) : isProp O e = some false ↔ ∃ σ, eval σ l ≠ 0 := sorry

theorem isProp_none_of_not_sort {O : Oracle E} {e t : E} (ht : O.infer e = some t)
    (h1 : O.sortLevel t = none) (h2 : ∀ t', O.whnf t = some t' → O.sortLevel t' = none) :
    isProp O e = none := sorry

theorem normalizesToZero_congr {l l' : Level} (h : ∀ σ, eval σ l = eval σ l') :
    normalizesToZero l = normalizesToZero l' := sorry

theorem isProp_congr_equiv {l l' : Level} (h : isEquivalentK l l' = true) :
    normalizesToZero l = normalizesToZero l' := sorry

theorem bug14613_shape :
    ∃ (O : Oracle Level) (e : Level), isProp O e = some true ∧ isPropSyntactic O e = some false :=
  sorry

theorem bug14807_shape :
    ∃ (O : Oracle (Option Level)) (e : Option Level),
      isProp O e = some true ∧ isPropNoSort O e = some false := sorry

end Formalization.Kernel.IsProp
