/-
Challenge for Formalization/Kernel/LevelInst.lean (draft node for universe instantiation).

Written by hand: the mirror of `instantiate` (src/kernel/level.cpp at 470d5ce) with its
`has_param` and pointer-equality oracles, the kernel instance `instantiateK`, the substituted
assignment, and the claims. All definitions are compared in full by comparator, none is a hole
(see Challenges/Kernel/Level.lean).
-/
import Challenges.Kernel.LevelNormalize

namespace Formalization.Kernel.LevelInst

open Formalization.Kernel.Level (Level eval normalizesToZero isNotZero)
open Formalization.Kernel.LevelGeq (mkMax2 mkImax isGeq SortSpec)
open Formalization.Kernel.LevelNormalize (isEquivalentK)

/-- `has_param`: the level mentions a parameter (the exact value of the cached flag). -/
def hasParam : Level → Bool
  | .zero => false
  | .succ l => hasParam l
  | .max a b => hasParam a || hasParam b
  | .imax a b => hasParam a || hasParam b
  | .param _ => true

/-- The lookup loop of `instantiate`: walk `ps` and `ls` together, stop at the end of either, and
return the level paired with the first occurrence of `n`. -/
def lookup (n : Nat) : List Nat → List Level → Option Level
  | p :: ps, v :: ls => if p == n then some v else lookup n ps ls
  | _, _ => none

/-- `instantiate(l, ps, ls)`, given the `has_param` flag `hp` and pointer equality `eqp`. -/
def instantiate (hp : Level → Bool) (eqp : Level → Level → Bool) (ps : List Nat)
    (ls : List Level) : Level → Level
  | .zero => .zero
  | .param n => if hp (.param n) then (lookup n ps ls).getD (.param n) else .param n
  | .succ a =>
    if hp (.succ a) then
      let a' := instantiate hp eqp ps ls a
      if eqp a a' then .succ a else .succ a'
    else .succ a
  | .max a b =>
    if hp (.max a b) then
      let a' := instantiate hp eqp ps ls a
      let b' := instantiate hp eqp ps ls b
      if eqp a a' && eqp b b' then .max a b else mkMax2 a' b'
    else .max a b
  | .imax a b =>
    if hp (.imax a b) then
      let a' := instantiate hp eqp ps ls a
      let b' := instantiate hp eqp ps ls b
      if eqp a a' && eqp b b' then .imax a b else mkImax a' b'
    else .imax a b

/-- The flag is never false on a level that mentions a parameter. -/
def HpSound (hp : Level → Bool) : Prop := ∀ l, hasParam l = true → hp l = true

/-- Pointer equality implies structural equality. -/
def EqpSound (eqp : Level → Level → Bool) : Prop := ∀ a b, eqp a b = true → a = b

/-- The assignment `instantiate` substitutes: `σ`, overridden by the value of the first level
paired with each name in `ps`. -/
def substAssign (σ : Nat → Nat) (ps : List Nat) (ls : List Level) (n : Nat) : Nat :=
  match lookup n ps ls with
  | some v => eval σ v
  | none => σ n

/-- The C++ with its pointer behaviour: `none` means the same object comes back. A replaced
parameter is a new object, and a node is rebuilt exactly when a child changed. -/
def instT (ps : List Nat) (ls : List Level) : Level → Option Level
  | .zero => none
  | .param n => lookup n ps ls
  | .succ a => (instT ps ls a).map .succ
  | .max a b =>
    match instT ps ls a, instT ps ls b with
    | none, none => none
    | ra, rb => some (mkMax2 (ra.getD a) (rb.getD b))
  | .imax a b =>
    match instT ps ls a, instT ps ls b with
    | none, none => none
    | ra, rb => some (mkImax (ra.getD a) (rb.getD b))

/-- The kernel's `instantiate`, with `has_param` exact and pointer equality as in `instT`. -/
def instantiateK (ps : List Nat) (ls : List Level) (l : Level) : Level := (instT ps ls l).getD l

/-! The claims. -/

theorem eval_instantiate {hp : Level → Bool} {eqp : Level → Level → Bool} (hs : HpSound hp)
    (he : EqpSound eqp) (σ : Nat → Nat) (ps : List Nat) (ls : List Level) :
    ∀ l, eval σ (instantiate hp eqp ps ls l) = eval (substAssign σ ps ls) l := sorry

theorem eval_instantiateK (σ : Nat → Nat) (ps : List Nat) (ls : List Level) (l : Level) :
    eval σ (instantiateK ps ls l) = eval (substAssign σ ps ls) l := sorry

theorem substAssign_of_not_mem (σ : Nat → Nat) {ps : List Nat} (ls : List Level) {n : Nat}
    (h : n ∉ ps) : substAssign σ ps ls n = σ n := sorry

theorem substAssign_of_mem_zip (σ : Nat → Nat) {ps : List Nat} {ls : List Level} {p : Nat}
    {v : Level} (hnd : ps.Nodup) (h : (p, v) ∈ ps.zip ls) : substAssign σ ps ls p = eval σ v :=
  sorry

theorem exists_mem_zip {p : Nat} : ∀ {ps : List Nat} {ls : List Level},
    ps.length = ls.length → p ∈ ps → ∃ v, (p, v) ∈ ps.zip ls := sorry

section
variable {hp : Level → Bool} {eqp : Level → Level → Bool}

theorem normalizesToZero_instantiate (hs : HpSound hp) (he : EqpSound eqp) (ps : List Nat)
    (ls : List Level) {l : Level} (h : normalizesToZero l = true) :
    normalizesToZero (instantiate hp eqp ps ls l) = true := sorry

theorem isNotZero_instantiate (hs : HpSound hp) (he : EqpSound eqp) (ps : List Nat)
    (ls : List Level) {l : Level} (h : isNotZero l = true) :
    isNotZero (instantiate hp eqp ps ls l) = true := sorry

theorem isGeq_instantiate (hs : HpSound hp) (he : EqpSound eqp) {sort : List Level → List Level}
    (hsort : SortSpec sort) (n : Nat) (ps : List Nat) (ls : List Level) {l1 l2 : Level}
    (h : isGeq sort n l1 l2 = true) (σ : Nat → Nat) :
    eval σ (instantiate hp eqp ps ls l2) ≤ eval σ (instantiate hp eqp ps ls l1) := sorry

theorem isEquivalentK_instantiate (hs : HpSound hp) (he : EqpSound eqp) (ps : List Nat)
    (ls : List Level) {l1 l2 : Level} (h : isEquivalentK l1 l2 = true) (σ : Nat → Nat) :
    eval σ (instantiate hp eqp ps ls l1) = eval σ (instantiate hp eqp ps ls l2) := sorry

end

theorem hasParam_sound : HpSound hasParam := sorry

theorem beq_sound : EqpSound (fun a b => a == b) := sorry

end Formalization.Kernel.LevelInst
