/-
Universe instantiation in the Lean 4 kernel (src/kernel/level.cpp at 470d5ce), with the
substitution lemma. Every use of a universe-polymorphic constant goes through it: `infer_constant`
checks the level count and returns `instantiate_type_lparams`, which rewrites every `Sort` and
every constant's level list with `instantiate(l, ps, ls)` (instantiate.cpp).

    level instantiate(level const & l, names const & ps, levels const & ls) {
        lean_assert(length(ps) == length(ls));
        return replace(l, [=](level const & l) {
                if (!has_param(l)) return some_level(l);
                else if (is_param(l)) { first `head(ps) == id` along ps and ls together,
                                        else some_level(l) }
                else return none_level();       // recurse; rebuild with update_succ/update_max
            });
    }

`update_max` returns the old node when both children are pointer-equal (`is_eqp`) to the new
ones, and otherwise rebuilds it with the smart constructors `mk_max` or `mk_imax`, which can
simplify. So the result is not the naive substitution: `max u u` with `u := v` gives `v`.

The mirror takes the two things it cannot see as oracles: the cached `has_param` flag and pointer
equality. `instantiate hp eqp` is correct for every flag that is never false on a level with a
parameter (`HpSound`) and every `eqp` that only says true on equal levels (`EqpSound`); the
kernel's flag and pointer equality are both of that kind. The theorems:

* `eval_instantiate`: `eval σ (instantiate hp eqp ps ls l) = eval (substAssign σ ps ls) l`, with no
  condition on `ps` and `ls`. `substAssign` reads the C++ lookup exactly: the first occurrence of
  a name wins, and the walk stops at the end of the shorter list.
* `substAssign_of_mem_zip`, `substAssign_of_not_mem`, `exists_mem_zip`: under the two conditions
  the kernel enforces before instantiating (no duplicate parameter, `check_duplicated_univ_params`
  in environment.cpp; equal lengths, `infer_constant`), `substAssign` is the update of `σ` at each
  `ps[i]` by `ls[i]`. Without them it is not: see the examples at the end.
* `instantiateK` fixes the oracles to the pointer behaviour of the C++ (a child is unchanged iff
  no parameter in it was replaced) for the differential test (tests/LevelInstDiff.lean), and has
  the same lemma (`eval_instantiateK`).
* Instantiation preserves the kernel's level judgments: `normalizesToZero_instantiate`,
  `isNotZero_instantiate`, `isGeq_instantiate`, `isEquivalentK_instantiate`. A Prop stays a Prop,
  and an `is_geq` or `is_equivalent` answer on a polymorphic declaration holds for every instance.

Scope. As in Level.lean: no metavariables, parameter names are `Nat`. What is proved is the
mirror; its faithfulness rests on reading the receipted source and on tests/LevelInstDiff.lean.

Crux record (CONTRACT.md). Hard step: the smart constructors, which change the shape of the
result, so the substitution lemma cannot be read off the syntax. Disposition: proved, by reusing
`eval_mkMax2` and `eval_mkImax` (LevelGeq.lean). Second hard step: the shortcuts on `has_param`
and pointer equality. Disposition: pre-empted by choice of object; both are oracles constrained
only by soundness, so the lemma covers every pointer behaviour.
-/
import Formalization.Kernel.LevelNormalize

namespace Formalization.Kernel.LevelInst

open Formalization.Kernel.Level (Level eval normalizesToZero normalizesToZero_iff isNotZero
  isNotZero_iff)
open Formalization.Kernel.LevelGeq (mkMax2 mkImax eval_mkMax2 eval_mkImax isGeq SortSpec
  isGeq_sound)
open Formalization.Kernel.LevelNormalize (isEquivalentK isEquivalentK_sound)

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

/-! ## The substitution lemma -/

theorem eval_of_hasParam_false (σ τ : Nat → Nat) :
    ∀ l, hasParam l = false → eval σ l = eval τ l
  | .zero, _ => rfl
  | .param _, h => by simp [hasParam] at h
  | .succ a, h => by
      simp only [hasParam] at h
      simp only [eval, eval_of_hasParam_false σ τ a h]
  | .max a b, h => by
      simp only [hasParam, Bool.or_eq_false_iff] at h
      simp only [eval, eval_of_hasParam_false σ τ a h.1,
        eval_of_hasParam_false σ τ b h.2]
  | .imax a b, h => by
      simp only [hasParam, Bool.or_eq_false_iff] at h
      simp only [eval, eval_of_hasParam_false σ τ a h.1,
        eval_of_hasParam_false σ τ b h.2]

theorem hp_false {hp : Level → Bool} (hs : HpSound hp) {l : Level} (h : hp l = false) :
    hasParam l = false := by
  cases hl : hasParam l
  · rfl
  · rw [hs l hl] at h; exact Bool.noConfusion h

theorem eval_imax (σ : Nat → Nat) (a b : Level) :
    eval σ (.imax a b) = Formalization.Kernel.LevelGeq.imaxN (eval σ a) (eval σ b) := rfl

theorem eval_lookup (σ : Nat → Nat) (ps : List Nat) (ls : List Level) (n : Nat) :
    eval σ ((lookup n ps ls).getD (.param n)) = substAssign σ ps ls n := by
  unfold substAssign
  cases lookup n ps ls <;> rfl

/-- The substitution lemma: instantiating and then evaluating is evaluating under the substituted
assignment. No condition on `ps` and `ls`. -/
theorem eval_instantiate {hp : Level → Bool} {eqp : Level → Level → Bool} (hs : HpSound hp)
    (he : EqpSound eqp) (σ : Nat → Nat) (ps : List Nat) (ls : List Level) :
    ∀ l, eval σ (instantiate hp eqp ps ls l) = eval (substAssign σ ps ls) l
  | .zero => rfl
  | .param n => by
      simp only [instantiate]
      split
      · exact eval_lookup σ ps ls n
      · rename_i h
        have := hp_false hs (Bool.of_not_eq_true h)
        simp [hasParam] at this
  | .succ a => by
      have ih := eval_instantiate hs he σ ps ls a
      simp only [instantiate]
      split
      · split
        · rename_i h
          have e := he _ _ h
          simp only [eval]; rw [← ih, ← e]
        · simp only [eval, ih]
      · rename_i h
        exact eval_of_hasParam_false _ _ _ (hp_false hs (Bool.of_not_eq_true h))
  | .max a b => by
      have iha := eval_instantiate hs he σ ps ls a
      have ihb := eval_instantiate hs he σ ps ls b
      simp only [instantiate]
      split
      · split
        · rename_i h
          simp only [Bool.and_eq_true] at h
          have e1 := he _ _ h.1
          have e2 := he _ _ h.2
          simp only [eval]; rw [← iha, ← ihb, ← e1, ← e2]
        · rw [eval_mkMax2, iha, ihb]; rfl
      · rename_i h
        exact eval_of_hasParam_false _ _ _ (hp_false hs (Bool.of_not_eq_true h))
  | .imax a b => by
      have iha := eval_instantiate hs he σ ps ls a
      have ihb := eval_instantiate hs he σ ps ls b
      simp only [instantiate]
      split
      · split
        · rename_i h
          simp only [Bool.and_eq_true] at h
          have e1 := he _ _ h.1
          have e2 := he _ _ h.2
          simp only [eval]; rw [← iha, ← ihb, ← e1, ← e2]
        · rw [eval_mkImax, iha, ihb]; rfl
      · rename_i h
        exact eval_of_hasParam_false _ _ _ (hp_false hs (Bool.of_not_eq_true h))

theorem eval_instT (σ : Nat → Nat) (ps : List Nat) (ls : List Level) :
    ∀ l, eval σ ((instT ps ls l).getD l) = eval (substAssign σ ps ls) l
  | .zero => rfl
  | .param n => eval_lookup σ ps ls n
  | .succ a => by
      have ih := eval_instT σ ps ls a
      simp only [instT]
      cases h : instT ps ls a with
      | none =>
        rw [h] at ih; simp only [Option.getD_none] at ih
        simp only [Option.map_none, Option.getD_none, eval, ih]
      | some a' => rw [h] at ih; simp only [Option.map_some, Option.getD_some, eval]; rw [← ih]; rfl
  | .max a b => by
      have iha := eval_instT σ ps ls a
      have ihb := eval_instT σ ps ls b
      simp only [instT]
      split
      · rename_i ha hb
        rw [ha] at iha; rw [hb] at ihb
        simp only [Option.getD_none] at iha ihb
        simp only [Option.getD_none, eval, iha, ihb]
      · simp only [Option.getD_some, eval_mkMax2, iha, ihb]; rfl
  | .imax a b => by
      have iha := eval_instT σ ps ls a
      have ihb := eval_instT σ ps ls b
      simp only [instT]
      split
      · rename_i ha hb
        rw [ha] at iha; rw [hb] at ihb
        simp only [Option.getD_none] at iha ihb
        simp only [Option.getD_none, eval, iha, ihb]
      · simp only [Option.getD_some, eval_mkImax, iha, ihb]; rfl

/-- The substitution lemma for the kernel's pointer behaviour. -/
theorem eval_instantiateK (σ : Nat → Nat) (ps : List Nat) (ls : List Level) (l : Level) :
    eval σ (instantiateK ps ls l) = eval (substAssign σ ps ls) l :=
  eval_instT σ ps ls l

/-- A level without parameters comes back as the same object, so the `has_param` shortcut does
not change the result of `instantiateK`. -/
theorem instT_of_hasParam_false (ps : List Nat) (ls : List Level) :
    ∀ l, hasParam l = false → instT ps ls l = none
  | .zero, _ => rfl
  | .param _, h => by simp [hasParam] at h
  | .succ a, h => by
      simp only [hasParam] at h
      simp only [instT, instT_of_hasParam_false ps ls a h, Option.map_none]
  | .max a b, h => by
      simp only [hasParam, Bool.or_eq_false_iff] at h
      simp only [instT, instT_of_hasParam_false ps ls a h.1, instT_of_hasParam_false ps ls b h.2]
  | .imax a b, h => by
      simp only [hasParam, Bool.or_eq_false_iff] at h
      simp only [instT, instT_of_hasParam_false ps ls a h.1, instT_of_hasParam_false ps ls b h.2]

/-! ## What `substAssign` is, under the kernel's side conditions -/

theorem lookup_of_not_mem {n : Nat} : ∀ {ps : List Nat} (ls : List Level), n ∉ ps →
    lookup n ps ls = none
  | [], _, _ => rfl
  | _ :: _, [], _ => rfl
  | p :: ps, v :: ls, h => by
      simp only [List.mem_cons, not_or] at h
      have hp : (p == n) = false := by simp only [beq_eq_false_iff_ne]; exact fun e => h.1 e.symm
      simp only [lookup, hp, Bool.false_eq_true, ↓reduceIte]
      exact lookup_of_not_mem ls h.2

/-- A name outside `ps` keeps its value. -/
theorem substAssign_of_not_mem (σ : Nat → Nat) {ps : List Nat} (ls : List Level) {n : Nat}
    (h : n ∉ ps) : substAssign σ ps ls n = σ n := by
  simp only [substAssign, lookup_of_not_mem ls h]

theorem lookup_of_mem_zip {p : Nat} {v : Level} : ∀ {ps : List Nat} {ls : List Level},
    ps.Nodup → (p, v) ∈ ps.zip ls → lookup p ps ls = some v
  | [], _, _, h => by simp at h
  | _ :: _, [], _, h => by simp at h
  | q :: ps, w :: ls, hnd, h => by
      rw [List.nodup_cons] at hnd
      simp only [List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at h
      rcases h with ⟨hq, hw⟩ | h
      · subst hq; subst hw; simp [lookup]
      · have hpq : (q == p) = false := by
          simp only [beq_eq_false_iff_ne]
          intro e; subst e; exact hnd.1 (List.of_mem_zip h).1
        simp only [lookup, hpq, Bool.false_eq_true, ↓reduceIte]
        exact lookup_of_mem_zip hnd.2 h

/-- With no duplicate parameter, each name in `ps` takes the value of the level paired with it. -/
theorem substAssign_of_mem_zip (σ : Nat → Nat) {ps : List Nat} {ls : List Level} {p : Nat}
    {v : Level} (hnd : ps.Nodup) (h : (p, v) ∈ ps.zip ls) : substAssign σ ps ls p = eval σ v := by
  simp only [substAssign, lookup_of_mem_zip hnd h]

/-- With equal lengths, every name in `ps` is paired with a level. -/
theorem exists_mem_zip {p : Nat} : ∀ {ps : List Nat} {ls : List Level},
    ps.length = ls.length → p ∈ ps → ∃ v, (p, v) ∈ ps.zip ls
  | [], _, _, h => by simp at h
  | _ :: _, [], hl, _ => by simp at hl
  | q :: ps, w :: ls, hl, h => by
      simp only [List.length_cons, Nat.succ.injEq] at hl
      simp only [List.mem_cons] at h
      rcases h with h | h
      · subst h; exact ⟨w, by simp⟩
      · obtain ⟨v, hv⟩ := exists_mem_zip hl h
        exact ⟨v, by simp only [List.zip_cons_cons, List.mem_cons]; exact Or.inr hv⟩

/-! ## Instantiation preserves the kernel's level judgments -/

section
variable {hp : Level → Bool} {eqp : Level → Level → Bool}

/-- A level that is zero under every assignment stays so under every instantiation: a Prop
stays a Prop. -/
theorem normalizesToZero_instantiate (hs : HpSound hp) (he : EqpSound eqp) (ps : List Nat)
    (ls : List Level) {l : Level} (h : normalizesToZero l = true) :
    normalizesToZero (instantiate hp eqp ps ls l) = true := by
  rw [normalizesToZero_iff] at h ⊢
  intro σ; rw [eval_instantiate hs he]; exact h _

theorem isNotZero_instantiate (hs : HpSound hp) (he : EqpSound eqp) (ps : List Nat)
    (ls : List Level) {l : Level} (h : isNotZero l = true) :
    isNotZero (instantiate hp eqp ps ls l) = true := by
  rw [isNotZero_iff] at h ⊢
  intro σ; rw [eval_instantiate hs he]; exact h _

/-- An `is_geq` answer on uninstantiated levels holds for every instance. -/
theorem isGeq_instantiate (hs : HpSound hp) (he : EqpSound eqp) {sort : List Level → List Level}
    (hsort : SortSpec sort) (n : Nat) (ps : List Nat) (ls : List Level) {l1 l2 : Level}
    (h : isGeq sort n l1 l2 = true) (σ : Nat → Nat) :
    eval σ (instantiate hp eqp ps ls l2) ≤ eval σ (instantiate hp eqp ps ls l1) := by
  rw [eval_instantiate hs he, eval_instantiate hs he]
  exact isGeq_sound hsort n h _

/-- An `is_equivalent` answer on uninstantiated levels holds for every instance. -/
theorem isEquivalentK_instantiate (hs : HpSound hp) (he : EqpSound eqp) (ps : List Nat)
    (ls : List Level) {l1 l2 : Level} (h : isEquivalentK l1 l2 = true) (σ : Nat → Nat) :
    eval σ (instantiate hp eqp ps ls l1) = eval σ (instantiate hp eqp ps ls l2) := by
  rw [eval_instantiate hs he, eval_instantiate hs he]
  exact isEquivalentK_sound h _

end

/-! Non-degeneracy (CONTRACT.md, Statement fidelity). The oracles are satisfiable: the exact flag
and structural equality are sound. The smart constructors change the shape (`max u u` with
`u := v` gives `v`), the `has_param` shortcut keeps a parameter-free `max 1 2` unsimplified, and
the first occurrence of a name wins. The side conditions of `substAssign_of_mem_zip` and
`exists_mem_zip` are needed: with `ps = [0, 0]` the pair `(0, 1)` is in the zip but `0` takes the
value 0, and with `ls` shorter than `ps` a name in `ps` is not substituted. -/

theorem hasParam_sound : HpSound hasParam := fun _ h => h

theorem beq_sound : EqpSound (fun a b => a == b) := fun _ _ h => by simpa using h

example : instantiateK [0] [.param 1] (.max (.param 0) (.param 0)) = .param 1 := rfl
example : instantiate hasParam (fun a b => a == b) [0] [.param 1] (.max (.param 0) (.param 0)) =
    .param 1 := rfl
example : instantiateK [0] [.param 1]
    (.max (.succ .zero) (.succ (.succ .zero))) = .max (.succ .zero) (.succ (.succ .zero)) := rfl
example : instantiateK [0] [.succ .zero] (.imax (.param 1) (.param 0)) =
    .max (.param 1) (.succ .zero) := rfl
example : instantiateK [0, 0] [.zero, .succ .zero] (.param 0) = .zero := rfl
example : ((0 : Nat), (Level.succ .zero)) ∈ [0, 0].zip [Level.zero, .succ .zero] := by decide
example : substAssign (fun _ => 5) [0, 0] [.zero, .succ .zero] 0 = 0 := rfl
example : substAssign (fun _ => 5) [0] [] 0 = 5 := rfl

end Formalization.Kernel.LevelInst
