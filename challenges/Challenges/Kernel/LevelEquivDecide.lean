/-
Challenge for Formalization/Kernel/LevelEquivDecide.lean (proposed node for the level-equality
decision procedure; TB-K-LEVELEQ).

Written by hand: the patched `normalize` (a `max` returned by `mk_imax` goes back through the max
case), `is_equivalent` over a given normalizer, the zero-pattern case split, the decision
procedure `decideEq`, their versions with the insertion sort fixed, and the claims. All
definitions are compared in full by comparator, none is a hole (see Challenges/Kernel/Level.lean).
`normalizePatched` is defined by well-founded recursion; its termination proof uses only the
bookkeeping lemmas already given in Challenges/Kernel/LevelGeq.lean.
-/
import Challenges.Kernel.LevelNormalize

namespace Formalization.Kernel.LevelEquivDecide

open Formalization.Kernel.Level (Level eval isNotZero)
open Formalization.Kernel.LevelGeq
open Formalization.Kernel.LevelNormalize (isort)

def maxCore (sort : List Level → List Level) (args : List Level) (k : Nat) : Level :=
  mkMaxList ((dedup (dropExplicit (sort args))).map (mkSuccN · k))

def normalizePatched (sort : List Level → List Level) (l : Level) : Level :=
  match _h : (toOffset l).1 with
  | .imax a b =>
    match mkImax (normalizePatched sort a) (normalizePatched sort b) with
    | m@(.max ..) => maxCore sort (maxArgs m) (toOffset l).2
    | m => mkSuccN m (toOffset l).2
  | .max a b =>
    maxCore sort ((maxArgs (.max a b)).attach.flatMap
      (fun x => maxArgs (normalizePatched sort x.1))) (toOffset l).2
  | _ => l
termination_by sizeOf l
decreasing_by
  all_goals
    have hl := sizeOf_toOffset_fst l
    rw [_h] at hl
  · exact Nat.lt_of_lt_of_le (sz_imax_l _ _) hl
  · exact Nat.lt_of_lt_of_le (sz_imax_r _ _) hl
  · have hx := x.2
    simp only [maxArgs, List.mem_append] at hx
    cases hx with
    | inl hx => exact Nat.lt_of_le_of_lt (sizeOf_mem_maxArgs hx) (Nat.lt_of_lt_of_le (sz_max_l _ _) hl)
    | inr hx => exact Nat.lt_of_le_of_lt (sizeOf_mem_maxArgs hx) (Nat.lt_of_lt_of_le (sz_max_r _ _) hl)

def isEquivalent (nf : Level → Level) (l1 l2 : Level) : Bool := l1 == l2 || nf l1 == nf l2

def imaxFree : Level → Bool
  | .imax .. => false
  | .succ l => imaxFree l
  | .max a b => imaxFree a && imaxFree b
  | _ => true

def imaxNZ : Level → Bool
  | .imax a b => isNotZero b && imaxNZ a && imaxNZ b
  | .succ l => imaxNZ l
  | .max a b => imaxNZ a && imaxNZ b
  | _ => true

def substZ (z : Nat → Bool) : Level → Level
  | .param p => if z p then .zero else .succ (.param p)
  | .succ l => .succ (substZ z l)
  | .max a b => .max (substZ z a) (substZ z b)
  | .imax a b => .imax (substZ z a) (substZ z b)
  | .zero => .zero

def params : Level → List Nat
  | .zero => []
  | .param p => [p]
  | .succ l => params l
  | .max a b => params a ++ params b
  | .imax a b => params a ++ params b

def subsets : List Nat → List (List Nat)
  | [] => [[]]
  | p :: ps => subsets ps ++ (subsets ps).map (p :: ·)

def patternOf (S : List Nat) (p : Nat) : Bool := S.contains p

def caseSplit (sort : List Level → List Level) (l1 l2 : Level) : Bool :=
  (subsets (params l1 ++ params l2)).all fun S =>
    normalizePatched sort (substZ (patternOf S) l1) == normalizePatched sort (substZ (patternOf S) l2)

def decideEq (sort : List Level → List Level) (l1 l2 : Level) : Bool :=
  isEquivalent (normalizePatched sort) l1 l2 || caseSplit sort l1 l2

def normalizePatchedK (l : Level) : Level := normalizePatched isort l

def isEquivalentPatchedK (l1 l2 : Level) : Bool := isEquivalent normalizePatchedK l1 l2

def decideEqK (l1 l2 : Level) : Bool := decideEq isort l1 l2

/-! The claims. -/

theorem eval_normalizePatched {sort : List Level → List Level} (hs : SortSpec sort)
    (σ : Nat → Nat) (l : Level) : eval σ (normalizePatched sort l) = eval σ l := sorry

theorem imaxFree_canonical {sort : List Level → List Level} (hs : SortSpec sort) {l1 l2 : Level}
    (h1 : imaxFree (normalizePatched sort l1) = true)
    (h2 : imaxFree (normalizePatched sort l2) = true)
    (h : ∀ σ, eval σ l1 = eval σ l2) : normalizePatched sort l1 = normalizePatched sort l2 := sorry

theorem complete_imaxNZ {sort : List Level → List Level} (hs : SortSpec sort) {l1 l2 : Level}
    (h1 : imaxNZ l1 = true) (h2 : imaxNZ l2 = true) (h : ∀ σ, eval σ l1 = eval σ l2) :
    isEquivalent (normalizePatched sort) l1 l2 = true := sorry

theorem equiv_iff_caseSplit {sort : List Level → List Level} (hs : SortSpec sort)
    (l1 l2 : Level) :
    (∀ σ, eval σ l1 = eval σ l2) ↔
      ∀ z, normalizePatched sort (substZ z l1) = normalizePatched sort (substZ z l2) := sorry

theorem isEquivalent_patched_sound {sort : List Level → List Level} (hs : SortSpec sort)
    {l1 l2 : Level} (h : isEquivalent (normalizePatched sort) l1 l2 = true) (σ : Nat → Nat) :
    eval σ l1 = eval σ l2 := sorry

theorem decideEq_iff {sort : List Level → List Level} (hs : SortSpec sort) (l1 l2 : Level) :
    decideEq sort l1 l2 = true ↔ ∀ σ, eval σ l1 = eval σ l2 := sorry

theorem isEquivalentPatchedK_sound {l1 l2 : Level} (h : isEquivalentPatchedK l1 l2 = true)
    (σ : Nat → Nat) : eval σ l1 = eval σ l2 := sorry

theorem complete_imaxNZK {l1 l2 : Level} (h1 : imaxNZ l1 = true) (h2 : imaxNZ l2 = true)
    (h : ∀ σ, eval σ l1 = eval σ l2) : isEquivalentPatchedK l1 l2 = true := sorry

theorem decideEqK_iff (l1 l2 : Level) : decideEqK l1 l2 = true ↔ ∀ σ, eval σ l1 = eval σ l2 :=
  sorry

end Formalization.Kernel.LevelEquivDecide
