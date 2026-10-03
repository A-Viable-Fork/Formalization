/-
Challenge for Formalization/Kernel/LevelAdditive.lean (the additive form of the #12747 patch;
TB-K-LEVELEQ, TB-K-LEVELGEQ).

Written by hand: `normalize_core` with its flag (`normalizeFlag`), `is_geq` over a given normalizer
(`isGeqWith`), the revised `is_geq` and `is_equivalent`, their versions with the insertion sort
fixed, and the claims. All definitions are compared in full by comparator, none is a hole (see
Challenges/Kernel/Level.lean). `normalizeFlag` is defined by well-founded recursion; its
termination proof uses only the bookkeeping lemmas already given in Challenges/Kernel/LevelGeq.lean.
-/
import Challenges.Kernel.LevelEquivDecide

namespace Formalization.Kernel.LevelAdditive

open Formalization.Kernel.Level (Level eval)
open Formalization.Kernel.LevelGeq
open Formalization.Kernel.LevelNormalize (isort)
open Formalization.Kernel.LevelEquivDecide (maxCore normalizePatched imaxNZ)

def normalizeFlag (sort : List Level → List Level) (renorm : Bool) (l : Level) : Level :=
  match _h : (toOffset l).1 with
  | .imax a b =>
    match renorm, mkImax (normalizeFlag sort renorm a) (normalizeFlag sort renorm b) with
    | true, m@(.max ..) => maxCore sort (maxArgs m) (toOffset l).2
    | _, m => mkSuccN m (toOffset l).2
  | .max a b =>
    maxCore sort ((maxArgs (.max a b)).attach.flatMap
      (fun x => maxArgs (normalizeFlag sort renorm x.1))) (toOffset l).2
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

def isGeqWith (nf : Level → Level) : Nat → Level → Level → Bool
  | 0, _, _ => false
  | n + 1, l1, l2 => core n (nf l1) (nf l2)
termination_by n _ _ => 2 * n
decreasing_by exact Nat.lt_succ_self _
where
  core (n : Nat) (l1 l2 : Level) : Bool :=
    if l1 == l2 || l2 == .zero then true
    else match l2 with
    | .max a b => isGeqWith nf n l1 a && isGeqWith nf n l1 b
    | _ =>
      if (match l1 with
          | .max a b => isGeqWith nf n a l2 || isGeqWith nf n b l2
          | _ => false) then true
      else match l2, l1 with
      | .imax a b, _ => isGeqWith nf n l1 a && isGeqWith nf n l1 b
      | _, .imax _ b => isGeqWith nf n b l2
      | _, _ =>
        let p1 := toOffset l1
        let p2 := toOffset l2
        if p1.1 == p2.1 || p2.1 == .zero then p1.2 ≥ p2.2
        else if p1.2 == p2.2 && p1.2 > 0 then isGeqWith nf n p1.1 p2.1
        else false
  termination_by 2 * n + 1
  decreasing_by all_goals exact Nat.lt_succ_self _

def isGeqAdd (sort : List Level → List Level) : Nat → Level → Level → Bool :=
  isGeqWith (normalizeFlag sort false)

def isEquivalentAdd (sort : List Level → List Level) (l1 l2 : Level) : Bool :=
  l1 == l2 || normalizeFlag sort false l1 == normalizeFlag sort false l2 ||
    normalizeFlag sort true l1 == normalizeFlag sort true l2

def isGeqAddK (n : Nat) (l1 l2 : Level) : Bool := isGeqAdd isort n l1 l2

def isEquivalentAddK (l1 l2 : Level) : Bool := isEquivalentAdd isort l1 l2

/-! The claims. -/

theorem normalizeFlag_false (sort : List Level → List Level) (l : Level) :
    normalizeFlag sort false l = normalize sort l := sorry

theorem normalizeFlag_true (sort : List Level → List Level) (l : Level) :
    normalizeFlag sort true l = normalizePatched sort l := sorry

theorem isGeqWith_normalize (sort : List Level → List Level) :
    ∀ (n : Nat) (l1 l2 : Level), isGeqWith (normalize sort) n l1 l2 = isGeq sort n l1 l2 := sorry

theorem isGeqAdd_eq (sort : List Level → List Level) (n : Nat) (l1 l2 : Level) :
    isGeqAdd sort n l1 l2 = isGeq sort n l1 l2 := sorry

theorem isGeqAdd_of_pin {sort : List Level → List Level} {n : Nat} {l1 l2 : Level}
    (h : isGeq sort n l1 l2 = true) : isGeqAdd sort n l1 l2 = true := sorry

theorem isGeqAdd_sound {sort : List Level → List Level} (hs : SortSpec sort) {n : Nat}
    {l1 l2 : Level} (h : isGeqAdd sort n l1 l2 = true) (σ : Nat → Nat) :
    eval σ l2 ≤ eval σ l1 := sorry

theorem isEquivalentAdd_of_pin {sort : List Level → List Level} {l1 l2 : Level}
    (h : LevelNormalize.isEquivalent sort l1 l2 = true) : isEquivalentAdd sort l1 l2 = true := sorry

theorem isEquivalentAdd_of_patched {sort : List Level → List Level} {l1 l2 : Level}
    (h : LevelEquivDecide.isEquivalent (normalizePatched sort) l1 l2 = true) :
    isEquivalentAdd sort l1 l2 = true := sorry

theorem isEquivalentAdd_sound {sort : List Level → List Level} (hs : SortSpec sort)
    {l1 l2 : Level} (h : isEquivalentAdd sort l1 l2 = true) (σ : Nat → Nat) :
    eval σ l1 = eval σ l2 := sorry

theorem complete_imaxNZ_add {sort : List Level → List Level} (hs : SortSpec sort)
    {l1 l2 : Level} (h1 : imaxNZ l1 = true) (h2 : imaxNZ l2 = true)
    (h : ∀ σ, eval σ l1 = eval σ l2) : isEquivalentAdd sort l1 l2 = true := sorry

theorem isGeqAddK_of_pin {n : Nat} {l1 l2 : Level} (h : isGeq isort n l1 l2 = true) :
    isGeqAddK n l1 l2 = true := sorry

theorem isGeqAddK_sound {n : Nat} {l1 l2 : Level} (h : isGeqAddK n l1 l2 = true) (σ : Nat → Nat) :
    eval σ l2 ≤ eval σ l1 := sorry

theorem isEquivalentAddK_of_pin {l1 l2 : Level}
    (h : LevelNormalize.isEquivalentK l1 l2 = true) : isEquivalentAddK l1 l2 = true := sorry

theorem isEquivalentAddK_sound {l1 l2 : Level} (h : isEquivalentAddK l1 l2 = true)
    (σ : Nat → Nat) : eval σ l1 = eval σ l2 := sorry

theorem complete_imaxNZ_addK {l1 l2 : Level} (h1 : imaxNZ l1 = true) (h2 : imaxNZ l2 = true)
    (h : ∀ σ, eval σ l1 = eval σ l2) : isEquivalentAddK l1 l2 = true := sorry

end Formalization.Kernel.LevelAdditive
