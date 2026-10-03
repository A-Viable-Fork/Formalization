/-
Challenge for Formalization/Kernel/LevelGeq.lean (node TB-K-LEVELGEQ).

Written by hand: the mirror of `is_geq`, `is_geq_core`, `normalize`, `is_norm_lt`, `mk_max` and
`mk_imax` (src/kernel/level.cpp at 470d5ce), and the five claims about it. All definitions are
compared in full by comparator, none is a hole (see Challenges/Kernel/Level.lean).

`normLt` and `normalize` are defined by well-founded recursion, so their kernel values contain
their termination proofs. The lemmas those proofs use (`sz_*`, `sizeOf_toOffset_fst`,
`sizeOf_mem_maxArgs`) are therefore part of the definitions' closure and are given here with
proofs; comparator requires them to match the solution's in full. They are bookkeeping about
`sizeOf`, not claims. The claims are the `sorry` theorems at the end.
-/
import Challenges.Kernel.Level

namespace Formalization.Kernel.LevelGeq

open Formalization.Kernel.Level (Level eval isNotZero)

def kindIdx : Level → Nat
  | .zero => 0
  | .succ _ => 1
  | .max .. => 2
  | .imax .. => 3
  | .param _ => 4

def toOffset : Level → Level × Nat
  | .succ l => ((toOffset l).1, (toOffset l).2 + 1)
  | l => (l, 0)

def isExplicit : Level → Bool
  | .zero => true
  | .succ l => isExplicit l
  | _ => false

def mkSuccN (l : Level) : Nat → Level
  | 0 => l
  | k + 1 => .succ (mkSuccN l k)

def isMaxWith (l m : Level) : Bool :=
  match l with
  | .max a b => a == m || b == m
  | _ => false

def mkMax2 (l1 l2 : Level) : Level :=
  if isExplicit l1 && isExplicit l2 then
    if (toOffset l1).2 ≥ (toOffset l2).2 then l1 else l2
  else if l1 == l2 then l1
  else if l1 == .zero then l2
  else if l2 == .zero then l1
  else if isMaxWith l2 l1 then l2
  else if isMaxWith l1 l2 then l1
  else if (toOffset l1).1 == (toOffset l2).1 then
    if (toOffset l1).2 > (toOffset l2).2 then l1 else l2
  else .max l1 l2

def mkImax (l1 l2 : Level) : Level :=
  if isNotZero l2 then mkMax2 l1 l2
  else if l2 == .zero then l2
  else if l1 == .zero || l1 == .succ .zero then l2
  else if l1 == l2 then l1
  else .imax l1 l2

def mkMaxList : List Level → Level
  | [] => .zero
  | [a] => a
  | a :: rest => mkMax2 a (mkMaxList rest)

def maxArgs : Level → List Level
  | .max a b => maxArgs a ++ maxArgs b
  | l => [l]

/-! Termination bookkeeping, used inside the values of `normLt` and `normalize`. -/

theorem sz_max_l (a b : Level) : sizeOf a < sizeOf (Level.max a b) := by
  rw [Level.max.sizeOf_spec, Nat.add_comm 1 (sizeOf a)]
  exact Nat.lt_of_lt_of_le (Nat.lt_add_one _) (Nat.le_add_right _ _)

theorem sz_max_r (a b : Level) : sizeOf b < sizeOf (Level.max a b) := by
  rw [Level.max.sizeOf_spec, Nat.add_assoc, Nat.add_comm 1, Nat.add_assoc]
  exact Nat.lt_of_lt_of_le (Nat.lt_add_one _) (Nat.le_add_left _ _)

theorem sz_imax_l (a b : Level) : sizeOf a < sizeOf (Level.imax a b) := by
  rw [Level.imax.sizeOf_spec, Nat.add_comm 1 (sizeOf a)]
  exact Nat.lt_of_lt_of_le (Nat.lt_add_one _) (Nat.le_add_right _ _)

theorem sz_imax_r (a b : Level) : sizeOf b < sizeOf (Level.imax a b) := by
  rw [Level.imax.sizeOf_spec, Nat.add_assoc, Nat.add_comm 1, Nat.add_assoc]
  exact Nat.lt_of_lt_of_le (Nat.lt_add_one _) (Nat.le_add_left _ _)

theorem sizeOf_toOffset_fst : ∀ l : Level, sizeOf (toOffset l).1 ≤ sizeOf l
  | .succ l => Nat.le_trans (sizeOf_toOffset_fst l) (by
      rw [Level.succ.sizeOf_spec]; exact Nat.le_add_left _ _)
  | .zero | .param _ | .max .. | .imax .. => Nat.le_refl _

theorem sizeOf_mem_maxArgs {m x : Level} (h : x ∈ maxArgs m) : sizeOf x ≤ sizeOf m := by
  induction m with
  | max a b iha ihb =>
    simp only [maxArgs, List.mem_append] at h
    cases h with
    | inl h => exact Nat.le_trans (iha h) (Nat.le_of_lt (sz_max_l a b))
    | inr h => exact Nat.le_trans (ihb h) (Nat.le_of_lt (sz_max_r a b))
  | _ => simp only [maxArgs, List.mem_singleton] at h; subst h; exact Nat.le_refl _

/-! The mirror. -/

def normLt (a b : Level) : Bool :=
  if (toOffset a).1 != (toOffset b).1 then
    if kindIdx (toOffset a).1 != kindIdx (toOffset b).1 then
      kindIdx (toOffset a).1 < kindIdx (toOffset b).1
    else match _h1 : (toOffset a).1, (toOffset b).1 with
      | .param i, .param j => i < j
      | .max a1 b1, .max a2 b2 => if a1 != a2 then normLt a1 a2 else normLt b1 b2
      | .imax a1 b1, .imax a2 b2 => if a1 != a2 then normLt a1 a2 else normLt b1 b2
      | _, _ => false
  else (toOffset a).2 < (toOffset b).2
termination_by sizeOf a
decreasing_by
  all_goals
    have := sizeOf_toOffset_fst a
    rw [_h1] at this
    first
      | exact Nat.lt_of_lt_of_le (sz_max_l _ _) this
      | exact Nat.lt_of_lt_of_le (sz_max_r _ _) this
      | exact Nat.lt_of_lt_of_le (sz_imax_l _ _) this
      | exact Nat.lt_of_lt_of_le (sz_imax_r _ _) this

def dropExplicit (args : List Level) : List Level :=
  match (args.takeWhile isExplicit).reverse with
  | [] => args
  | m :: _ =>
    let rest := args.dropWhile isExplicit
    if rest.any (fun a => (toOffset a).2 ≥ (toOffset m).2) then rest else m :: rest

def dedup : List Level → List Level
  | [] => []
  | a :: as => go [a] (toOffset a) as
where
  go (acc : List Level) (prev : Level × Nat) : List Level → List Level
    | [] => acc.reverse
    | c :: cs =>
      let pc := toOffset c
      if prev.1 == pc.1 then
        if prev.2 < pc.2 then go (c :: acc.tail) pc cs else go acc prev cs
      else go (c :: acc) pc cs

def normalize (sort : List Level → List Level) (l : Level) : Level :=
  match _h : (toOffset l).1 with
  | .imax a b => mkSuccN (mkImax (normalize sort a) (normalize sort b)) (toOffset l).2
  | .max a b =>
    let args := sort ((maxArgs (.max a b)).attach.flatMap
      (fun x => maxArgs (normalize sort x.1)))
    mkMaxList ((dedup (dropExplicit args)).map (mkSuccN · (toOffset l).2))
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

def isGeq (sort : List Level → List Level) : Nat → Level → Level → Bool
  | 0, _, _ => false
  | n + 1, l1, l2 => isGeqCore sort n (normalize sort l1) (normalize sort l2)
termination_by n _ _ => 2 * n
decreasing_by exact Nat.lt_succ_self _
where
  isGeqCore (sort : List Level → List Level) (n : Nat) (l1 l2 : Level) : Bool :=
    if l1 == l2 || l2 == .zero then true
    else match l2 with
    | .max a b => isGeq sort n l1 a && isGeq sort n l1 b
    | _ =>
      if (match l1 with
          | .max a b => isGeq sort n a l2 || isGeq sort n b l2
          | _ => false) then true
      else match l2, l1 with
      | .imax a b, _ => isGeq sort n l1 a && isGeq sort n l1 b
      | _, .imax _ b => isGeq sort n b l2
      | _, _ =>
        let p1 := toOffset l1
        let p2 := toOffset l2
        if p1.1 == p2.1 || p2.1 == .zero then p1.2 ≥ p2.2
        else if p1.2 == p2.2 && p1.2 > 0 then isGeq sort n p1.1 p2.1
        else false
  termination_by 2 * n + 1
  decreasing_by all_goals exact Nat.lt_succ_self _

/-- What `std::sort` guarantees: a permutation in which no later element is below an earlier one. -/
def SortSpec (sort : List Level → List Level) : Prop :=
  ∀ xs, (sort xs).Perm xs ∧ (sort xs).Pairwise (fun a b => normLt b a = false)

/-! The claims. -/

theorem normLt_irrefl (a : Level) : normLt a a = false := sorry

theorem normLt_trans {a b c : Level} : normLt a b = true → normLt b c = true → normLt a c = true :=
  sorry

theorem normLt_total {a b : Level} : normLt a b = false → normLt b a = false → a = b := sorry

theorem eval_normalize {sort : List Level → List Level} (hs : SortSpec sort) (σ : Nat → Nat)
    (l : Level) : eval σ (normalize sort l) = eval σ l := sorry

theorem isGeq_sound {sort : List Level → List Level} (hs : SortSpec sort) :
    ∀ (n : Nat) {l1 l2 : Level}, isGeq sort n l1 l2 = true → ∀ σ, eval σ l2 ≤ eval σ l1 := sorry

end Formalization.Kernel.LevelGeq
