/-
Blueprint: soundness of the kernel's universe comparison `is_geq` (src/kernel/level.cpp at
470d5ce). The comparison gates the universe of every constructor field of an inductive type
(inductive.cpp), so an unsound answer admits a large field in a small inductive.

`is_geq l1 l2 = is_geq_core (normalize l1) (normalize l2)`. Soundness needs three things, stated
below as floors (CONTRACT.md):

1. `normLt` (`is_norm_lt`) is a strict total order up to equality. `std::sort` needs a strict weak
   order; with anything less its behavior is undefined. `normalize` also relies on the sorted
   output putting explicit universes first, in ascending order. With any other order, dropping
   "smaller" explicit universes loses a larger one: `max 3 1 u` would normalize to `max 1 u`.
2. `normalize` preserves meaning, for any sort that returns a permutation sorted by `normLt`.
3. `is_geq_core` is sound on any levels; with (2), `is_geq` is sound.

Modelling choices. `std::sort` is abstracted as any `sort` meeting its postcondition, so the
result does not depend on the algorithm. The recursion `is_geq_core → is_geq → normalize →
is_geq_core` is not structurally decreasing; the mirror takes fuel and answers `false` when the
fuel runs out. False is the safe answer, so soundness for every fuel covers every run of the C++
that terminates. Level metavariables are omitted, and parameter names are modelled as `Nat` with
the usual order standing in for `name::operator<`.
-/
import Formalization.Kernel.Level

namespace Blueprint.Kernel.LevelGeq

open Formalization.Kernel.Level (Level eval isNotZero)

/-- `level_kind` enum order: Zero, Succ, Max, IMax, Param. -/
def kindIdx : Level → Nat
  | .zero => 0
  | .succ _ => 1
  | .max .. => 2
  | .imax .. => 3
  | .param _ => 4

/-- `to_offset`: `succ^k l ↦ (l, k)` with `l` not a `succ`. -/
def toOffset : Level → Level × Nat
  | .succ l => ((toOffset l).1, (toOffset l).2 + 1)
  | l => (l, 0)

/-- `is_explicit`: `succ^k zero`. -/
def isExplicit : Level → Bool
  | .zero => true
  | .succ l => isExplicit l
  | _ => false

/-- `mk_succ(l, k)`. -/
def mkSuccN (l : Level) : Nat → Level
  | 0 => l
  | k + 1 => .succ (mkSuccN l k)

/-- `l` is `max x y` with `x = m` or `y = m`. -/
def isMaxWith (l m : Level) : Bool :=
  match l with
  | .max a b => a == m || b == m
  | _ => false

/-- `mk_max(l1, l2)`, the binary smart constructor. -/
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

/-- `mk_imax(l1, l2)`. -/
def mkImax (l1 l2 : Level) : Level :=
  if isNotZero l2 then mkMax2 l1 l2
  else if l2 == .zero then l2
  else if l1 == .zero || l1 == .succ .zero then l2
  else if l1 == l2 then l1
  else .imax l1 l2

/-- `mk_max(buffer)`: right fold of `mk_max` over a nonempty list. -/
def mkMaxList : List Level → Level
  | [] => .zero
  | [a] => a
  | a :: rest => mkMax2 a (mkMaxList rest)

/-- `push_max_args`: the leaves of a tree of `max`. -/
def maxArgs : Level → List Level
  | .max a b => maxArgs a ++ maxArgs b
  | l => [l]

theorem sizeOf_toOffset_fst (l : Level) : sizeOf (toOffset l).1 ≤ sizeOf l := by
  induction l <;> simp_all [toOffset] <;> omega

theorem sizeOf_mem_maxArgs {m x : Level} (h : x ∈ maxArgs m) : sizeOf x ≤ sizeOf m := by
  induction m with
  | max a b iha ihb =>
    simp only [maxArgs, List.mem_append] at h
    cases h with
    | inl h => have := iha h; simp; omega
    | inr h => have := ihb h; simp; omega
  | _ => simp_all [maxArgs]

/-- `is_norm_lt`. The C++ first returns false on pointer equality; the structural comparison below
gives false on equal arguments anyway. -/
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
    simp at this
    omega

/-- Explicit-universe subsumption in `normalize`: on a list sorted by `normLt`, keep only the
largest leading explicit universe, and drop it too when a later argument has offset at least
its value. -/
def dropExplicit (args : List Level) : List Level :=
  match args.takeWhile isExplicit with
  | [] => args
  | ex =>
    let rest := args.dropWhile isExplicit
    let k := (toOffset (ex.getLast!)).2
    if rest.any (fun a => (toOffset a).2 ≥ k) then rest else ex.getLast! :: rest

/-- The deduplication loop in `normalize`: among adjacent arguments with the same base keep the
one with the larger offset. -/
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

/-- `normalize`, given the sort `std::sort` stands for. -/
def normalize (sort : List Level → List Level) (l : Level) : Level :=
  match _h : (toOffset l).1 with
  | .imax a b => mkSuccN (mkImax (normalize sort a) (normalize sort b)) (toOffset l).2
  | .max a b =>
    let args := sort ((maxArgs (.max a b)).attach.flatMap
      (fun ⟨x, _⟩ => maxArgs (normalize sort x)))
    mkMaxList ((dedup (dropExplicit args)).map (mkSuccN · (toOffset l).2))
  | _ => l
termination_by sizeOf l
decreasing_by
  all_goals
    have hl := sizeOf_toOffset_fst l
    rw [_h] at hl
    simp at hl
  · omega
  · omega
  · rename_i hx
    have := sizeOf_mem_maxArgs hx
    simp only [maxArgs, List.mem_append] at hx
    cases hx with
    | inl hx => have := sizeOf_mem_maxArgs hx; omega
    | inr hx => have := sizeOf_mem_maxArgs hx; omega

/-- `is_geq_core` and `is_geq`, with fuel. -/
def isGeq (sort : List Level → List Level) : Nat → Level → Level → Bool
  | 0, _, _ => false
  | n + 1, l1, l2 => isGeqCore sort n (normalize sort l1) (normalize sort l2)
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

/-- What `std::sort` guarantees for a strict weak order: a permutation in which no later element
is `normLt` an earlier one. -/
def SortSpec (sort : List Level → List Level) : Prop :=
  ∀ xs, (sort xs).Perm xs ∧ (sort xs).Pairwise (fun a b => normLt b a = false)

/-! ## Floors -/

/-- Floor 1a: `normLt` is irreflexive. -/
theorem normLt_irrefl (a : Level) : normLt a a = false := sorry

/-- Floor 1b: `normLt` is transitive. -/
theorem normLt_trans {a b c : Level} : normLt a b = true → normLt b c = true → normLt a c = true :=
  sorry

/-- Floor 1c: `normLt` is total up to equality, so incomparability is equality. -/
theorem normLt_total {a b : Level} : normLt a b = false → normLt b a = false → a = b := sorry

/-- Floor 2: `normalize` preserves meaning under any sort meeting `std::sort`'s postcondition. -/
theorem eval_normalize {sort : List Level → List Level} (hs : SortSpec sort) (σ : Nat → Nat)
    (l : Level) : eval σ (normalize sort l) = eval σ l := sorry

/-- Floor 3: `is_geq` is sound. -/
theorem isGeq_sound {sort : List Level → List Level} (hs : SortSpec sort) (n : Nat)
    {l1 l2 : Level} (h : isGeq sort n l1 l2 = true) (σ : Nat → Nat) :
    eval σ l2 ≤ eval σ l1 := sorry

end Blueprint.Kernel.LevelGeq
