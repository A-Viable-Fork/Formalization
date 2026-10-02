/-
Soundness of the kernel's universe comparison `is_geq` (src/kernel/level.cpp at 470d5ce). The
comparison gates the universe of every constructor field of an inductive type (inductive.cpp), so
an unsound answer would admit a large field in a small inductive.

`is_geq l1 l2 = is_geq_core (normalize l1) (normalize l2)`. Proved here, for a Lean mirror of
`mk_max`, `mk_imax`, `is_norm_lt`, `normalize` and `is_geq_core`:

1. `normLt` (`is_norm_lt`) is a strict total order (`normLt_irrefl`, `normLt_trans`,
   `normLt_total`), so `std::sort` is well defined on it. It is exactly lexicographic order on a
   prefix-free code of levels (`normLt_iff`).
2. `normalize` preserves meaning for every sort meeting `std::sort`'s postcondition
   (`eval_normalize`). Sortedness is used: `normalize` keeps only the last leading explicit
   universe, which is the largest only on sorted input. tests/LevelGeqProp.lean shows the
   identity "sort" breaks it (`max 3 (max 1 u)` becomes `max 1 u`).
3. `is_geq` is sound (`isGeq_sound`): if it answers true, the first level is at least the second
   under every assignment.

Modelling choices. `std::sort` is abstracted as any `sort` meeting its postcondition (`SortSpec`).
The mutual recursion `is_geq_core → is_geq → normalize` takes fuel and answers `false` when the
fuel runs out; false is the safe answer, so soundness for every fuel covers every run of the C++
that terminates. Level metavariables are omitted; parameter names are modelled as `Nat`, with
the usual order standing in for `name::operator<`, which floor 1 needs to be a strict total order.
As with Formalization/Kernel/Level.lean, what is proved is the mirror; its faithfulness to the C++
rests on reading the receipted source.

Crux record (CONTRACT.md). Hard step: floor 1, transitivity and totality of a recursive
comparison that mixes kind order, parameter order, offsets and structural recursion. Disposition:
bypassed. No case analysis on the comparison is done; instead `normLt` is shown equal to
lexicographic order on a prefix-free encoding (`enc`), and the order laws are inherited from
lexicographic order on lists of naturals. Second hard step: the explicit-universe step of
`normalize`, the one place sortedness matters. Disposition: proved (`listMax_dropExplicit`).
-/
import Formalization.Kernel.Level

namespace Formalization.Kernel.LevelGeq

open Formalization.Kernel.Level (Level eval isNotZero isNotZero_iff)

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

/-! Arithmetic without `omega`. `omega` brings `Nat.gcd` on literals (evaluated by the kernel
through GMP) and the nested-inductive module (through `Lean.Syntax`) into a proof's kernel trusted
base (reports/2026-10-02-omega-free-test.md); the facts below come from core lemmas that do not,
and tests/KernelExposure.lean checks it. -/

theorem sz_max_l (a b : Level) : sizeOf a < sizeOf (Level.max a b) := by
  rw [Level.max.sizeOf_spec, Nat.add_comm 1 (sizeOf a)]
  exact Nat.lt_of_lt_of_le (Nat.lt_add_one _) (Nat.le_add_right _ _)

theorem sz_max_r (a b : Level) : sizeOf b < sizeOf (Level.max a b) := by
  rw [Level.max.sizeOf_spec, Nat.add_assoc, Nat.add_comm 1, Nat.add_assoc]
  exact Nat.lt_of_lt_of_le (Nat.lt_add_one _) (Nat.le_add_left _ _)

theorem sz_max_sum (a b : Level) : sizeOf a + sizeOf b < sizeOf (Level.max a b) := by
  rw [Level.max.sizeOf_spec, Nat.add_assoc, Nat.add_comm 1]
  exact Nat.lt_add_one _

theorem sz_imax_l (a b : Level) : sizeOf a < sizeOf (Level.imax a b) := by
  rw [Level.imax.sizeOf_spec, Nat.add_comm 1 (sizeOf a)]
  exact Nat.lt_of_lt_of_le (Nat.lt_add_one _) (Nat.le_add_right _ _)

theorem sz_imax_r (a b : Level) : sizeOf b < sizeOf (Level.imax a b) := by
  rw [Level.imax.sizeOf_spec, Nat.add_assoc, Nat.add_comm 1, Nat.add_assoc]
  exact Nat.lt_of_lt_of_le (Nat.lt_add_one _) (Nat.le_add_left _ _)

theorem sz_imax_sum (a b : Level) : sizeOf a + sizeOf b < sizeOf (Level.imax a b) := by
  rw [Level.imax.sizeOf_spec, Nat.add_assoc, Nat.add_comm 1]
  exact Nat.lt_add_one _

theorem nmax_self (a : Nat) : max a a = a := Nat.max_eq_left (Nat.le_refl a)

/-- Closes `x ≤ e` where `e` is built from `max`: splits a `max` on the left, descends into a
`max` on the right, and finishes with reflexivity, `0 ≤ _`, or a hypothesis. -/
syntax "mx_le" : tactic
macro_rules
  | `(tactic| mx_le) => `(tactic| first
      | exact Nat.le_refl _
      | exact Nat.zero_le _
      | assumption
      | (refine Nat.max_le.2 ⟨?_, ?_⟩ <;> mx_le)
      | (refine Nat.le_trans ?_ (Nat.le_max_left _ _); mx_le)
      | (refine Nat.le_trans ?_ (Nat.le_max_right _ _); mx_le))

/-- Equality of two `max` expressions, by antisymmetry and `mx_le` both ways. -/
macro "mx_eq" : tactic => `(tactic| (apply Nat.le_antisymm <;> mx_le))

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
    first
      | exact Nat.lt_of_lt_of_le (sz_max_l _ _) this
      | exact Nat.lt_of_lt_of_le (sz_max_r _ _) this
      | exact Nat.lt_of_lt_of_le (sz_imax_l _ _) this
      | exact Nat.lt_of_lt_of_le (sz_imax_r _ _) this

/-- Explicit-universe subsumption in `normalize`: on a list sorted by `normLt`, keep only the
last of the leading explicit universes (`m`, the C++ `args[i]`; the largest when sorted), and drop
it too when a later argument has offset at least its value. -/
def dropExplicit (args : List Level) : List Level :=
  match (args.takeWhile isExplicit).reverse with
  | [] => args
  | m :: _ =>
    let rest := args.dropWhile isExplicit
    if rest.any (fun a => (toOffset a).2 ≥ (toOffset m).2) then rest else m :: rest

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

/-- `is_geq_core` and `is_geq`, with fuel. -/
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

/-- What `std::sort` guarantees for a strict weak order: a permutation in which no later element
is `normLt` an earlier one. -/
def SortSpec (sort : List Level → List Level) : Prop :=
  ∀ xs, (sort xs).Perm xs ∧ (sort xs).Pairwise (fun a b => normLt b a = false)

/-! ## Floor 1: `normLt` is lexicographic order on a prefix-free code -/


/-- Lexicographic order on lists of naturals. A definition, not an abbreviation, so that `simp`
does not rewrite it into the generic list order. -/
def NLex (x y : List Nat) : Prop := List.Lex (· < ·) x y

theorem nlex_cons_iff {a b : Nat} {x y : List Nat} :
    NLex (a :: x) (b :: y) ↔ a < b ∨ a = b ∧ NLex x y := List.cons_lex_cons_iff

theorem not_nlex_nil {x : List Nat} : ¬ NLex x [] := List.not_lex_nil

theorem nlex_nil_cons {a : Nat} {x : List Nat} : NLex [] (a :: x) := List.Lex.nil

theorem nlex_irrefl (x : List Nat) : ¬ NLex x x := List.lex_irrefl (fun n => Nat.lt_irrefl n) x

theorem nlex_trans {x y z : List Nat} : NLex x y → NLex y z → NLex x z :=
  List.lex_trans (fun h1 h2 => Nat.lt_trans h1 h2)

theorem nlex_append_left (p : List Nat) {x y : List Nat} : NLex (p ++ x) (p ++ y) ↔ NLex x y := by
  induction p with
  | nil => exact Iff.rfl
  | cons a p ih => simp only [List.cons_append, nlex_cons_iff, Nat.lt_irrefl, false_or, true_and, ih]

/-- First difference decides, when neither list extends the other. -/
theorem nlex_append_of_incomparable {x y : List Nat} (s t : List Nat)
    (hxy : ∀ u, x ++ u ≠ y) (hyx : ∀ u, y ++ u ≠ x) :
    NLex (x ++ s) (y ++ t) ↔ NLex x y := by
  induction x generalizing y with
  | nil => exact absurd rfl (hxy y)
  | cons a x ih =>
    cases y with
    | nil => exact absurd rfl (hyx (a :: x))
    | cons b y =>
      simp only [List.cons_append, nlex_cons_iff]
      by_cases hab : a = b
      · subst hab
        have h1 : ∀ u, x ++ u ≠ y := fun u h => hxy u (by simp [h])
        have h2 : ∀ u, y ++ u ≠ x := fun u h => hyx u (by simp [h])
        simp only [Nat.lt_irrefl, false_or, true_and, ih h1 h2]
      · simp only [hab, false_and, or_false]

theorem nlex_trichotomy : ∀ (x y : List Nat), ¬ NLex x y → ¬ NLex y x → x = y
  | [], [] => fun _ _ => rfl
  | [], _ :: _ => fun h _ => absurd nlex_nil_cons h
  | _ :: _, [] => fun _ h => absurd nlex_nil_cons h
  | a :: x, b :: y => by
      intro h1 h2
      simp only [nlex_cons_iff, not_or, not_and] at h1 h2
      have hab : a = b := Nat.le_antisymm (Nat.not_lt.1 h2.1) (Nat.not_lt.1 h1.1)
      subst hab
      rw [nlex_trichotomy x y (h1.2 rfl) (h2.2 rfl)]

/-- A prefix-free code for levels: the base's kind tag (the `level_kind` order), its children,
and the offset last. `normLt` is lexicographic order on it. -/
def encAux : Level → Nat → List Nat
  | .succ l, k => encAux l (k + 1)
  | .zero, k => [0, k]
  | .param i, k => [4, i, k]
  | .max a b, k => 2 :: (encAux a 0 ++ encAux b 0 ++ [k])
  | .imax a b, k => 3 :: (encAux a 0 ++ encAux b 0 ++ [k])

def enc (l : Level) : List Nat := encAux l 0

theorem mkSuccN_succ (l : Level) : ∀ k, mkSuccN (.succ l) k = mkSuccN l (k + 1)
  | 0 => rfl
  | k + 1 => by simp [mkSuccN, mkSuccN_succ l k]

theorem mkSuccN_add (l : Level) (m : Nat) : ∀ k, mkSuccN (mkSuccN l m) k = mkSuccN l (m + k)
  | 0 => rfl
  | k + 1 => by simp [mkSuccN, mkSuccN_add l m k]

theorem toOffset_spec : ∀ l : Level, mkSuccN (toOffset l).1 (toOffset l).2 = l
  | .succ l => by simp [toOffset, mkSuccN, toOffset_spec l]
  | .zero | .param _ | .max .. | .imax .. => rfl

theorem toOffset_fst_not_succ : ∀ (l m : Level), (toOffset l).1 ≠ .succ m
  | .succ l, m => by simpa [toOffset] using toOffset_fst_not_succ l m
  | .zero, _ | .param _, _ | .max .., _ | .imax .., _ => by simp [toOffset]

theorem encAux_toOffset : ∀ (l : Level) (k : Nat),
    encAux l k = encAux (toOffset l).1 ((toOffset l).2 + k)
  | .succ l, k => by
      simp only [encAux, toOffset]
      rw [encAux_toOffset l (k + 1)]
      congr 1; exact (Nat.add_right_comm _ 1 k).symm
  | .zero, _ | .param _, _ | .max .., _ | .imax .., _ => by simp [toOffset]

/-- Prefix-freeness and injectivity at once. -/
theorem encAux_pf : ∀ (a : Level) (k : Nat) (b : Level) (k' : Nat) (s t : List Nat),
    encAux a k ++ s = encAux b k' ++ t → mkSuccN a k = mkSuccN b k' ∧ s = t
  | .succ a, k, b, k', s, t => by
      intro h
      simp only [encAux] at h
      have := encAux_pf a (k + 1) b k' s t h
      rw [mkSuccN_succ]; exact this
  | a, k, .succ b, k', s, t => by
      intro h
      simp only [encAux] at h
      have := encAux_pf a k b (k' + 1) s t h
      rw [mkSuccN_succ]; exact this
  | .zero, k, .zero, k', s, t => by
      intro h; simp [encAux] at h; simp [h]
  | .param i, k, .param j, k', s, t => by
      intro h; simp [encAux] at h; simp [h]
  | .max a1 a2, k, .max b1 b2, k', s, t => by
      intro h
      simp only [encAux, List.cons_append, List.cons.injEq, true_and, List.append_assoc] at h
      have ⟨e1, h⟩ := encAux_pf a1 0 b1 0 _ _ h
      have ⟨e2, h⟩ := encAux_pf a2 0 b2 0 _ _ h
      simp [mkSuccN] at e1 e2
      simp at h
      simp [e1, e2, h]
  | .imax a1 a2, k, .imax b1 b2, k', s, t => by
      intro h
      simp only [encAux, List.cons_append, List.cons.injEq, true_and, List.append_assoc] at h
      have ⟨e1, h⟩ := encAux_pf a1 0 b1 0 _ _ h
      have ⟨e2, h⟩ := encAux_pf a2 0 b2 0 _ _ h
      simp [mkSuccN] at e1 e2
      simp at h
      simp [e1, e2, h]
  | .zero, _, .param _, _, _, _ | .zero, _, .max .., _, _, _ | .zero, _, .imax .., _, _, _
  | .param _, _, .zero, _, _, _ | .param _, _, .max .., _, _, _ | .param _, _, .imax .., _, _, _
  | .max .., _, .zero, _, _, _ | .max .., _, .param _, _, _, _ | .max .., _, .imax .., _, _, _
  | .imax .., _, .zero, _, _, _ | .imax .., _, .param _, _, _, _ | .imax .., _, .max .., _, _, _ => by
      intro h; simp [encAux] at h

theorem enc_inj {a b : Level} (h : enc a = enc b) : a = b := by
  have := (encAux_pf a 0 b 0 [] [] (by simpa [enc] using h)).1
  simpa [mkSuccN] using this

theorem enc_incomparable {a b : Level} (hab : a ≠ b) : ∀ u, enc a ++ u ≠ enc b := by
  intro u h
  exact hab (by simpa [mkSuccN] using (encAux_pf a 0 b 0 u [] (by simpa [enc] using h)).1)


/-- Code of a base (a level that is not a `succ`), without the offset. -/
def encB : Level → List Nat
  | .zero => [0]
  | .param i => [4, i]
  | .max a b => 2 :: (enc a ++ enc b)
  | .imax a b => 3 :: (enc a ++ enc b)
  | .succ _ => [1]

theorem enc_eq (a : Level) : enc a = encB (toOffset a).1 ++ [(toOffset a).2] := by
  rw [enc, encAux_toOffset, Nat.add_zero]
  have := toOffset_fst_not_succ a
  cases h : (toOffset a).1 with
  | succ m => exact absurd h (this m)
  | _ => simp [encAux, encB, enc]

theorem nlex_singleton {i j : Nat} : NLex [i] [j] ↔ i < j := by
  simp only [nlex_cons_iff, not_nlex_nil, and_false, or_false]

theorem nlex_head_ne {a b : Nat} {x y : List Nat} (h : a ≠ b) : NLex (a :: x) (b :: y) ↔ a < b := by
  simp only [nlex_cons_iff, h, false_and, or_false]

theorem normLt_iff (a b : Level) : normLt a b = true ↔ NLex (enc a) (enc b) := by
  rw [enc_eq a, enc_eq b, normLt]
  have na := toOffset_fst_not_succ a
  have nb := toOffset_fst_not_succ b
  have sa := sizeOf_toOffset_fst a
  generalize (toOffset a).1 = A at *
  generalize (toOffset b).1 = B at *
  generalize (toOffset a).2 = i
  generalize (toOffset b).2 = j
  -- The two binary cases share one argument: compare left children, then right children.
  have children : ∀ (x1 y1 x2 y2 : Level) {c : Nat}, ¬ (x1 = x2 ∧ y1 = y2) →
      sizeOf x1 + sizeOf y1 < sizeOf a →
      ((if x1 != x2 then normLt x1 x2 else normLt y1 y2) = true ↔
        NLex (c :: (enc x1 ++ enc y1) ++ [i]) (c :: (enc x2 ++ enc y2) ++ [j])) := by
    intro x1 y1 x2 y2 c hne hs
    simp only [List.cons_append, List.append_assoc, nlex_cons_iff, Nat.lt_irrefl, false_or, true_and]
    by_cases hx : x1 = x2
    · subst hx
      have hy : y1 ≠ y2 := fun h => hne ⟨rfl, h⟩
      simp only [bne_self_eq_false, Bool.false_eq_true, ite_false, nlex_append_left]
      rw [nlex_append_of_incomparable _ _ (enc_incomparable hy) (enc_incomparable (Ne.symm hy))]
      exact normLt_iff y1 y2
    · have hxne : (x1 != x2) = true := by simpa using hx
      simp only [hxne, ite_true]
      rw [nlex_append_of_incomparable _ _ (enc_incomparable hx) (enc_incomparable (Ne.symm hx))]
      exact normLt_iff x1 x2
  by_cases hAB : A = B
  · subst hAB; simp only [bne_self_eq_false, Bool.false_eq_true, ite_false, nlex_append_left, nlex_singleton, decide_eq_true_eq]
  · have hne : (A != B) = true := by simpa using hAB
    simp only [hne, ite_true]
    cases A with
    | succ m => exact absurd rfl (na m)
    | zero =>
      cases B with
      | succ m => exact absurd rfl (nb m)
      | zero => exact absurd rfl hAB
      | _ => simp only [kindIdx, encB, List.cons_append, List.nil_append]; rw [nlex_cons_iff]; simp
    | param p =>
      cases B with
      | succ m => exact absurd rfl (nb m)
      | param q =>
        have hpq : p ≠ q := fun h => hAB (by rw [h])
        simp only [kindIdx, bne_self_eq_false, Bool.false_eq_true, ite_false, encB, List.cons_append, List.nil_append, nlex_cons_iff, Nat.lt_irrefl, false_or, true_and, decide_eq_true_eq, hpq, false_and, or_false]
      | _ => simp only [kindIdx, encB, List.cons_append, List.nil_append]; rw [nlex_cons_iff]; simp
    | max x1 y1 =>
      cases B with
      | succ m => exact absurd rfl (nb m)
      | max x2 y2 => exact children x1 y1 x2 y2 (fun ⟨h1, h2⟩ => hAB (by rw [h1, h2])) (Nat.lt_of_lt_of_le (sz_max_sum _ _) sa)
      | _ => simp only [kindIdx, encB, List.cons_append, List.nil_append]; rw [nlex_cons_iff]; simp
    | imax x1 y1 =>
      cases B with
      | succ m => exact absurd rfl (nb m)
      | imax x2 y2 => exact children x1 y1 x2 y2 (fun ⟨h1, h2⟩ => hAB (by rw [h1, h2])) (Nat.lt_of_lt_of_le (sz_imax_sum _ _) sa)
      | _ => simp only [kindIdx, encB, List.cons_append, List.nil_append]; rw [nlex_cons_iff]; simp
termination_by sizeOf a
decreasing_by
  all_goals first
    | exact Nat.lt_of_le_of_lt (Nat.le_add_right _ _) ‹_›
    | exact Nat.lt_of_le_of_lt (Nat.le_add_left _ _) ‹_›


/-! ## Floor 1: `normLt` is a strict total order -/

/-- Floor 1a: `normLt` is irreflexive. -/
theorem normLt_irrefl (a : Level) : normLt a a = false := by
  cases h : normLt a a
  · rfl
  · exact absurd ((normLt_iff a a).1 h) (nlex_irrefl _)

/-- Floor 1b: `normLt` is transitive. -/
theorem normLt_trans {a b c : Level} : normLt a b = true → normLt b c = true → normLt a c = true :=
  fun h1 h2 => (normLt_iff a c).2 (nlex_trans ((normLt_iff a b).1 h1) ((normLt_iff b c).1 h2))

/-- Floor 1c: `normLt` is total up to equality, so incomparability is equality. -/
theorem normLt_total {a b : Level} : normLt a b = false → normLt b a = false → a = b := by
  intro h1 h2
  apply enc_inj
  apply nlex_trichotomy
  · intro h; rw [(normLt_iff a b).2 h] at h1; exact Bool.noConfusion h1
  · intro h; rw [(normLt_iff b a).2 h] at h2; exact Bool.noConfusion h2

/-! ## Floor 2: `normalize` preserves meaning -/

theorem eval_mkSuccN (σ : Nat → Nat) (l : Level) : ∀ k, eval σ (mkSuccN l k) = eval σ l + k
  | 0 => rfl
  | k + 1 => by show eval σ (mkSuccN l k) + 1 = _; rw [eval_mkSuccN σ l k]; rfl

theorem eval_toOffset (σ : Nat → Nat) (l : Level) :
    eval σ l = eval σ (toOffset l).1 + (toOffset l).2 := by
  conv => lhs; rw [← toOffset_spec l]
  exact eval_mkSuccN σ _ _

theorem eval_explicit (σ : Nat → Nat) : ∀ l : Level, isExplicit l = true → eval σ l = (toOffset l).2
  | .zero, _ => rfl
  | .succ l, h => by simp [isExplicit] at h; simp [eval, toOffset, eval_explicit σ l h]
  | .param _, h | .max .., h | .imax .., h => by simp [isExplicit] at h

theorem eval_mkMax2 (σ : Nat → Nat) (l1 l2 : Level) :
    eval σ (mkMax2 l1 l2) = Nat.max (eval σ l1) (eval σ l2) := by
  unfold mkMax2
  split
  · rename_i h
    simp only [Bool.and_eq_true] at h
    rw [eval_explicit σ l1 h.1, eval_explicit σ l2 h.2]
    split
    · rename_i hge
      rw [eval_explicit σ _ h.1]; exact (Nat.max_eq_left hge).symm
    · rename_i hlt
      rw [eval_explicit σ _ h.2]; exact (Nat.max_eq_right (Nat.le_of_lt (Nat.lt_of_not_le hlt))).symm
  split
  · rename_i h; simp only [beq_iff_eq] at h; subst h; exact (nmax_self _).symm
  split
  · rename_i h; simp only [beq_iff_eq] at h; subst h; exact (Nat.zero_max _).symm
  split
  · rename_i h; simp only [beq_iff_eq] at h; subst h; exact (Nat.max_zero _).symm
  split
  · rename_i h
    unfold isMaxWith at h
    split at h
    · rename_i a b
      simp at h
      rcases h with h | h <;> subst h <;> simp only [eval] <;> mx_eq
    · simp at h
  split
  · rename_i h
    unfold isMaxWith at h
    split at h
    · rename_i a b
      simp at h
      rcases h with h | h <;> subst h <;> simp only [eval] <;> mx_eq
    · simp at h
  split
  · rename_i h
    simp at h
    have e1 := eval_toOffset σ l1
    have e2 := eval_toOffset σ l2
    rw [h] at e1
    split
    · rename_i hgt
      exact (Nat.max_eq_left (by rw [e1, e2]; exact Nat.add_le_add_left (Nat.le_of_lt hgt) _)).symm
    · rename_i hle
      exact (Nat.max_eq_right (by rw [e1, e2]; exact Nat.add_le_add_left (Nat.not_lt.1 hle) _)).symm
  · rfl

/-- `imax` semantics, as in `eval` and Lean's `Nat.imax`. -/
def imaxN (a b : Nat) : Nat := if b = 0 then 0 else Nat.max a b

theorem eval_mkImax (σ : Nat → Nat) (l1 l2 : Level) :
    eval σ (mkImax l1 l2) = imaxN (eval σ l1) (eval σ l2) := by
  unfold mkImax imaxN
  split
  · rename_i h
    have := (isNotZero_iff l2).1 h σ
    simp [eval_mkMax2, this]
  split
  · rename_i h; simp at h; subst h; simp [eval]
  split
  · rename_i h
    simp only [Bool.or_eq_true, beq_iff_eq] at h
    by_cases hx : eval σ l2 = 0
    · simp only [hx, ↓reduceIte]
    · simp only [hx, ↓reduceIte]
      refine (Nat.max_eq_right ?_).symm
      rcases h with h | h <;> subst h
      · exact Nat.zero_le _
      · exact Nat.pos_of_ne_zero hx
  split
  · rename_i h; simp only [beq_iff_eq] at h; subst h
    by_cases hx : eval σ l1 = 0
    · simp only [hx, ↓reduceIte]
    · simp only [hx, ↓reduceIte]; exact (nmax_self _).symm
  · rfl

/-- Maximum of the values of a list of levels (0 for the empty list). -/
def listMax (σ : Nat → Nat) : List Level → Nat
  | [] => 0
  | x :: xs => Nat.max (eval σ x) (listMax σ xs)

theorem listMax_le_iff (σ : Nat → Nat) (m : Nat) :
    ∀ xs : List Level, listMax σ xs ≤ m ↔ ∀ x ∈ xs, eval σ x ≤ m
  | [] => by simp [listMax]
  | x :: xs => by
      simp only [listMax, List.mem_cons, forall_eq_or_imp, Nat.max_le, listMax_le_iff σ m xs]

theorem le_listMax (σ : Nat → Nat) {x : Level} {xs : List Level} (h : x ∈ xs) :
    eval σ x ≤ listMax σ xs :=
  (listMax_le_iff σ _ xs).1 (Nat.le_refl _) x h

/-- Two lists with the same upper bounds have the same maximum. -/
theorem listMax_eq_of_bounds (σ : Nat → Nat) {xs ys : List Level}
    (h : ∀ m, (∀ x ∈ xs, eval σ x ≤ m) ↔ (∀ y ∈ ys, eval σ y ≤ m)) :
    listMax σ xs = listMax σ ys := by
  apply Nat.le_antisymm
  · rw [listMax_le_iff, h, ← listMax_le_iff]; exact Nat.le_refl _
  · rw [listMax_le_iff, ← h, ← listMax_le_iff]; exact Nat.le_refl _

theorem listMax_perm (σ : Nat → Nat) {xs ys : List Level} (p : xs.Perm ys) :
    listMax σ xs = listMax σ ys :=
  listMax_eq_of_bounds σ fun _ => ⟨fun h y hy => h y (p.mem_iff.2 hy), fun h x hx => h x (p.mem_iff.1 hx)⟩

theorem listMax_append (σ : Nat → Nat) (xs ys : List Level) :
    listMax σ (xs ++ ys) = Nat.max (listMax σ xs) (listMax σ ys) := by
  induction xs with
  | nil => simp [listMax]
  | cons x xs ih => simp only [List.cons_append, listMax, ih]; exact (Nat.max_assoc _ _ _).symm

theorem eval_mkMaxList (σ : Nat → Nat) : ∀ xs : List Level, eval σ (mkMaxList xs) = listMax σ xs
  | [] => rfl
  | [a] => by simp [mkMaxList, listMax]
  | a :: b :: rest => by
      have e : mkMaxList (a :: b :: rest) = mkMax2 a (mkMaxList (b :: rest)) := by simp [mkMaxList]
      rw [e, eval_mkMax2, eval_mkMaxList σ (b :: rest)]
      rfl

theorem eval_maxArgs (σ : Nat → Nat) : ∀ l : Level, listMax σ (maxArgs l) = eval σ l
  | .max a b => by rw [maxArgs, listMax_append, eval_maxArgs σ a, eval_maxArgs σ b]; rfl
  | .zero | .succ _ | .imax .. | .param _ => by simp [maxArgs, listMax]

theorem maxArgs_ne_nil : ∀ l : Level, maxArgs l ≠ []
  | .max a _ => by simp [maxArgs, maxArgs_ne_nil a]
  | .zero | .succ _ | .imax .. | .param _ => by simp [maxArgs]

theorem eval_lt_of_same_base (σ : Nat → Nat) {x y : Level} (hb : (toOffset x).1 = (toOffset y).1)
    (ho : (toOffset x).2 ≤ (toOffset y).2) : eval σ x ≤ eval σ y := by
  rw [eval_toOffset σ x, eval_toOffset σ y, hb]; exact Nat.add_le_add_left ho _

theorem dedup_go_spec (σ : Nat → Nat) :
    ∀ (cs : List Level) (h : Level) (t : List Level), 
      listMax σ (dedup.go (h :: t) (toOffset h) cs) = Nat.max (eval σ h) (Nat.max (listMax σ t) (listMax σ cs))
  | [], h, t => by
      simp only [dedup.go]
      rw [listMax_perm σ (List.reverse_perm _)]
      simp only [listMax]; mx_eq
  | c :: cs, h, t => by
      simp only [dedup.go]
      split
      · rename_i hb
        simp at hb
        split
        · rename_i ho
          rw [List.tail_cons, dedup_go_spec σ cs c t]
          have := eval_lt_of_same_base σ hb (Nat.le_of_lt ho)
          simp only [listMax]; mx_eq
        · rename_i ho
          rw [dedup_go_spec σ cs h t]
          have := eval_lt_of_same_base σ hb.symm (Nat.not_lt.1 ho)
          simp only [listMax]; mx_eq
      · rw [dedup_go_spec σ cs c (h :: t)]
        simp only [listMax]; mx_eq

theorem listMax_dedup (σ : Nat → Nat) : ∀ xs : List Level, listMax σ (dedup xs) = listMax σ xs
  | [] => rfl
  | a :: as => by
      rw [dedup, dedup_go_spec]
      simp only [listMax]; mx_eq

theorem dedup_ne_nil : ∀ {xs : List Level}, xs ≠ [] → dedup xs ≠ []
  | a :: as, _ => by
      rw [dedup]
      exact go_ne _ _ _ (by simp)
where
  go_ne : ∀ (cs acc : List Level) (prev : Level × Nat), acc ≠ [] → dedup.go acc prev cs ≠ []
    | [], acc, _, h => by simpa [dedup.go] using h
    | c :: cs, acc, prev, h => by
        simp only [dedup.go]
        split
        · split
          · exact go_ne cs _ _ (by simp)
          · exact go_ne cs _ _ h
        · exact go_ne cs _ _ (by simp)

theorem mem_takeWhile_pred {p : Level → Bool} : ∀ {l : List Level} {x : Level},
    x ∈ l.takeWhile p → p x = true
  | [], _, h => by simp at h
  | y :: ys, x, h => by
      simp only [List.takeWhile] at h
      split at h
      · rename_i hy
        simp only [List.mem_cons] at h
        rcases h with h | h
        · subst h; exact hy
        · exact mem_takeWhile_pred h
      · simp at h

theorem toOffset_explicit : ∀ {x : Level}, isExplicit x = true → (toOffset x).1 = .zero
  | .zero, _ => rfl
  | .succ x, h => by simp [isExplicit] at h; simp [toOffset, toOffset_explicit h]
  | .param _, h | .max .., h | .imax .., h => by simp [isExplicit] at h

/-- Between explicit universes, `normLt` compares offsets. -/
theorem off_le_of_not_normLt {x m : Level} (hx : isExplicit x = true) (hm : isExplicit m = true)
    (h : normLt m x = false) : (toOffset x).2 ≤ (toOffset m).2 := by
  have h' : ¬ NLex (enc m) (enc x) := fun hl => by rw [(normLt_iff m x).2 hl] at h; exact Bool.noConfusion h
  rw [enc_eq m, enc_eq x, toOffset_explicit hx, toOffset_explicit hm] at h'
  simp only [encB, List.cons_append, List.nil_append, nlex_cons_iff, Nat.lt_irrefl, false_or,
    true_and, not_nlex_nil, and_false, or_false] at h'
  exact Nat.not_lt.1 h'

theorem eval_ge_off (σ : Nat → Nat) (x : Level) : (toOffset x).2 ≤ eval σ x := by
  rw [eval_toOffset σ x]; exact Nat.le_add_left _ _

theorem listMax_dropExplicit (σ : Nat → Nat) (args : List Level)
    (hs : args.Pairwise (fun a b => normLt b a = false)) :
    listMax σ (dropExplicit args) = listMax σ args ∧ (args ≠ [] → dropExplicit args ≠ []) := by
  unfold dropExplicit
  split
  · exact ⟨rfl, id⟩
  · rename_i m r heq
    have hex : args.takeWhile isExplicit = r.reverse ++ [m] := by
      rw [← List.reverse_reverse (args.takeWhile isExplicit), heq]; simp
    have hsplit : args = r.reverse ++ [m] ++ args.dropWhile isExplicit := by
      rw [← hex, List.takeWhile_append_dropWhile]
    have expl : ∀ x ∈ r.reverse ++ [m], isExplicit x = true := fun x hx =>
      mem_takeWhile_pred (by rw [hex]; exact hx)
    have hm : isExplicit m = true := expl m (by simp)
    -- Every leading explicit universe is at most `m`.
    have dom : ∀ x ∈ r.reverse ++ [m], eval σ x ≤ eval σ m := by
      intro x hx
      rw [eval_explicit σ x (expl x hx), eval_explicit σ m hm]
      simp only [List.mem_append, List.mem_singleton] at hx
      rcases hx with hx | hx
      · have hp := hs
        rw [hsplit, List.pairwise_append, List.pairwise_append] at hp
        exact off_le_of_not_normLt (expl x (by simp [hx])) hm (hp.1.2.2 x hx m (by simp))
      · subst hx; exact Nat.le_refl _
    have memargs : ∀ y, y ∈ args ↔ y ∈ r.reverse ++ [m] ∨ y ∈ args.dropWhile isExplicit := by
      intro y; conv => lhs; rw [hsplit]
      simp [List.mem_append, or_assoc]
    dsimp only
    split
    · rename_i hany
      obtain ⟨a, ha, hge⟩ := List.any_eq_true.1 hany
      simp only [decide_eq_true_eq] at hge
      refine ⟨listMax_eq_of_bounds σ fun M => ⟨fun h y hy => ?_, fun h y hy => h y ((memargs y).2 (Or.inr hy))⟩,
        fun _ => List.ne_nil_of_mem ha⟩
      rcases (memargs y).1 hy with hy | hy
      · have hy' := dom y hy
        rw [eval_explicit σ m hm] at hy'
        exact Nat.le_trans hy' (Nat.le_trans hge (Nat.le_trans (eval_ge_off σ a) (h a ha)))
      · exact h y hy
    · refine ⟨listMax_eq_of_bounds σ fun M => ⟨fun h y hy => ?_, fun h y hy => ?_⟩, fun _ => by simp⟩
      · rcases (memargs y).1 hy with hy | hy
        · exact Nat.le_trans (dom y hy) (h m (by simp))
        · exact h y (by simp [hy])
      · simp only [List.mem_cons] at hy
        rcases hy with hy | hy
        · subst hy; exact h _ ((memargs _).2 (Or.inl (by simp)))
        · exact h y ((memargs y).2 (Or.inr hy))

theorem listMax_map_succ (σ : Nat → Nat) (k : Nat) :
    ∀ {xs : List Level}, xs ≠ [] → listMax σ (xs.map (mkSuccN · k)) = listMax σ xs + k
  | [x], _ => by simp [listMax, eval_mkSuccN]
  | x :: y :: ys, _ => by
      simp only [List.map_cons, listMax] at *
      have := listMax_map_succ σ k (xs := y :: ys) (by simp)
      simp only [List.map_cons, listMax] at this
      rw [this, eval_mkSuccN]
      exact Nat.add_max_add_right _ _ _

theorem eval_normalize {sort : List Level → List Level} (hs : SortSpec sort) (σ : Nat → Nat)
    (l : Level) : eval σ (normalize sort l) = eval σ l := by
  rw [normalize]
  have hl := sizeOf_toOffset_fst l
  have el := eval_toOffset σ l
  split
  · rename_i a b heq
    rw [heq] at hl el
    have sa : sizeOf a < sizeOf l := Nat.lt_of_lt_of_le (sz_imax_l _ _) hl
    have sb : sizeOf b < sizeOf l := Nat.lt_of_lt_of_le (sz_imax_r _ _) hl
    rw [eval_mkSuccN, eval_mkImax, eval_normalize hs σ a, eval_normalize hs σ b, el]
    simp [eval, imaxN]
  · rename_i a b heq
    rw [heq] at hl el
    have ih : ∀ x ∈ maxArgs (.max a b), eval σ (normalize sort x) = eval σ x := by
      intro x hx
      have sx : sizeOf x < sizeOf l := by
        simp only [maxArgs, List.mem_append] at hx
        rcases hx with hx | hx
        · exact Nat.lt_of_le_of_lt (sizeOf_mem_maxArgs hx) (Nat.lt_of_lt_of_le (sz_max_l _ _) hl)
        · exact Nat.lt_of_le_of_lt (sizeOf_mem_maxArgs hx) (Nat.lt_of_lt_of_le (sz_max_r _ _) hl)
      exact eval_normalize hs σ x
    -- the flattened, normalized arguments have the same upper bounds as the original ones
    have flat : ∀ M, (∀ y ∈ (maxArgs (.max a b)).attach.flatMap
        (fun x => maxArgs (normalize sort x.1)), eval σ y ≤ M) ↔
        (∀ x ∈ maxArgs (.max a b), eval σ x ≤ M) := by
      intro M
      simp only [List.mem_flatMap, List.mem_attach, true_and, Subtype.exists, forall_exists_index]
      constructor
      · intro h x hx
        rw [← ih x hx, ← eval_maxArgs σ (normalize sort x), listMax_le_iff]
        exact fun y hy => h y x hx hy
      · intro h y x hx hy
        have := le_listMax σ hy
        rw [eval_maxArgs, ih x hx] at this
        exact Nat.le_trans this (h x hx)
    dsimp only
    obtain ⟨hperm, hsorted⟩ := hs ((maxArgs (.max a b)).attach.flatMap
      (fun x => maxArgs (normalize sort x.1)))
    have hF : (maxArgs (.max a b)).attach.flatMap (fun x => maxArgs (normalize sort x.1)) ≠ [] := by
      obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ (maxArgs_ne_nil (.max a b))
      obtain ⟨y, hy⟩ := List.exists_mem_of_ne_nil _ (maxArgs_ne_nil (normalize sort x))
      exact List.ne_nil_of_mem (List.mem_flatMap.2 ⟨⟨x, hx⟩, List.mem_attach _ _, hy⟩)
    have hA : sort ((maxArgs (.max a b)).attach.flatMap (fun x => maxArgs (normalize sort x.1))) ≠ [] :=
      fun h => hF (List.Perm.eq_nil (h ▸ hperm).symm)
    have dE := listMax_dropExplicit σ _ hsorted
    rw [eval_mkMaxList, listMax_map_succ σ _ (dedup_ne_nil (dE.2 hA)), listMax_dedup, dE.1,
      listMax_perm σ hperm, listMax_eq_of_bounds σ (ys := maxArgs (.max a b)) flat, eval_maxArgs, el]
  · rfl
termination_by sizeOf l
decreasing_by all_goals (simp_wf; assumption)

theorem imax_le_of (σ : Nat → Nat) {a b : Level} {x : Nat} (ha : eval σ a ≤ x) (hb : eval σ b ≤ x) :
    eval σ (.imax a b) ≤ x := by
  show (if eval σ b = 0 then 0 else Nat.max (eval σ a) (eval σ b)) ≤ x
  split
  · exact Nat.zero_le _
  · exact Nat.max_le.2 ⟨ha, hb⟩

theorem le_imax_of (σ : Nat → Nat) {a b : Level} {x : Nat} (h : x ≤ eval σ b) :
    x ≤ eval σ (.imax a b) := by
  show x ≤ if eval σ b = 0 then 0 else Nat.max (eval σ a) (eval σ b)
  split
  · rename_i hb; rw [hb] at h; exact h
  · exact Nat.le_trans h (Nat.le_max_right _ _)

-- Closes the final match of `is_geq_core` (the `imax` cases and the offset comparison), given
-- `ih` (soundness at lower fuel), `h` (the match evaluated to `true`), `σ`, `l1`, `l2`.
set_option hygiene false in
macro "geq_tail" : tactic => `(tactic| (
  have e1 := eval_toOffset σ l1
  have e2 := eval_toOffset σ l2
  split at h
  all_goals first
    | (simp only [Bool.and_eq_true] at h
       exact imax_le_of σ (ih _ _ h.1 σ) (ih _ _ h.2 σ))
    | (exact le_imax_of σ (ih _ _ h σ))
    | (try dsimp only at h
       split at h
       · rename_i hb
         simp only [Bool.or_eq_true, beq_iff_eq] at hb
         simp only [decide_eq_true_eq] at h
         rcases hb with hb | hb
         · rw [hb] at e1; rw [e1, e2]; exact Nat.add_le_add_left h _
         · rw [hb] at e2; rw [e1, e2]
           exact Nat.le_trans (Nat.add_le_add_left h _) (Nat.add_le_add_right (Nat.zero_le _) _)
       · split at h
         · rename_i ho
           have := ih _ _ h σ
           simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at ho
           rw [e1, e2, ho.1]; exact Nat.add_le_add_right this _
         · simp at h)))

/-! ## Floor 3: `is_geq` is sound -/

theorem isGeqCore_sound {sort : List Level → List Level} (n : Nat)
    (ih : ∀ l1 l2, isGeq sort n l1 l2 = true → ∀ σ, eval σ l2 ≤ eval σ l1)
    (l1 l2 : Level) (h : isGeq.isGeqCore sort n l1 l2 = true) (σ : Nat → Nat) :
    eval σ l2 ≤ eval σ l1 := by
  unfold isGeq.isGeqCore at h
  split at h
  · rename_i h0
    simp only [Bool.or_eq_true, beq_iff_eq] at h0
    rcases h0 with h0 | h0
    · subst h0; exact Nat.le_refl _
    · subst h0; exact Nat.zero_le _
  split at h
  · simp only [Bool.and_eq_true] at h
    have := ih _ _ h.1 σ; have := ih _ _ h.2 σ
    simp only [eval]; mx_le
  split at h
  · rename_i a b _
    split at h
    · rename_i hm
      simp only [Bool.or_eq_true] at hm
      simp only [eval]
      rcases hm with hm | hm <;> have := ih _ _ hm σ <;> mx_le
    · generalize Level.max a b = l1 at h ⊢
      geq_tail
  · simp only [Bool.false_eq_true, ite_false] at h
    geq_tail

theorem isGeq_sound {sort : List Level → List Level} (hs : SortSpec sort) :
    ∀ (n : Nat) {l1 l2 : Level}, isGeq sort n l1 l2 = true → ∀ σ, eval σ l2 ≤ eval σ l1
  | 0, _, _, h => by simp [isGeq] at h
  | n + 1, l1, l2, h => by
      intro σ
      simp only [isGeq] at h
      have := isGeqCore_sound n (fun a b hab => isGeq_sound hs n hab) _ _ h σ
      rwa [eval_normalize hs, eval_normalize hs] at this

