/-
Deciding universe-level equality, with `imax`, on the kernel's patched normalizer.

`is_equivalent l1 l2 = (l1 == l2 || normalize l1 == normalize l2)` (src/kernel/level.cpp at
470d5ce, receipt K095) is sound (Formalization/Kernel/LevelNormalize.lean) and incomplete at the
pin: `normalize`'s imax case returns `mk_imax`'s result without normalizing it again, so `imax u 3`
and `max u 3` get different normal forms (leanprover/lean4#12747;
reports/2026-10-02-normalize-completeness.md). This file proves the patch proposed there, and a
decision procedure built on it.

`normalizePatched` differs from `Formalization.Kernel.LevelGeq.normalize` in one place: when
`mk_imax` returns a `max`, its arguments (already normal forms) go through the same
sort-subsume-deduplicate step as the max case (`maxCore`), with the outer offset pushed inside.
The recursion stays structural. reports/normalize/normalize.patch is the C++ counterpart.

Proved, for every sort meeting `std::sort`'s postcondition:

* `complete_imaxNZ`: on levels in which every `imax` has a right side that `is_not_zero` accepts
  (the fragment of #12747), the patched `is_equivalent` is complete.
* `equiv_iff_caseSplit`: two levels are equal under every assignment iff their patched normal
  forms agree after substituting, for each zero pattern `z`, `0` for the parameters `z` marks and
  `succ p` for the others.
* `decideEq_iff`: `decideEq` (the patched `is_equivalent`, then the case split over the zero
  patterns of the parameters that occur) answers true iff the two levels are equal under every
  assignment. Sound and complete for all levels, with `imax` as in Lean's `Nat.imax`. The case
  split costs `2^n` normalizations for `n` parameter occurrences and is needed only when the
  structural check fails. The patched `is_equivalent` alone is not complete: `imax (max u 1) u`
  and `u` are equal with different normal forms (checked below).

Floors, all paid (stated in Blueprint/Kernel/LevelNormalizeComplete.lean, which this file
replaces; no statement changed):
1. `eval_normalizePatched`: the patch preserves meaning.
2. `imaxFree_canonical`: two equal levels whose patched normal forms are imax-free have the same
   patched normal form. From
   2a. `canon_of_imaxFree`: an imax-free patched normal form is `mk_max` of a `Canon` list
       (atoms, strictly sorted, distinct bases, an explicit universe only when it dominates);
   2b. `canon_eq_of_listMax`: a `Canon` list is determined by its max-plus function.
3. `imaxFree_normalizePatched`: if every imax guard is never zero or always zero, the patched
   normal form is imax-free; an always-zero level normalizes to `zero`.

Modelling as in LevelGeq.lean: `std::sort` abstracted by its postcondition (the `K` versions fix
the insertion sort, which meets it), parameter names `Nat`, metavariables omitted. What is
proved is the mirror; the C++ patch has not been compiled.

Crux record (CONTRACT.md). Hard step: canonicity (floor 2). Disposition: proved. 2a by
induction: when the output is imax-free, so is every argument the max case was given (`dedup`
keeps a representative of every base, `dropExplicit` drops only explicit universes, `mk_max`
drops only what another argument covers), so every subterm's normal form is a right-nested
`max` of a canonical list (`maxArgs_mkMaxList_canon`), and the max case only ever sorts atoms,
where `is_norm_lt` is lexicographic order on (base rank, offset) (`atom_normLt`). 2b by reading
off each parameter's offset at an assignment that sends it above every offset, and the constant
at the all-zero assignment. The case split's hard step, that a zero pattern decides every guard,
is proved by `eval_eq_zero_iff_of_pattern`. No `omega` (tests/KernelExposure.lean).
-/
import Formalization.Kernel.LevelNormalize

namespace Formalization.Kernel.LevelEquivDecide

open Formalization.Kernel.Level (Level eval isNotZero isNotZero_iff)
open Formalization.Kernel.LevelGeq
open Formalization.Kernel.LevelNormalize (isort isort_spec)

/-- The max case of `normalize`, from the sort on: sort, explicit-universe subsumption,
deduplication by base, the outer offset pushed onto every argument, and `mk_max`. -/
def maxCore (sort : List Level → List Level) (args : List Level) (k : Nat) : Level :=
  mkMaxList ((dedup (dropExplicit (sort args))).map (mkSuccN · k))

/-- `normalize` with the proposed patch: a `max` returned by `mk_imax` is renormalized through
`maxCore` instead of being returned as is. -/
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

/-- `is_equivalent` over a given normalizer. -/
def isEquivalent (nf : Level → Level) (l1 l2 : Level) : Bool := l1 == l2 || nf l1 == nf l2

/-- No `imax` node. -/
def imaxFree : Level → Bool
  | .imax .. => false
  | .succ l => imaxFree l
  | .max a b => imaxFree a && imaxFree b
  | _ => true

/-- Every `imax` has a right side that `is_not_zero` accepts (never zero, by `isNotZero_iff`). -/
def imaxNZ : Level → Bool
  | .imax a b => isNotZero b && imaxNZ a && imaxNZ b
  | .succ l => imaxNZ l
  | .max a b => imaxNZ a && imaxNZ b
  | _ => true

/-- Every `imax` has a right side that is never zero or always zero. -/
def ImaxDecided : Level → Prop
  | .imax a b => ((∀ σ, eval σ b ≠ 0) ∨ (∀ σ, eval σ b = 0)) ∧ ImaxDecided a ∧ ImaxDecided b
  | .succ l => ImaxDecided l
  | .max a b => ImaxDecided a ∧ ImaxDecided b
  | _ => True

/-- Substitution for a zero pattern: parameters marked by `z` become `0`, the others `succ p`. -/
def substZ (z : Nat → Bool) : Level → Level
  | .param p => if z p then .zero else .succ (.param p)
  | .succ l => .succ (substZ z l)
  | .max a b => .max (substZ z a) (substZ z b)
  | .imax a b => .imax (substZ z a) (substZ z b)
  | .zero => .zero

/-! ## Floors -/

theorem eval_maxCore {sort : List Level → List Level} (hs : SortSpec sort) (σ : Nat → Nat)
    {args : List Level} (hne : args ≠ []) (k : Nat) :
    eval σ (maxCore sort args k) = listMax σ args + k := by
  obtain ⟨hperm, hsorted⟩ := hs args
  have hA : sort args ≠ [] := fun h => hne (List.Perm.eq_nil (h ▸ hperm).symm)
  have dE := listMax_dropExplicit σ _ hsorted
  rw [maxCore, eval_mkMaxList, listMax_map_succ σ _ (dedup_ne_nil (dE.2 hA)), listMax_dedup, dE.1,
    listMax_perm σ hperm]

/-- Floor 1, paid. The patch preserves meaning. -/
theorem eval_normalizePatched {sort : List Level → List Level} (hs : SortSpec sort)
    (σ : Nat → Nat) (l : Level) : eval σ (normalizePatched sort l) = eval σ l := by
  rw [normalizePatched]
  have hl := sizeOf_toOffset_fst l
  have el := eval_toOffset σ l
  split
  · rename_i a b heq
    rw [heq] at hl el
    have sa : sizeOf a < sizeOf l := Nat.lt_of_lt_of_le (sz_imax_l _ _) hl
    have sb : sizeOf b < sizeOf l := Nat.lt_of_lt_of_le (sz_imax_r _ _) hl
    have hm := eval_mkImax σ (normalizePatched sort a) (normalizePatched sort b)
    rw [eval_normalizePatched hs σ a, eval_normalizePatched hs σ b] at hm
    have target : eval σ (mkImax (normalizePatched sort a) (normalizePatched sort b)) + (toOffset l).2
        = eval σ l := by
      rw [hm, el]; simp [eval, imaxN]
    split
    · rename_i m x y hmx
      rw [eval_maxCore hs σ (maxArgs_ne_nil _), eval_maxArgs, ← target, hmx]
    · rw [eval_mkSuccN, target]
  · rename_i a b heq
    rw [heq] at hl el
    have ih : ∀ x ∈ maxArgs (.max a b), eval σ (normalizePatched sort x) = eval σ x := by
      intro x hx
      have sx : sizeOf x < sizeOf l := by
        simp only [maxArgs, List.mem_append] at hx
        rcases hx with hx | hx
        · exact Nat.lt_of_le_of_lt (sizeOf_mem_maxArgs hx) (Nat.lt_of_lt_of_le (sz_max_l _ _) hl)
        · exact Nat.lt_of_le_of_lt (sizeOf_mem_maxArgs hx) (Nat.lt_of_lt_of_le (sz_max_r _ _) hl)
      exact eval_normalizePatched hs σ x
    have flat : ∀ M, (∀ y ∈ (maxArgs (.max a b)).attach.flatMap
        (fun x => maxArgs (normalizePatched sort x.1)), eval σ y ≤ M) ↔
        (∀ x ∈ maxArgs (.max a b), eval σ x ≤ M) := by
      intro M
      simp only [List.mem_flatMap, List.mem_attach, true_and, Subtype.exists, forall_exists_index]
      constructor
      · intro h x hx
        rw [← ih x hx, ← eval_maxArgs σ (normalizePatched sort x), listMax_le_iff]
        exact fun y hy => h y x hx hy
      · intro h y x hx hy
        have := le_listMax σ hy
        rw [eval_maxArgs, ih x hx] at this
        exact Nat.le_trans this (h x hx)
    have hF : (maxArgs (.max a b)).attach.flatMap
        (fun x => maxArgs (normalizePatched sort x.1)) ≠ [] := by
      obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ (maxArgs_ne_nil (.max a b))
      obtain ⟨y, hy⟩ := List.exists_mem_of_ne_nil _ (maxArgs_ne_nil (normalizePatched sort x))
      exact List.ne_nil_of_mem (List.mem_flatMap.2 ⟨⟨x, hx⟩, List.mem_attach _ _, hy⟩)
    rw [eval_maxCore hs σ hF, listMax_eq_of_bounds σ (ys := maxArgs (.max a b)) flat, eval_maxArgs, el]
  · rfl
termination_by sizeOf l
decreasing_by all_goals (simp_wf; assumption)


/-! The shape of a canonical normal form (floor 2). -/

/-- A max-plus atom: `succ^k zero` or `succ^k (param p)`. -/
def isAtom (x : Level) : Bool :=
  match (toOffset x).1 with
  | .zero | .param _ => true
  | _ => false

/-- The shape of an imax-free normal form, as the argument list of `mk_max`: atoms, strictly
sorted by `is_norm_lt`, with distinct bases, and an explicit universe only when it exceeds every
other offset. -/
structure Canon (xs : List Level) : Prop where
  ne : xs ≠ []
  atoms : ∀ x ∈ xs, isAtom x = true
  sorted : xs.Pairwise (fun a b => normLt a b = true)
  bases : xs.Pairwise (fun a b => (toOffset a).1 ≠ (toOffset b).1)
  explicit_dominates : ∀ x ∈ xs, ∀ y ∈ xs, isExplicit x = true → x ≠ y →
    (toOffset y).2 < (toOffset x).2


/-! Floor 3: decided imax guards leave no imax in the patched normal form. -/

theorem imaxFree_mkSuccN (l : Level) : ∀ k, imaxFree (mkSuccN l k) = imaxFree l
  | 0 => rfl
  | k + 1 => by simp [mkSuccN, imaxFree, imaxFree_mkSuccN l k]

theorem imaxFree_toOffset (l : Level) : imaxFree (toOffset l).1 = imaxFree l := by
  conv => rhs; rw [← toOffset_spec l]
  rw [imaxFree_mkSuccN]

theorem imaxDecided_toOffset : ∀ {l : Level}, ImaxDecided l → ImaxDecided (toOffset l).1
  | .succ l, h => imaxDecided_toOffset (l := l) h
  | .zero, h | .param _, h | .max .., h | .imax .., h => h

theorem imaxFree_of_mem_maxArgs : ∀ {l x : Level}, imaxFree l = true → x ∈ maxArgs l →
    imaxFree x = true
  | .max a b, x, h, hx => by
      simp only [imaxFree, Bool.and_eq_true] at h
      simp only [maxArgs, List.mem_append] at hx
      rcases hx with hx | hx
      · exact imaxFree_of_mem_maxArgs h.1 hx
      · exact imaxFree_of_mem_maxArgs h.2 hx
  | .zero, x, h, hx | .param _, x, h, hx | .succ _, x, h, hx | .imax .., x, h, hx => by
      simp only [maxArgs, List.mem_singleton] at hx
      subst hx; exact h

theorem imaxDecided_of_mem_maxArgs : ∀ {l x : Level}, ImaxDecided l → x ∈ maxArgs l →
    ImaxDecided x
  | .max a b, x, h, hx => by
      simp only [maxArgs, List.mem_append] at hx
      rcases hx with hx | hx
      · exact imaxDecided_of_mem_maxArgs h.1 hx
      · exact imaxDecided_of_mem_maxArgs h.2 hx
  | .zero, x, h, hx | .param _, x, h, hx | .succ _, x, h, hx | .imax .., x, h, hx => by
      simp only [maxArgs, List.mem_singleton] at hx
      subst hx; exact h

theorem mkMax2_cases (a b : Level) :
    mkMax2 a b = a ∨ mkMax2 a b = b ∨ mkMax2 a b = .max a b := by
  unfold mkMax2
  repeat' split
  all_goals first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl)

theorem imaxFree_mkMax2 {a b : Level} (ha : imaxFree a = true) (hb : imaxFree b = true) :
    imaxFree (mkMax2 a b) = true := by
  rcases mkMax2_cases a b with h | h | h <;> rw [h]
  · exact ha
  · exact hb
  · simp [imaxFree, ha, hb]

theorem imaxFree_mkMaxList : ∀ {xs : List Level}, (∀ x ∈ xs, imaxFree x = true) →
    imaxFree (mkMaxList xs) = true
  | [], _ => rfl
  | [a], h => h a (by simp)
  | a :: b :: rest, h => by
      show imaxFree (mkMax2 a (mkMaxList (b :: rest))) = true
      exact imaxFree_mkMax2 (h a (by simp))
        (imaxFree_mkMaxList (fun x hx => h x (List.mem_cons_of_mem _ hx)))

theorem mem_dedup_go : ∀ (cs acc : List Level) (prev : Level × Nat) {y : Level},
    y ∈ dedup.go acc prev cs → y ∈ acc ∨ y ∈ cs
  | [], acc, _, y, h => by simp [dedup.go] at h; exact Or.inl h
  | c :: cs, acc, prev, y, h => by
      simp only [dedup.go] at h
      split at h
      · split at h
        · rcases mem_dedup_go cs _ _ h with h | h
          · rcases List.mem_cons.1 h with h | h
            · exact Or.inr (h ▸ List.mem_cons_self)
            · exact Or.inl (List.mem_of_mem_tail h)
          · exact Or.inr (List.mem_cons_of_mem _ h)
        · rcases mem_dedup_go cs _ _ h with h | h
          · exact Or.inl h
          · exact Or.inr (List.mem_cons_of_mem _ h)
      · rcases mem_dedup_go cs _ _ h with h | h
        · rcases List.mem_cons.1 h with h | h
          · exact Or.inr (h ▸ List.mem_cons_self)
          · exact Or.inl h
        · exact Or.inr (List.mem_cons_of_mem _ h)

theorem mem_dedup {xs : List Level} {y : Level} (h : y ∈ dedup xs) : y ∈ xs := by
  cases xs with
  | nil => simp [dedup] at h
  | cons a as =>
    rw [dedup] at h
    rcases mem_dedup_go as [a] _ h with h | h
    · simp at h; subst h; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ h

theorem mem_dropExplicit {args : List Level} {y : Level} (h : y ∈ dropExplicit args) :
    y ∈ args := by
  unfold dropExplicit at h
  split at h
  · exact h
  · rename_i m t hm
    have hmem : m ∈ args := by
      have : m ∈ (args.takeWhile isExplicit).reverse := by rw [hm]; exact List.mem_cons_self
      exact List.takeWhile_subset isExplicit (List.mem_reverse.1 this)
    have hrest : ∀ z ∈ args.dropWhile isExplicit, z ∈ args := fun z hz =>
      (List.dropWhile_suffix isExplicit).subset hz
    dsimp only at h
    split at h
    · exact hrest y h
    · rcases List.mem_cons.1 h with h | h
      · exact h ▸ hmem
      · exact hrest y h

theorem imaxFree_maxCore {sort : List Level → List Level} (hs : SortSpec sort) {args : List Level}
    (h : ∀ x ∈ args, imaxFree x = true) (k : Nat) : imaxFree (maxCore sort args k) = true := by
  apply imaxFree_mkMaxList
  intro x hx
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
  rw [imaxFree_mkSuccN]
  exact h y ((hs args).1.subset (mem_dropExplicit (mem_dedup hy)))

/-- An imax-free level that is zero under every assignment and is not a `max` is `zero`. -/
theorem eq_zero_of_always_zero : ∀ {x : Level}, imaxFree x = true → (∀ σ, eval σ x = 0) →
    (∀ a b, x ≠ .max a b) → x = .zero
  | .zero, _, _, _ => rfl
  | .param _, _, h, _ => absurd (h fun _ => 1) (by simp [eval])
  | .succ _, _, h, _ => absurd (h fun _ => 0) (by simp [eval])
  | .max a b, _, _, hm => absurd rfl (hm a b)
  | .imax .., hf, _, _ => by simp [imaxFree] at hf

theorem takeWhile_all {p : Level → Bool} : ∀ {xs : List Level}, (∀ x ∈ xs, p x = true) →
    xs.takeWhile p = xs
  | [], _ => rfl
  | a :: as, h => by
      rw [List.takeWhile_cons_of_pos (h a List.mem_cons_self),
        takeWhile_all (fun x hx => h x (List.mem_cons_of_mem _ hx))]

theorem dropWhile_all {p : Level → Bool} : ∀ {xs : List Level}, (∀ x ∈ xs, p x = true) →
    xs.dropWhile p = []
  | [], _ => rfl
  | a :: as, h => by
      rw [List.dropWhile_cons_of_pos (h a List.mem_cons_self),
        dropWhile_all (fun x hx => h x (List.mem_cons_of_mem _ hx))]

theorem dropExplicit_zeros {xs : List Level} (hz : ∀ x ∈ xs, x = .zero) (hne : xs ≠ []) :
    dropExplicit xs = [.zero] := by
  have hall : ∀ x ∈ xs, isExplicit x = true := fun x hx => by rw [hz x hx]; rfl
  have ht : xs.takeWhile isExplicit = xs := takeWhile_all hall
  have hd : xs.dropWhile isExplicit = [] := dropWhile_all hall
  unfold dropExplicit
  split
  · rename_i h; rw [ht] at h; exact absurd (List.reverse_eq_nil_iff.1 h) hne
  · rename_i m t h
    have hm : m = .zero := by
      have : m ∈ xs.reverse := by rw [← ht, h]; exact List.mem_cons_self
      exact hz m (List.mem_reverse.1 this)
    simp [hd, hm]

/-- Floor 3, paid, with the zero case its induction needs: decided imax guards leave no imax in
the patched normal form, and a level that is always zero normalizes to `zero`. -/
theorem imaxFree_normalizePatched_aux {sort : List Level → List Level} (hs : SortSpec sort)
    (l : Level) (h : ImaxDecided l) :
    imaxFree (normalizePatched sort l) = true ∧
      ((∀ σ, eval σ l = 0) → normalizePatched sort l = .zero) := by
  rw [normalizePatched]
  have hl := sizeOf_toOffset_fst l
  have hd := imaxDecided_toOffset h
  have el : ∀ σ, eval σ l = eval σ (toOffset l).1 + (toOffset l).2 := fun σ => eval_toOffset σ l
  split
  · rename_i a b heq
    rw [heq] at hl hd el
    have sa : sizeOf a < sizeOf l := Nat.lt_of_lt_of_le (sz_imax_l _ _) hl
    have sb : sizeOf b < sizeOf l := Nat.lt_of_lt_of_le (sz_imax_r _ _) hl
    obtain ⟨hguard, hda, hdb⟩ := hd
    have iha := imaxFree_normalizePatched_aux hs a hda
    have ihb := imaxFree_normalizePatched_aux hs b hdb
    have hbz : (∀ σ, eval σ l = 0) → ∀ σ, eval σ b = 0 := by
      intro hz σ
      have := hz σ
      rw [el σ] at this
      have h1 := Nat.eq_zero_of_add_eq_zero this
      have h1 := h1.1
      simp only [eval] at h1
      by_cases hb : eval σ b = 0
      · exact hb
      · simp only [hb, ite_false] at h1
        exact absurd (Formalization.Kernel.Level.nmax_eq_zero.1 h1).2 hb
    have hm : imaxFree (mkImax (normalizePatched sort a) (normalizePatched sort b)) = true ∧
        ((∀ σ, eval σ b = 0) →
          mkImax (normalizePatched sort a) (normalizePatched sort b) = .zero) := by
      rcases hguard with hnz | hz
      · have hnb : isNotZero (normalizePatched sort b) = true :=
          (isNotZero_iff _).2 (fun σ => by rw [eval_normalizePatched hs]; exact hnz σ)
        refine ⟨?_, fun hz => absurd (hz fun _ => 0) (hnz _)⟩
        simp only [mkImax, hnb, ite_true]
        exact imaxFree_mkMax2 iha.1 ihb.1
      · have hb0 := ihb.2 hz
        have : mkImax (normalizePatched sort a) (normalizePatched sort b) = .zero := by
          simp [mkImax, hb0, Formalization.Kernel.Level.isNotZero]
        exact ⟨by rw [this]; rfl, fun _ => this⟩
    split
    · rename_i m x y hmx
      rw [hmx] at hm
      refine ⟨imaxFree_maxCore hs (fun z hz => imaxFree_of_mem_maxArgs hm.1 hz) _, ?_⟩
      intro hz
      exact absurd (hm.2 (hbz hz)) (by simp)
    · refine ⟨by rw [imaxFree_mkSuccN]; exact hm.1, ?_⟩
      intro hz
      have hk : (toOffset l).2 = 0 := (Nat.eq_zero_of_add_eq_zero ((el fun _ => 0) ▸ hz _)).2
      rw [hk, hm.2 (hbz hz)]; rfl
  · rename_i a b heq
    rw [heq] at hl hd el
    have ih : ∀ x ∈ maxArgs (.max a b), imaxFree (normalizePatched sort x) = true ∧
        ((∀ σ, eval σ x = 0) → normalizePatched sort x = .zero) := by
      intro x hx
      have sx : sizeOf x < sizeOf l := by
        simp only [maxArgs, List.mem_append] at hx
        rcases hx with hx | hx
        · exact Nat.lt_of_le_of_lt (sizeOf_mem_maxArgs hx) (Nat.lt_of_lt_of_le (sz_max_l _ _) hl)
        · exact Nat.lt_of_le_of_lt (sizeOf_mem_maxArgs hx) (Nat.lt_of_lt_of_le (sz_max_r _ _) hl)
      exact imaxFree_normalizePatched_aux hs x (imaxDecided_of_mem_maxArgs hd hx)
    have hF : (maxArgs (.max a b)).attach.flatMap
        (fun x => maxArgs (normalizePatched sort x.1)) ≠ [] := by
      obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ (maxArgs_ne_nil (.max a b))
      obtain ⟨y, hy⟩ := List.exists_mem_of_ne_nil _ (maxArgs_ne_nil (normalizePatched sort x))
      exact List.ne_nil_of_mem (List.mem_flatMap.2 ⟨⟨x, hx⟩, List.mem_attach _ _, hy⟩)
    refine ⟨imaxFree_maxCore hs (fun y hy => ?_) _, fun hz => ?_⟩
    · obtain ⟨⟨x, hx⟩, _, hy⟩ := List.mem_flatMap.1 hy
      exact imaxFree_of_mem_maxArgs (ih x hx).1 hy
    · have hk : (toOffset l).2 = 0 := (Nat.eq_zero_of_add_eq_zero ((el fun _ => 0) ▸ hz _)).2
      have hxz : ∀ x ∈ maxArgs (.max a b), ∀ σ, eval σ x = 0 := by
        intro x hx σ
        have h0 := hz σ
        rw [el σ, hk, Nat.add_zero, ← eval_maxArgs] at h0
        exact Nat.eq_zero_of_le_zero (h0 ▸ le_listMax σ hx)
      have hargs : ∀ y ∈ (maxArgs (.max a b)).attach.flatMap
          (fun x => maxArgs (normalizePatched sort x.1)), y = .zero := by
        intro y hy
        obtain ⟨⟨x, hx⟩, _, hy⟩ := List.mem_flatMap.1 hy
        rw [(ih x hx).2 (hxz x hx)] at hy
        simpa [maxArgs] using hy
      obtain ⟨hperm, _⟩ := hs ((maxArgs (.max a b)).attach.flatMap
        (fun x => maxArgs (normalizePatched sort x.1)))
      have hsz : ∀ y ∈ sort ((maxArgs (.max a b)).attach.flatMap
          (fun x => maxArgs (normalizePatched sort x.1))), y = .zero :=
        fun y hy => hargs y (hperm.subset hy)
      have hsne : sort ((maxArgs (.max a b)).attach.flatMap
          (fun x => maxArgs (normalizePatched sort x.1))) ≠ [] :=
        fun h => hF (List.Perm.eq_nil (h ▸ hperm).symm)
      rw [maxCore, dropExplicit_zeros hsz hsne, hk]
      rfl
  · rename_i hni hnm
    have hf : imaxFree l = true := by
      rw [← imaxFree_toOffset]
      cases hr : (toOffset l).1 with
      | imax a b => exact absurd hr (hni a b)
      | max a b => exact absurd hr (hnm a b)
      | succ x => exact absurd hr (toOffset_fst_not_succ l x)
      | _ => rfl
    refine ⟨hf, fun hz => eq_zero_of_always_zero hf hz (fun a b hab => hnm a b ?_)⟩
    rw [hab]; rfl
termination_by sizeOf l
decreasing_by all_goals (simp_wf; assumption)

/-- Floor 3, paid. -/
theorem imaxFree_normalizePatched {sort : List Level → List Level} (hs : SortSpec sort)
    {l : Level} (h : ImaxDecided l) : imaxFree (normalizePatched sort l) = true :=
  (imaxFree_normalizePatched_aux hs l h).1



theorem toOffset_mkSuccN (x : Level) : ∀ k,
    toOffset (mkSuccN x k) = ((toOffset x).1, (toOffset x).2 + k)
  | 0 => rfl
  | k + 1 => by simp only [mkSuccN, toOffset, toOffset_mkSuccN x k, Nat.add_assoc]

theorem isAtom_iff (x : Level) :
    isAtom x = true ↔ (toOffset x).1 = .zero ∨ ∃ i, (toOffset x).1 = .param i := by
  unfold isAtom
  cases (toOffset x).1 <;> simp

theorem isAtom_mkSuccN {x : Level} (h : isAtom x = true) (k : Nat) : isAtom (mkSuccN x k) = true := by
  rw [isAtom_iff, toOffset_mkSuccN]; exact (isAtom_iff x).1 h

theorem not_max_of_isAtom {x : Level} (h : isAtom x = true) (a b : Level) : x ≠ .max a b := by
  intro e; subst e; simp [isAtom, toOffset] at h

theorem isExplicit_iff : ∀ x : Level, isExplicit x = true ↔ (toOffset x).1 = .zero
  | .zero => by simp [isExplicit, toOffset]
  | .succ x => by simp only [isExplicit, toOffset]; exact isExplicit_iff x
  | .param _ | .max .. | .imax .. => by simp [isExplicit, toOffset]

/-- Rank of an atom's base: `0` for `zero`, `i + 1` for `param i`. -/
def bnum (x : Level) : Nat :=
  match (toOffset x).1 with
  | .param i => i + 1
  | _ => 0

theorem bnum_mkSuccN (x : Level) (k : Nat) : bnum (mkSuccN x k) = bnum x := by
  simp only [bnum, toOffset_mkSuccN]

theorem base_eq_iff {a b : Level} (ha : isAtom a = true) (hb : isAtom b = true) :
    (toOffset a).1 = (toOffset b).1 ↔ bnum a = bnum b := by
  unfold bnum
  rcases (isAtom_iff a).1 ha with h1 | ⟨i, h1⟩ <;> rcases (isAtom_iff b).1 hb with h2 | ⟨j, h2⟩ <;>
    simp [h1, h2, -Nat.right_eq_add, Nat.ne_of_lt (Nat.zero_lt_succ _)]

theorem isExplicit_iff_bnum {a : Level} (ha : isAtom a = true) : isExplicit a = true ↔ bnum a = 0 := by
  rw [isExplicit_iff]; unfold bnum
  rcases (isAtom_iff a).1 ha with h1 | ⟨i, h1⟩ <;> simp [h1]

theorem atom_normLt {a b : Level} (ha : isAtom a = true) (hb : isAtom b = true) :
    normLt a b = true ↔
      bnum a < bnum b ∨ (bnum a = bnum b ∧ (toOffset a).2 < (toOffset b).2) := by
  rw [normLt_iff, enc_eq, enc_eq]; unfold bnum
  rcases (isAtom_iff a).1 ha with h1 | ⟨i, h1⟩ <;> rcases (isAtom_iff b).1 hb with h2 | ⟨j, h2⟩ <;>
    simp [h1, h2, encB, nlex_cons_iff, not_nlex_nil, nlex_nil_cons, -Nat.right_eq_add, Nat.succ_ne_zero, Nat.ne_of_lt (Nat.zero_lt_succ _)]

/-! ## mk_max on a canonical list builds a right-nested max -/

theorem canon_tail {a b : Level} {r : List Level} (h : Canon (a :: b :: r)) : Canon (b :: r) where
  ne := by simp
  atoms := fun x hx => h.atoms x (List.mem_cons_of_mem _ hx)
  sorted := (List.pairwise_cons.1 h.sorted).2
  bases := (List.pairwise_cons.1 h.bases).2
  explicit_dominates := fun x hx y hy => h.explicit_dominates x (List.mem_cons_of_mem _ hx) y
    (List.mem_cons_of_mem _ hy)

theorem mkMax2_eq_max {x R : Level} (hx : isAtom x = true)
    (h1 : ¬ (isExplicit x = true ∧ isExplicit R = true)) (h2 : x ≠ R) (h3 : x ≠ .zero)
    (h4 : R ≠ .zero) (h5 : isMaxWith R x = false) (h7 : (toOffset x).1 ≠ (toOffset R).1) :
    mkMax2 x R = .max x R := by
  have h6 : isMaxWith x R = false := by
    unfold isMaxWith; split
    · exact absurd rfl (not_max_of_isAtom hx _ _)
    · rfl
  unfold mkMax2
  simp only [Bool.and_eq_true, h1, ite_false, beq_iff_eq, h2, h3, h4, h5, h6, h7,
    Bool.false_eq_true]

theorem canon_ne_zero {a b : Level} {r : List Level} (h : Canon (a :: r)) (hb : b ∈ r) :
    a ≠ .zero := by
  intro e
  have hab : a ≠ b := fun e' => by
    have := (List.pairwise_cons.1 h.bases).1 b hb
    exact this (by rw [e'])
  have := h.explicit_dominates a List.mem_cons_self b (List.mem_cons_of_mem _ hb)
    (by rw [e]; rfl) hab
  rw [e] at this
  exact Nat.not_lt_zero _ this

theorem canon_ne_zero' {a b : Level} {r : List Level} (h : Canon (a :: r)) (hb : b ∈ r) :
    b ≠ .zero := by
  intro e
  have hab : b ≠ a := fun e' => by
    have := (List.pairwise_cons.1 h.bases).1 b hb
    exact this (by rw [e'])
  have := h.explicit_dominates b (List.mem_cons_of_mem _ hb) a List.mem_cons_self
    (by rw [e]; rfl) hab
  rw [e] at this
  exact Nat.not_lt_zero _ this

theorem mkMaxList_canon : ∀ (a b : Level) (r : List Level), Canon (a :: b :: r) →
    mkMaxList (a :: b :: r) = .max a (mkMaxList (b :: r))
  | a, b, [], h => by
      have hb : (toOffset a).1 ≠ (toOffset b).1 := (List.pairwise_cons.1 h.bases).1 b (by simp)
      have ha := h.atoms a (by simp)
      have hbA := h.atoms b (by simp)
      show mkMax2 a b = _
      apply mkMax2_eq_max ha
      · intro ⟨e1, e2⟩
        exact hb (by rw [(isExplicit_iff a).1 e1, (isExplicit_iff b).1 e2])
      · intro e; exact hb (by rw [e])
      · exact canon_ne_zero h (b := b) (by simp)
      · exact canon_ne_zero' h (b := b) (by simp)
      · unfold isMaxWith; split
        · exact absurd rfl (not_max_of_isAtom hbA _ _)
        · rfl
      · exact hb
  | a, b, c :: r, h => by
      have ih := mkMaxList_canon b c r (canon_tail h)
      have ha := h.atoms a (by simp)
      show mkMax2 a (mkMaxList (b :: c :: r)) = _
      rw [ih]
      have hab : (toOffset a).1 ≠ (toOffset b).1 := (List.pairwise_cons.1 h.bases).1 b (by simp)
      have hT : mkMaxList (c :: r) ≠ a := by
        cases r with
        | nil =>
          have hac : (toOffset a).1 ≠ (toOffset c).1 := (List.pairwise_cons.1 h.bases).1 c (by simp)
          intro e; exact hac (by rw [show mkMaxList [c] = c from rfl] at e; rw [e])
        | cons d r =>
          rw [mkMaxList_canon c d r (canon_tail (canon_tail h))]
          intro e; exact not_max_of_isAtom ha _ _ e.symm
      apply mkMax2_eq_max ha
      · intro ⟨_, e⟩; simp [isExplicit] at e
      · exact not_max_of_isAtom ha _ _
      · exact canon_ne_zero h (b := b) (by simp)
      · simp
      · simp only [isMaxWith, Bool.or_eq_false_iff, beq_eq_false_iff_ne]
        exact ⟨fun e => hab (by rw [e]), hT⟩
      · rw [show toOffset (Level.max b (mkMaxList (c :: r))) = (.max b (mkMaxList (c :: r)), 0)
          from rfl]
        rcases (isAtom_iff a).1 ha with e | ⟨i, e⟩ <;> rw [e] <;> simp

theorem maxArgs_mkMaxList_canon : ∀ {xs : List Level}, Canon xs → maxArgs (mkMaxList xs) = xs
  | [], h => absurd rfl h.ne
  | [a], h => by
      show maxArgs a = [a]
      cases a with
      | max x y => exact absurd rfl (not_max_of_isAtom (h.atoms _ (by simp)) x y)
      | _ => rfl
  | a :: b :: r, h => by
      rw [mkMaxList_canon a b r h, maxArgs, maxArgs_mkMaxList_canon (canon_tail h)]
      cases a with
      | max x y => exact absurd rfl (not_max_of_isAtom (h.atoms _ (by simp)) x y)
      | _ => rfl

/-! ## The max case on atoms produces a canonical list -/

theorem bnum_le_of_not_normLt {a b : Level} (ha : isAtom a = true) (hb : isAtom b = true)
    (h : normLt b a = false) : bnum a ≤ bnum b := by
  apply Nat.not_lt.1
  intro hlt
  have := (atom_normLt hb ha).2 (Or.inl hlt)
  rw [h] at this; exact Bool.noConfusion this

theorem dedup_go_inc : ∀ (cs : List Level) (h : Level) (t : List Level),
    isAtom h = true → (∀ c ∈ cs, isAtom c = true) →
    (h :: t).Pairwise (fun a b => bnum b < bnum a) →
    cs.Pairwise (fun a b => bnum a ≤ bnum b) → (∀ c ∈ cs, bnum h ≤ bnum c) →
    (dedup.go (h :: t) (toOffset h) cs).Pairwise (fun a b => bnum a < bnum b)
  | [], h, t, _, _, hp, _, _ => by
      simp only [dedup.go]
      rw [List.pairwise_reverse]; exact hp
  | c :: cs, h, t, hh, hc, hp, hs, hb => by
      have hcA := hc c List.mem_cons_self
      have hcs : ∀ x ∈ cs, isAtom x = true := fun x hx => hc x (List.mem_cons_of_mem _ hx)
      have hs' := (List.pairwise_cons.1 hs)
      simp only [dedup.go]
      split
      · rename_i heq
        have hbe : bnum h = bnum c := (base_eq_iff hh hcA).1 (by simpa using heq)
        split
        · apply dedup_go_inc cs c t hcA hcs _ hs'.2 hs'.1
          rw [List.pairwise_cons] at hp ⊢
          exact ⟨fun y hy => hbe ▸ hp.1 y hy, hp.2⟩
        · exact dedup_go_inc cs h t hh hcs hp hs'.2
            (fun x hx => Nat.le_trans (hb c List.mem_cons_self) (hs'.1 x hx))
      · rename_i hne
        have hbne : bnum h ≠ bnum c := fun e => hne (by simpa using (base_eq_iff hh hcA).2 e)
        have hlt : bnum h < bnum c := Nat.lt_of_le_of_ne (hb c List.mem_cons_self) hbne
        apply dedup_go_inc cs c (h :: t) hcA hcs _ hs'.2 hs'.1
        refine List.pairwise_cons.2 ⟨fun y hy => ?_, hp⟩
        rcases List.mem_cons.1 hy with hy | hy
        · rw [hy]; exact hlt
        · exact Nat.lt_trans ((List.pairwise_cons.1 hp).1 y hy) hlt

theorem dedup_inc {xs : List Level} (ha : ∀ x ∈ xs, isAtom x = true)
    (hs : xs.Pairwise (fun a b => bnum a ≤ bnum b)) :
    (dedup xs).Pairwise (fun a b => bnum a < bnum b) := by
  cases xs with
  | nil => exact List.Pairwise.nil
  | cons a as =>
    rw [dedup]
    exact dedup_go_inc as a [] (ha a List.mem_cons_self)
      (fun x hx => ha x (List.mem_cons_of_mem _ hx)) (List.pairwise_singleton _ _)
      (List.pairwise_cons.1 hs).2 (List.pairwise_cons.1 hs).1

/-- In an atom list sorted by base rank, nothing after the leading explicit universes is
explicit. -/
theorem dropWhile_noexp : ∀ {xs : List Level}, (∀ x ∈ xs, isAtom x = true) →
    xs.Pairwise (fun a b => bnum a ≤ bnum b) →
    ∀ y ∈ xs.dropWhile isExplicit, isExplicit y = false
  | [], _, _, y, hy => by simp at hy
  | a :: as, ha, hs, y, hy => by
      rw [List.pairwise_cons] at hs
      by_cases he : isExplicit a = true
      · rw [List.dropWhile_cons_of_pos he] at hy
        exact dropWhile_noexp (fun x hx => ha x (List.mem_cons_of_mem _ hx)) hs.2 y hy
      · rw [List.dropWhile_cons_of_neg he] at hy
        have haA := ha a List.mem_cons_self
        have h0 : bnum a ≠ 0 := fun e => he ((isExplicit_iff_bnum haA).2 e)
        rcases List.mem_cons.1 hy with hy | hy
        · rw [hy]; simpa using he
        · have hyA := ha y (List.mem_cons_of_mem _ hy)
          cases hey : isExplicit y
          · rfl
          · have := (isExplicit_iff_bnum hyA).1 hey
            exact absurd (Nat.eq_zero_of_le_zero (this ▸ hs.1 y hy)) h0

theorem dropExplicit_facts {S : List Level} (ha : ∀ x ∈ S, isAtom x = true)
    (hs : S.Pairwise (fun a b => bnum a ≤ bnum b)) :
    dropExplicit S <:+ S ∧ ∀ x ∈ dropExplicit S, ∀ y ∈ dropExplicit S,
      isExplicit x = true → x ≠ y → (toOffset y).2 < (toOffset x).2 := by
  have nx := dropWhile_noexp ha hs
  unfold dropExplicit
  split
  · rename_i heq
    have ht : S.takeWhile isExplicit = [] := List.reverse_eq_nil_iff.1 heq
    have hS : S.dropWhile isExplicit = S := by
      conv => rhs; rw [← List.takeWhile_append_dropWhile (p := isExplicit) (l := S), ht]
      rfl
    refine ⟨List.suffix_refl _, fun x hx _ _ hex _ => ?_⟩
    rw [← hS] at hx; rw [nx x hx] at hex; exact Bool.noConfusion hex
  · rename_i m r heq
    dsimp only
    split
    · refine ⟨List.dropWhile_suffix _, fun x hx _ _ hex _ => ?_⟩
      rw [nx x hx] at hex; exact Bool.noConfusion hex
    · rename_i hany
      refine ⟨⟨r.reverse, ?_⟩, fun x hx y hy hex hne => ?_⟩
      · have hex : S.takeWhile isExplicit = r.reverse ++ [m] := by
          rw [← List.reverse_reverse (S.takeWhile isExplicit), heq]; simp
        conv => rhs; rw [← List.takeWhile_append_dropWhile (p := isExplicit) (l := S), hex]
        simp
      · have hxm : x = m := by
          rcases List.mem_cons.1 hx with hx | hx
          · exact hx
          · rw [nx x hx] at hex; exact Bool.noConfusion hex
        subst hxm
        have hyr : y ∈ S.dropWhile isExplicit := by
          rcases List.mem_cons.1 hy with hy | hy
          · exact absurd hy.symm hne
          · exact hy
        simp only [List.any_eq_true, decide_eq_true_eq, not_exists, not_and, Nat.not_le] at hany
        exact hany y hyr

theorem canon_maxCore {sort : List Level → List Level} (hs : SortSpec sort) {ys : List Level}
    (hne : ys ≠ []) (ha : ∀ y ∈ ys, isAtom y = true) (k : Nat) :
    Canon ((dedup (dropExplicit (sort ys))).map (mkSuccN · k)) := by
  obtain ⟨hperm, hsorted⟩ := hs ys
  have hSa : ∀ x ∈ sort ys, isAtom x = true := fun x hx => ha x (hperm.subset hx)
  have hSs : (sort ys).Pairwise (fun a b => bnum a ≤ bnum b) :=
    List.Pairwise.imp_of_mem (fun {a b} hma hmb h => bnum_le_of_not_normLt (hSa a hma) (hSa b hmb) h)
      hsorted
  have hSne : sort ys ≠ [] := fun h => hne (List.Perm.eq_nil (h ▸ hperm).symm)
  obtain ⟨hsuf, hdom⟩ := dropExplicit_facts hSa hSs
  have hDa : ∀ x ∈ dropExplicit (sort ys), isAtom x = true := fun x hx => hSa x (hsuf.subset hx)
  have hDs := hSs.sublist hsuf.sublist
  have hDne := (listMax_dropExplicit (fun _ => 0) _ hsorted).2 hSne
  have hEa : ∀ x ∈ dedup (dropExplicit (sort ys)), isAtom x = true :=
    fun x hx => hDa x (mem_dedup hx)
  have hEs := dedup_inc hDa hDs
  have hLs : ((dedup (dropExplicit (sort ys))).map (mkSuccN · k)).Pairwise
      (fun a b => bnum a < bnum b) := by
    rw [List.pairwise_map]; simpa only [bnum_mkSuccN] using hEs
  have hLa : ∀ x ∈ (dedup (dropExplicit (sort ys))).map (mkSuccN · k), isAtom x = true := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    exact isAtom_mkSuccN (hEa y hy) k
  refine ⟨?_, hLa, ?_, ?_, ?_⟩
  · simpa using dedup_ne_nil hDne
  · exact List.Pairwise.imp_of_mem (fun {a b} hma hmb h =>
      (atom_normLt (hLa a hma) (hLa b hmb)).2 (Or.inl h)) hLs
  · exact List.Pairwise.imp_of_mem (fun {a b} hma hmb h e =>
      Nat.ne_of_lt h ((base_eq_iff (hLa a hma) (hLa b hmb)).1 e)) hLs
  · intro x hx y hy hex hne
    obtain ⟨x0, hx0, rfl⟩ := List.mem_map.1 hx
    obtain ⟨y0, hy0, rfl⟩ := List.mem_map.1 hy
    have hex0 : isExplicit x0 = true := by
      rw [isExplicit_iff, toOffset_mkSuccN] at hex; exact (isExplicit_iff x0).2 hex
    have := hdom x0 (mem_dedup hx0) y0 (mem_dedup hy0) hex0 (fun e => hne (by rw [e]))
    rw [toOffset_mkSuccN, toOffset_mkSuccN]
    exact Nat.add_lt_add_right this k

/-! ## Floor 2b: a canonical list is determined by its max-plus function -/

theorem listMax_attained (σ : Nat → Nat) : ∀ {xs : List Level}, xs ≠ [] →
    ∃ y ∈ xs, eval σ y = listMax σ xs
  | [], h => absurd rfl h
  | [a], _ => ⟨a, by simp, by simp [listMax]⟩
  | a :: b :: r, _ => by
      obtain ⟨y, hy, e⟩ := listMax_attained σ (xs := b :: r) (by simp)
      show ∃ y ∈ a :: b :: r, eval σ y = Nat.max (eval σ a) (listMax σ (b :: r))
      by_cases hle : eval σ a ≤ listMax σ (b :: r)
      · exact ⟨y, List.mem_cons_of_mem _ hy, e.trans (Nat.max_eq_right hle).symm⟩
      · exact ⟨a, List.mem_cons_self,
          (Nat.max_eq_left (Nat.le_of_lt (Nat.lt_of_not_le hle))).symm⟩

/-- Value of the base of a level. -/
def baseVal (σ : Nat → Nat) (x : Level) : Nat :=
  match (toOffset x).1 with
  | .param p => σ p
  | _ => 0

theorem eval_atom (σ : Nat → Nat) {x : Level} (hx : isAtom x = true) :
    eval σ x = baseVal σ x + (toOffset x).2 := by
  rw [eval_toOffset]; unfold baseVal
  rcases (isAtom_iff x).1 hx with h | ⟨i, h⟩ <;> rw [h] <;> rfl

theorem mem_eq_of_base {xs : List Level} (hb : xs.Pairwise (fun a b => (toOffset a).1 ≠ (toOffset b).1))
    {x y : Level} (hx : x ∈ xs) (hy : y ∈ xs) (h : (toOffset x).1 = (toOffset y).1) : x = y := by
  induction xs with
  | nil => simp at hx
  | cons a as ih =>
    rw [List.pairwise_cons] at hb
    rcases List.mem_cons.1 hx with hx | hx <;> rcases List.mem_cons.1 hy with hy | hy
    · rw [hx, hy]
    · rw [hx] at h; exact absurd h (hb.1 y hy)
    · rw [hy] at h; exact absurd h.symm (hb.1 x hx)
    · exact ih hb.2 hx hy

theorem off_le_M {xs ys : List Level} (hy : Canon ys) (h : ∀ σ, listMax σ xs = listMax σ ys)
    {z : Level} (hz : z ∈ ys) : (toOffset z).2 ≤ listMax (fun _ => 0) xs := by
  rw [h]
  have := le_listMax (fun _ => 0) hz
  rw [eval_atom _ (hy.atoms z hz)] at this
  exact Nat.le_trans (Nat.le_add_left _ _) this

theorem param_dom {xs ys : List Level} (hx : Canon xs) (hy : Canon ys)
    (h : ∀ σ, listMax σ xs = listMax σ ys) {x : Level} {p : Nat} (hxm : x ∈ xs)
    (hxp : (toOffset x).1 = .param p) :
    ∃ y ∈ ys, (toOffset y).1 = .param p ∧ (toOffset x).2 ≤ (toOffset y).2 := by
  let M := listMax (fun _ => 0) xs
  let σ : Nat → Nat := fun q => if q = p then M + 1 else 0
  have hxv : eval σ x = M + 1 + (toOffset x).2 := by
    rw [eval_atom σ (hx.atoms x hxm)]; unfold baseVal; rw [hxp]; simp [σ]
  obtain ⟨y, hym, hye⟩ := listMax_attained σ hy.ne
  have hge : M + 1 + (toOffset x).2 ≤ eval σ y := by
    rw [hye, ← h, ← hxv]; exact le_listMax σ hxm
  have hyM : (toOffset y).2 ≤ M := off_le_M hy h hym
  rw [eval_atom σ (hy.atoms y hym)] at hge
  unfold baseVal at hge
  rcases (isAtom_iff y).1 (hy.atoms y hym) with hy0 | ⟨q, hyq⟩
  · rw [hy0, Nat.zero_add] at hge
    exact absurd (Nat.le_trans (Nat.le_trans (Nat.le_add_right _ _) hge) hyM) (Nat.not_succ_le_self M)
  · rw [hyq] at hge
    by_cases hqp : q = p
    · subst hqp
      refine ⟨y, hym, hyq, ?_⟩
      simp only [σ, ite_true] at hge
      exact (Nat.add_le_add_iff_left).1 hge
    · simp only [σ, hqp, ite_false, Nat.zero_add] at hge
      exact absurd (Nat.le_trans (Nat.le_trans (Nat.le_add_right _ _) hge) hyM)
        (Nat.not_succ_le_self M)

theorem param_mem {xs ys : List Level} (hx : Canon xs) (hy : Canon ys)
    (h : ∀ σ, listMax σ xs = listMax σ ys) {x : Level} {p : Nat} (hxm : x ∈ xs)
    (hxp : (toOffset x).1 = .param p) : x ∈ ys := by
  obtain ⟨y, hym, hyp, hle⟩ := param_dom hx hy h hxm hxp
  obtain ⟨x', hx'm, hx'p, hle'⟩ := param_dom hy hx (fun σ => (h σ).symm) hym hyp
  have e : x' = x := mem_eq_of_base hx.bases hx'm hxm (by rw [hx'p, hxp])
  subst e
  have ho : (toOffset y).2 = (toOffset x').2 := Nat.le_antisymm hle' hle
  have : y = x' := by
    rw [← toOffset_spec y, ← toOffset_spec x', hyp, hx'p, ho]
  exact this ▸ hym

theorem listMax_zero_explicit {xs : List Level} (hx : Canon xs) {x : Level} (hxm : x ∈ xs)
    (hex : isExplicit x = true) : listMax (fun _ => 0) xs = (toOffset x).2 := by
  apply Nat.le_antisymm
  · rw [listMax_le_iff]
    intro z hz
    rw [eval_atom _ (hx.atoms z hz)]
    have hb : baseVal (fun _ => 0) z = 0 := by unfold baseVal; split <;> rfl
    rw [hb, Nat.zero_add]
    by_cases e : x = z
    · rw [e]; exact Nat.le_refl _
    · exact Nat.le_of_lt (hx.explicit_dominates x hxm z hz hex e)
  · have := le_listMax (fun _ => 0) hxm
    rw [eval_explicit _ x hex] at this; exact this

theorem explicit_mem {xs ys : List Level} (hx : Canon xs) (hy : Canon ys)
    (h : ∀ σ, listMax σ xs = listMax σ ys) {x : Level} (hxm : x ∈ xs)
    (hex : isExplicit x = true) : x ∈ ys := by
  have hM := listMax_zero_explicit hx hxm hex
  obtain ⟨y, hym, hye⟩ := listMax_attained (fun _ => 0) hy.ne
  rw [← h, hM, eval_atom _ (hy.atoms y hym)] at hye
  have hb : baseVal (fun _ => 0) y = 0 := by unfold baseVal; split <;> rfl
  rw [hb, Nat.zero_add] at hye
  rcases (isAtom_iff y).1 (hy.atoms y hym) with hy0 | ⟨q, hyq⟩
  · have : y = x := by
      rw [← toOffset_spec y, ← toOffset_spec x, hy0, (isExplicit_iff x).1 hex, hye]
    exact this ▸ hym
  · have hyx := param_mem hy hx (fun σ => (h σ).symm) hym hyq
    have hne : x ≠ y := fun e => by
      rw [e, isExplicit_iff, hyq] at hex; cases hex
    have := hx.explicit_dominates x hxm y hyx hex hne
    rw [hye] at this; exact absurd this (Nat.lt_irrefl _)

theorem canon_mem {xs ys : List Level} (hx : Canon xs) (hy : Canon ys)
    (h : ∀ σ, listMax σ xs = listMax σ ys) {x : Level} (hxm : x ∈ xs) : x ∈ ys := by
  rcases (isAtom_iff x).1 (hx.atoms x hxm) with h0 | ⟨p, hp⟩
  · exact explicit_mem hx hy h hxm ((isExplicit_iff x).2 h0)
  · exact param_mem hx hy h hxm hp

theorem eq_of_strict_sorted : ∀ {xs ys : List Level},
    xs.Pairwise (fun a b => normLt a b = true) → ys.Pairwise (fun a b => normLt a b = true) →
    (∀ z, z ∈ xs ↔ z ∈ ys) → xs = ys
  | [], [], _, _, _ => rfl
  | [], y :: _, _, _, hm => absurd ((hm y).2 List.mem_cons_self) (by simp)
  | x :: _, [], _, _, hm => absurd ((hm x).1 List.mem_cons_self) (by simp)
  | x :: xs, y :: ys, hx, hy, hm => by
      rw [List.pairwise_cons] at hx hy
      have hxy : x = y := by
        apply Classical.byContradiction
        intro hne
        have h1 : x ∈ ys := by
          have := (hm x).1 List.mem_cons_self
          exact (List.mem_cons.1 this).resolve_left hne
        have h2 : y ∈ xs := by
          have := (hm y).2 List.mem_cons_self
          exact (List.mem_cons.1 this).resolve_left (Ne.symm hne)
        have := normLt_trans (hx.1 y h2) (hy.1 x h1)
        rw [normLt_irrefl] at this; exact Bool.noConfusion this
      subst hxy
      have ne_of : ∀ {l : List Level}, (∀ b ∈ l, normLt x b = true) → ∀ z ∈ l, z ≠ x :=
        fun hl z hz e => by have := hl z hz; rw [e, normLt_irrefl] at this; exact Bool.noConfusion this
      rw [eq_of_strict_sorted hx.2 hy.2 (fun z => ⟨fun hz => ?_, fun hz => ?_⟩)]
      · exact (List.mem_cons.1 ((hm z).1 (List.mem_cons_of_mem _ hz))).resolve_left
          (ne_of hx.1 z hz)
      · exact (List.mem_cons.1 ((hm z).2 (List.mem_cons_of_mem _ hz))).resolve_left
          (ne_of hy.1 z hz)

/-- Floor 2b, paid. A canonical list is determined by its max-plus function. -/
theorem canon_eq_of_listMax {xs ys : List Level} (hx : Canon xs) (hy : Canon ys)
    (h : ∀ σ, listMax σ xs = listMax σ ys) : xs = ys :=
  eq_of_strict_sorted hx.sorted hy.sorted fun _ =>
    ⟨canon_mem hx hy h, canon_mem hy hx (fun σ => (h σ).symm)⟩

/-! ## Helpers for floor 2a -/

theorem canon_singleton {x : Level} (hx : isAtom x = true) : Canon [x] where
  ne := by simp
  atoms := by simp [hx]
  sorted := List.pairwise_singleton _ _
  bases := List.pairwise_singleton _ _
  explicit_dominates := by simp

theorem maxCore_singleton {sort : List Level → List Level} (hs : SortSpec sort) (x : Level)
    (k : Nat) : maxCore sort [x] k = mkSuccN x k := by
  have hsx : sort [x] = [x] := List.Perm.eq_singleton (hs [x]).1
  have hd : dropExplicit [x] = [x] := by
    unfold dropExplicit
    cases he : isExplicit x
    · simp [he]
    · simp [he]
  rw [maxCore, hsx, hd]
  rfl

/-- The tail of the imax case of `normalizePatched`, as one function of `mk_imax`'s result. -/
theorem canon_imaxTail {sort : List Level → List Level} (hs : SortSpec sort) {m : Level}
    (ha : ∀ y ∈ maxArgs m, isAtom y = true) (k : Nat) :
    ∃ xs, Canon xs ∧ maxCore sort (maxArgs m) k = mkMaxList xs :=
  ⟨_, canon_maxCore hs (maxArgs_ne_nil m) ha k, rfl⟩


/-! ## Floor 2a: an imax-free patched normal form is canonical -/

theorem imaxFree_of_base {x y : Level} (h : (toOffset x).1 = (toOffset y).1)
    (hy : imaxFree y = true) : imaxFree x = true := by
  rw [← imaxFree_toOffset, h, imaxFree_toOffset]; exact hy

theorem imaxFree_of_isExplicit {x : Level} (h : isExplicit x = true) : imaxFree x = true := by
  rw [← imaxFree_toOffset, (isExplicit_iff x).1 h]; rfl

theorem imaxFree_of_isMaxWith {l m : Level} (h : isMaxWith l m = true) (hl : imaxFree l = true) :
    imaxFree m = true := by
  unfold isMaxWith at h
  split at h
  · rename_i a b
    simp only [imaxFree, Bool.and_eq_true] at hl
    simp only [Bool.or_eq_true, beq_iff_eq] at h
    rcases h with h | h
    · exact h ▸ hl.1
    · exact h ▸ hl.2
  · exact Bool.noConfusion h

theorem imaxFree_of_mkMax2 {a b : Level} (h : imaxFree (mkMax2 a b) = true) :
    imaxFree a = true ∧ imaxFree b = true := by
  unfold mkMax2 at h
  split at h
  · rename_i he
    simp only [Bool.and_eq_true] at he
    exact ⟨imaxFree_of_isExplicit he.1, imaxFree_of_isExplicit he.2⟩
  split at h
  · rename_i he; simp only [beq_iff_eq] at he; subst he; exact ⟨h, h⟩
  split at h
  · rename_i he; simp only [beq_iff_eq] at he; subst he; exact ⟨rfl, h⟩
  split at h
  · rename_i he; simp only [beq_iff_eq] at he; subst he; exact ⟨h, rfl⟩
  split at h
  · rename_i he; exact ⟨imaxFree_of_isMaxWith he h, h⟩
  split at h
  · rename_i he; exact ⟨h, imaxFree_of_isMaxWith he h⟩
  split at h
  · rename_i he
    simp only [beq_iff_eq] at he
    split at h
    · exact ⟨h, imaxFree_of_base he.symm h⟩
    · exact ⟨imaxFree_of_base he h, h⟩
  · simp only [imaxFree, Bool.and_eq_true] at h; exact h

theorem imaxFree_of_mkMaxList : ∀ {xs : List Level}, imaxFree (mkMaxList xs) = true →
    ∀ x ∈ xs, imaxFree x = true
  | [], _, x, hx => by simp at hx
  | [a], h, x, hx => by simp at hx; subst hx; exact h
  | a :: b :: rest, h, x, hx => by
      have h' := imaxFree_of_mkMax2 (a := a) (b := mkMaxList (b :: rest)) h
      rcases List.mem_cons.1 hx with hx | hx
      · subst hx; exact h'.1
      · exact imaxFree_of_mkMaxList h'.2 x hx

/-- `dedup` keeps a representative of every base. -/
theorem dedup_go_cover : ∀ (cs : List Level) (h : Level) (t : List Level),
    ∀ y ∈ (h :: t) ++ cs, ∃ y' ∈ dedup.go (h :: t) (toOffset h) cs,
      (toOffset y').1 = (toOffset y).1
  | [], h, t, y, hy => ⟨y, by
      simp only [List.append_nil] at hy; simp only [dedup.go, List.mem_reverse]; exact hy, rfl⟩
  | c :: cs, h, t, y, hy => by
      simp only [dedup.go]
      simp only [List.cons_append, List.mem_cons, List.mem_append] at hy
      split
      · rename_i heq
        simp only [beq_iff_eq] at heq
        split
        · rcases hy with hy | hy | hy | hy
          · obtain ⟨y', hy', e⟩ := dedup_go_cover cs c t c (by simp)
            exact ⟨y', hy', by rw [e, hy, heq]⟩
          · exact dedup_go_cover cs c t y (by simp [hy])
          · exact dedup_go_cover cs c t y (by simp [hy])
          · exact dedup_go_cover cs c t y (by simp [hy])
        · rcases hy with hy | hy | hy | hy
          · exact dedup_go_cover cs h t y (by simp [hy])
          · exact dedup_go_cover cs h t y (by simp [hy])
          · obtain ⟨y', hy', e⟩ := dedup_go_cover cs h t h (by simp)
            exact ⟨y', hy', by rw [e, hy, heq]⟩
          · exact dedup_go_cover cs h t y (by simp [hy])
      · rcases hy with hy | hy | hy | hy
        · exact dedup_go_cover cs c (h :: t) y (by simp [hy])
        · exact dedup_go_cover cs c (h :: t) y (by simp [hy])
        · exact dedup_go_cover cs c (h :: t) y (by simp [hy])
        · exact dedup_go_cover cs c (h :: t) y (by simp [hy])

theorem dedup_cover {xs : List Level} {y : Level} (hy : y ∈ xs) :
    ∃ y' ∈ dedup xs, (toOffset y').1 = (toOffset y).1 := by
  cases xs with
  | nil => simp at hy
  | cons a as => rw [dedup]; exact dedup_go_cover as a [] y (by simpa using hy)

theorem dropExplicit_cover {S : List Level} {y : Level} (hy : y ∈ S) :
    y ∈ dropExplicit S ∨ isExplicit y = true := by
  unfold dropExplicit
  split
  · exact Or.inl hy
  · dsimp only
    have hy' : y ∈ S.takeWhile isExplicit ++ S.dropWhile isExplicit := by
      rw [List.takeWhile_append_dropWhile]; exact hy
    rcases List.mem_append.1 hy' with hy' | hy'
    · exact Or.inr (mem_takeWhile_pred hy')
    · split
      · exact Or.inl hy'
      · exact Or.inl (List.mem_cons_of_mem _ hy')

/-- If the max case's output is imax-free, so is every argument it was given. -/
theorem imaxFree_of_maxCore {sort : List Level → List Level} (hs : SortSpec sort)
    {args : List Level} {k : Nat} (h : imaxFree (maxCore sort args k) = true) :
    ∀ y ∈ args, imaxFree y = true := by
  intro y hy
  have hL := imaxFree_of_mkMaxList h
  have hS : y ∈ sort args := (hs args).1.mem_iff.2 hy
  rcases dropExplicit_cover hS with hD | he
  · obtain ⟨y', hy', e⟩ := dedup_cover hD
    have := hL _ (List.mem_map.2 ⟨y', hy', rfl⟩)
    rw [imaxFree_mkSuccN] at this
    exact imaxFree_of_base e.symm this
  · exact imaxFree_of_isExplicit he

theorem imaxFree_iff_maxArgs : ∀ l : Level, imaxFree l = true ↔ ∀ y ∈ maxArgs l, imaxFree y = true
  | .max a b => by
      simp only [imaxFree, Bool.and_eq_true, maxArgs, List.mem_append, imaxFree_iff_maxArgs a,
        imaxFree_iff_maxArgs b]
      exact ⟨fun ⟨ha, hb⟩ y hy => hy.elim (ha y) (hb y), fun h =>
        ⟨fun y hy => h y (Or.inl hy), fun y hy => h y (Or.inr hy)⟩⟩
  | .zero | .param _ | .succ _ | .imax .. => by simp [maxArgs]

theorem mkImax_cases (A B : Level) :
    mkImax A B = A ∨ mkImax A B = B ∨ mkImax A B = .max A B ∨ mkImax A B = .imax A B := by
  unfold mkImax
  split
  · rcases mkMax2_cases A B with h | h | h <;> simp [h]
  split
  · exact Or.inr (Or.inl rfl)
  split
  · exact Or.inr (Or.inl rfl)
  split
  · exact Or.inl rfl
  · exact Or.inr (Or.inr (Or.inr rfl))

theorem atoms_of_canon_eq {A : Level} (hA : imaxFree A = true →
    ∃ xs, Canon xs ∧ A = mkMaxList xs) (hf : imaxFree A = true) :
    ∀ y ∈ maxArgs A, isAtom y = true := by
  obtain ⟨xs, cx, ex⟩ := hA hf
  rw [ex, maxArgs_mkMaxList_canon cx]; exact cx.atoms

/-- Floor 2a, paid. An imax-free patched normal form is `mk_max` of a canonical list, whatever
the guards. -/
theorem canon_of_imaxFree {sort : List Level → List Level} (hs : SortSpec sort) {l : Level}
    (h : imaxFree (normalizePatched sort l) = true) :
    ∃ xs, Canon xs ∧ normalizePatched sort l = mkMaxList xs := by
  rw [normalizePatched] at h ⊢
  have hl := sizeOf_toOffset_fst l
  split at h
  · rename_i a b heq
    rw [heq] at hl
    have sa : sizeOf a < sizeOf l := Nat.lt_of_lt_of_le (sz_imax_l _ _) hl
    have sb : sizeOf b < sizeOf l := Nat.lt_of_lt_of_le (sz_imax_r _ _) hl
    have iha := fun h => canon_of_imaxFree hs (l := a) h
    have ihb := fun h => canon_of_imaxFree hs (l := b) h
    -- every argument of `mk_imax`'s result is an atom once that result is imax-free
    have key : imaxFree (mkImax (normalizePatched sort a) (normalizePatched sort b)) = true →
        ∀ y ∈ maxArgs (mkImax (normalizePatched sort a) (normalizePatched sort b)),
          isAtom y = true := by
      intro hm
      rcases mkImax_cases (normalizePatched sort a) (normalizePatched sort b) with e | e | e | e <;>
        rw [e] at hm ⊢
      · exact atoms_of_canon_eq iha hm
      · exact atoms_of_canon_eq ihb hm
      · simp only [imaxFree, Bool.and_eq_true] at hm
        intro y hy
        simp only [maxArgs, List.mem_append] at hy
        rcases hy with hy | hy
        · exact atoms_of_canon_eq iha hm.1 y hy
        · exact atoms_of_canon_eq ihb hm.2 y hy
      · simp [imaxFree] at hm
    split at h
    · rename_i m x y hmx
      have hall := imaxFree_of_maxCore hs h
      rw [hmx] at key
      have := key ((imaxFree_iff_maxArgs _).2 hall)
      exact canon_imaxTail hs this _
    · rename_i hnm
      rw [imaxFree_mkSuccN] at h
      have hat := key h
      have hm1 : maxArgs (mkImax (normalizePatched sort a) (normalizePatched sort b)) =
          [mkImax (normalizePatched sort a) (normalizePatched sort b)] := by
        generalize mkImax (normalizePatched sort a) (normalizePatched sort b) = m at hnm
        cases m with
        | max x y => exact absurd rfl (hnm x y)
        | _ => rfl
      obtain ⟨xs, cx, ex⟩ := canon_imaxTail hs hat (toOffset l).2
      rw [hm1, maxCore_singleton hs] at ex
      exact ⟨xs, cx, ex⟩
  · rename_i a b heq
    rw [heq] at hl
    have hall := imaxFree_of_maxCore hs h
    have hF : (maxArgs (.max a b)).attach.flatMap
        (fun x => maxArgs (normalizePatched sort x.1)) ≠ [] := by
      obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ (maxArgs_ne_nil (.max a b))
      obtain ⟨y, hy⟩ := List.exists_mem_of_ne_nil _ (maxArgs_ne_nil (normalizePatched sort x))
      exact List.ne_nil_of_mem (List.mem_flatMap.2 ⟨⟨x, hx⟩, List.mem_attach _ _, hy⟩)
    refine ⟨_, canon_maxCore hs hF (fun y hy => ?_) _, rfl⟩
    obtain ⟨⟨x, hx⟩, hxa, hy⟩ := List.mem_flatMap.1 hy
    have sx : sizeOf x < sizeOf l := by
      simp only [maxArgs, List.mem_append] at hx
      rcases hx with hx | hx
      · exact Nat.lt_of_le_of_lt (sizeOf_mem_maxArgs hx) (Nat.lt_of_lt_of_le (sz_max_l _ _) hl)
      · exact Nat.lt_of_le_of_lt (sizeOf_mem_maxArgs hx) (Nat.lt_of_lt_of_le (sz_max_r _ _) hl)
    have hfx : imaxFree (normalizePatched sort x) = true :=
      (imaxFree_iff_maxArgs _).2 fun z hz =>
        hall z (List.mem_flatMap.2 ⟨⟨x, hx⟩, hxa, hz⟩)
    exact atoms_of_canon_eq (fun h => canon_of_imaxFree hs (l := x) h) hfx y hy
  · rename_i hni hnm
    have hat : isAtom l = true := by
      rw [isAtom_iff]
      cases hr : (toOffset l).1 with
      | imax a b => exact absurd hr (hni a b)
      | max a b => exact absurd hr (hnm a b)
      | succ x => exact absurd hr (toOffset_fst_not_succ l x)
      | zero => exact Or.inl rfl
      | param i => exact Or.inr ⟨i, rfl⟩
    exact ⟨[l], canon_singleton hat, rfl⟩
termination_by sizeOf l
decreasing_by all_goals (simp_wf; assumption)

/-- Floor 2, paid, from 2a and 2b. Imax-free patched normal forms are canonical. -/
theorem imaxFree_canonical {sort : List Level → List Level} (hs : SortSpec sort) {l1 l2 : Level}
    (h1 : imaxFree (normalizePatched sort l1) = true)
    (h2 : imaxFree (normalizePatched sort l2) = true)
    (h : ∀ σ, eval σ l1 = eval σ l2) : normalizePatched sort l1 = normalizePatched sort l2 := by
  obtain ⟨xs, cx, ex⟩ := canon_of_imaxFree hs h1
  obtain ⟨ys, cy, ey⟩ := canon_of_imaxFree hs h2
  rw [ex, ey, canon_eq_of_listMax cx cy (fun σ => ?_)]
  rw [← eval_mkMaxList, ← eval_mkMaxList, ← ex, ← ey, eval_normalizePatched hs,
    eval_normalizePatched hs, h]

/-! ## Proved from the floors -/

theorem imaxDecided_of_imaxNZ : ∀ {l : Level}, imaxNZ l = true → ImaxDecided l
  | .zero, _ => trivial
  | .param _, _ => trivial
  | .succ l, h => imaxDecided_of_imaxNZ (l := l) h
  | .max a b, h => by
      simp only [imaxNZ, Bool.and_eq_true] at h
      exact ⟨imaxDecided_of_imaxNZ h.1, imaxDecided_of_imaxNZ h.2⟩
  | .imax a b, h => by
      simp only [imaxNZ, Bool.and_eq_true] at h
      exact ⟨Or.inl ((isNotZero_iff b).1 h.1.1), imaxDecided_of_imaxNZ h.1.2,
        imaxDecided_of_imaxNZ h.2⟩

/-- On the fragment where every imax guard is never zero (#12747's fragment), the patched
`is_equivalent` is complete. -/
theorem complete_imaxNZ {sort : List Level → List Level} (hs : SortSpec sort) {l1 l2 : Level}
    (h1 : imaxNZ l1 = true) (h2 : imaxNZ l2 = true) (h : ∀ σ, eval σ l1 = eval σ l2) :
    isEquivalent (normalizePatched sort) l1 l2 = true := by
  have e := imaxFree_canonical hs (imaxFree_normalizePatched hs (imaxDecided_of_imaxNZ h1))
    (imaxFree_normalizePatched hs (imaxDecided_of_imaxNZ h2)) h
  simp [isEquivalent, e]

/-- The assignment a zero pattern and an assignment of the remaining parameters induce. -/
def lift (z : Nat → Bool) (σ : Nat → Nat) : Nat → Nat := fun p => if z p then 0 else σ p + 1

theorem eval_substZ (z : Nat → Bool) (σ : Nat → Nat) :
    ∀ l, eval σ (substZ z l) = eval (lift z σ) l
  | .zero => rfl
  | .param p => by
      unfold substZ lift
      split <;> rename_i h <;> simp [eval, h]
  | .succ l => by simp [substZ, eval, eval_substZ z σ l]
  | .max a b => by simp [substZ, eval, eval_substZ z σ a, eval_substZ z σ b]
  | .imax a b => by simp [substZ, eval, eval_substZ z σ a, eval_substZ z σ b]

/-- Every assignment is induced by its own zero pattern. -/
theorem lift_surj (σ : Nat → Nat) :
    lift (fun p => σ p == 0) (fun p => σ p - 1) = σ := by
  funext p
  simp only [lift]
  cases h : σ p with
  | zero => simp
  | succ n => simp

/-- Zero-ness of a level depends only on which parameters are zero. -/
theorem eval_eq_zero_iff_of_pattern {σ τ : Nat → Nat} (hp : ∀ p, σ p = 0 ↔ τ p = 0) :
    ∀ l, eval σ l = 0 ↔ eval τ l = 0
  | .zero => Iff.rfl
  | .param p => hp p
  | .succ l => by simp [eval]
  | .max a b => by
      simp only [eval, Formalization.Kernel.Level.nmax_eq_zero,
        eval_eq_zero_iff_of_pattern hp a, eval_eq_zero_iff_of_pattern hp b]
  | .imax a b => by
      have hb := eval_eq_zero_iff_of_pattern hp b
      have ha := eval_eq_zero_iff_of_pattern hp a
      simp only [eval]
      by_cases h : eval σ b = 0
      · have h' := hb.1 h
        simp [h, h']
      · have h' : ¬ eval τ b = 0 := fun e => h (hb.2 e)
        simp only [h, h', ite_false, Formalization.Kernel.Level.nmax_eq_zero, ha]

theorem imaxDecided_substZ (z : Nat → Bool) : ∀ l, ImaxDecided (substZ z l)
  | .zero => trivial
  | .param p => by
      simp only [substZ]
      split <;> trivial
  | .succ l => imaxDecided_substZ z l
  | .max a b => ⟨imaxDecided_substZ z a, imaxDecided_substZ z b⟩
  | .imax a b => by
      refine ⟨?_, imaxDecided_substZ z a, imaxDecided_substZ z b⟩
      have hp : ∀ σ τ : Nat → Nat, ∀ p, lift z σ p = 0 ↔ lift z τ p = 0 := by
        intro σ τ p
        simp only [lift]
        split <;> simp
      by_cases h0 : eval (fun _ => 0) (substZ z b) = 0
      · right
        intro σ
        rw [eval_substZ] at h0 ⊢
        exact (eval_eq_zero_iff_of_pattern (hp _ _) b).1 h0
      · left
        intro σ hσ
        rw [eval_substZ] at h0 hσ
        exact h0 ((eval_eq_zero_iff_of_pattern (hp _ _) b).1 hσ)

/-- Equality under every assignment is decided by patched normal forms over zero patterns. -/
theorem equiv_iff_caseSplit {sort : List Level → List Level} (hs : SortSpec sort)
    (l1 l2 : Level) :
    (∀ σ, eval σ l1 = eval σ l2) ↔
      ∀ z, normalizePatched sort (substZ z l1) = normalizePatched sort (substZ z l2) := by
  constructor
  · intro h z
    apply imaxFree_canonical hs (imaxFree_normalizePatched hs (imaxDecided_substZ z l1))
      (imaxFree_normalizePatched hs (imaxDecided_substZ z l2))
    intro σ
    rw [eval_substZ, eval_substZ, h]
  · intro h σ
    have e := congrArg (eval (fun p => σ p - 1)) (h (fun p => σ p == 0))
    rw [eval_normalizePatched hs, eval_normalizePatched hs, eval_substZ, eval_substZ,
      lift_surj] at e
    exact e


/-! ## A decision procedure for level equality -/

/-- `is_equivalent` over the patched normalizer is sound. -/
theorem isEquivalent_patched_sound {sort : List Level → List Level} (hs : SortSpec sort)
    {l1 l2 : Level} (h : isEquivalent (normalizePatched sort) l1 l2 = true) (σ : Nat → Nat) :
    eval σ l1 = eval σ l2 := by
  simp only [isEquivalent, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with h | h
  · rw [h]
  · rw [← eval_normalizePatched hs σ l1, h, eval_normalizePatched hs σ l2]

/-- The parameters occurring in a level, with repetitions. -/
def params : Level → List Nat
  | .zero => []
  | .param p => [p]
  | .succ l => params l
  | .max a b => params a ++ params b
  | .imax a b => params a ++ params b

/-- All sublists of a list: the zero patterns over a finite set of parameters. -/
def subsets : List Nat → List (List Nat)
  | [] => [[]]
  | p :: ps => subsets ps ++ (subsets ps).map (p :: ·)

/-- The zero pattern marking the parameters in `S`. -/
def patternOf (S : List Nat) (p : Nat) : Bool := S.contains p

/-- The case split, over the zero patterns of the parameters that occur. -/
def caseSplit (sort : List Level → List Level) (l1 l2 : Level) : Bool :=
  (subsets (params l1 ++ params l2)).all fun S =>
    normalizePatched sort (substZ (patternOf S) l1) == normalizePatched sort (substZ (patternOf S) l2)

/-- The decision procedure: the patched `is_equivalent` as the fast path, the case split when it
answers false. -/
def decideEq (sort : List Level → List Level) (l1 l2 : Level) : Bool :=
  isEquivalent (normalizePatched sort) l1 l2 || caseSplit sort l1 l2

theorem substZ_congr {z z' : Nat → Bool} : ∀ l, (∀ p ∈ params l, z p = z' p) →
    substZ z l = substZ z' l
  | .zero, _ => rfl
  | .param p, h => by simp only [substZ, h p (by simp [params])]
  | .succ l, h => by simp only [substZ, substZ_congr l h]
  | .max a b, h => by
      simp only [params, List.mem_append] at h
      simp only [substZ, substZ_congr a (fun p hp => h p (Or.inl hp)),
        substZ_congr b (fun p hp => h p (Or.inr hp))]
  | .imax a b, h => by
      simp only [params, List.mem_append] at h
      simp only [substZ, substZ_congr a (fun p hp => h p (Or.inl hp)),
        substZ_congr b (fun p hp => h p (Or.inr hp))]

theorem filter_mem_subsets (z : Nat → Bool) : ∀ ps : List Nat, ps.filter z ∈ subsets ps
  | [] => by simp [subsets]
  | p :: ps => by
      simp only [List.filter_cons, subsets, List.mem_append, List.mem_map]
      split
      · exact Or.inr ⟨_, filter_mem_subsets z ps, rfl⟩
      · exact Or.inl (filter_mem_subsets z ps)

theorem patternOf_filter (z : Nat → Bool) {ps : List Nat} {p : Nat} (hp : p ∈ ps) :
    patternOf (ps.filter z) p = z p := by
  unfold patternOf
  cases hz : z p
  · cases hc : (ps.filter z).contains p
    · rfl
    · have := (List.mem_filter.1 (List.contains_iff_mem.1 hc)).2
      rw [hz] at this; exact this.symm
  · exact List.contains_iff_mem.2 (List.mem_filter.2 ⟨hp, hz⟩)

theorem caseSplit_iff {sort : List Level → List Level} (l1 l2 : Level) :
    caseSplit sort l1 l2 = true ↔
      ∀ z, normalizePatched sort (substZ z l1) = normalizePatched sort (substZ z l2) := by
  unfold caseSplit
  rw [List.all_eq_true]
  constructor
  · intro h z
    have := h _ (filter_mem_subsets z (params l1 ++ params l2))
    simp only [beq_iff_eq] at this
    have e1 : substZ (patternOf ((params l1 ++ params l2).filter z)) l1 = substZ z l1 :=
      substZ_congr l1 fun p hp => patternOf_filter z (List.mem_append_left _ hp)
    have e2 : substZ (patternOf ((params l1 ++ params l2).filter z)) l2 = substZ z l2 :=
      substZ_congr l2 fun p hp => patternOf_filter z (List.mem_append_right _ hp)
    rw [← e1, ← e2]; exact this
  · intro h S _
    simp only [beq_iff_eq]; exact h _

/-- The headline: `decideEq` decides equality of levels under every assignment, for every level,
with `imax` read as `Nat.imax`. -/
theorem decideEq_iff {sort : List Level → List Level} (hs : SortSpec sort) (l1 l2 : Level) :
    decideEq sort l1 l2 = true ↔ ∀ σ, eval σ l1 = eval σ l2 := by
  unfold decideEq
  rw [Bool.or_eq_true]
  constructor
  · intro h
    rcases h with h | h
    · exact isEquivalent_patched_sound hs h
    · exact (equiv_iff_caseSplit hs l1 l2).2 ((caseSplit_iff l1 l2).1 h)
  · intro h
    exact Or.inr ((caseSplit_iff l1 l2).2 ((equiv_iff_caseSplit hs l1 l2).1 h))

/-! ## The kernel's sort -/

/-- The patched `normalize` with the insertion sort standing for `std::sort`. -/
def normalizePatchedK (l : Level) : Level := normalizePatched isort l

/-- The patched `is_equivalent`, with the insertion sort. -/
def isEquivalentPatchedK (l1 l2 : Level) : Bool := isEquivalent normalizePatchedK l1 l2

/-- The decision procedure, with the insertion sort. -/
def decideEqK (l1 l2 : Level) : Bool := decideEq isort l1 l2

theorem eval_normalizePatchedK (σ : Nat → Nat) (l : Level) :
    eval σ (normalizePatchedK l) = eval σ l :=
  eval_normalizePatched isort_spec σ l

theorem isEquivalentPatchedK_sound {l1 l2 : Level} (h : isEquivalentPatchedK l1 l2 = true)
    (σ : Nat → Nat) : eval σ l1 = eval σ l2 :=
  isEquivalent_patched_sound isort_spec h σ

theorem complete_imaxNZK {l1 l2 : Level} (h1 : imaxNZ l1 = true) (h2 : imaxNZ l2 = true)
    (h : ∀ σ, eval σ l1 = eval σ l2) : isEquivalentPatchedK l1 l2 = true :=
  complete_imaxNZ isort_spec h1 h2 h

theorem decideEqK_iff (l1 l2 : Level) : decideEqK l1 l2 = true ↔ ∀ σ, eval σ l1 = eval σ l2 :=
  decideEq_iff isort_spec l1 l2

/-! Non-degeneracy (CONTRACT.md, Statement fidelity), by kernel evaluation. `imax u 3` and
`max u 3` (#12747) are identified by the patched `is_equivalent`; `imax (max u 1) u` and `u`
(the smallest residual class) are equal, missed by the patched `is_equivalent`, and found by the
case split; `imax u v` and `max u v` differ and are rejected. -/
unseal normalizePatched normLt in
example : isEquivalentPatchedK (.imax (.param 0) (.succ (.succ (.succ .zero))))
    (.max (.param 0) (.succ (.succ (.succ .zero)))) = true := by decide
unseal normalizePatched normLt in
example : isEquivalentPatchedK (.imax (.max (.param 0) (.succ .zero)) (.param 0)) (.param 0) =
    false := by decide
unseal normalizePatched normLt in
example : decideEqK (.imax (.max (.param 0) (.succ .zero)) (.param 0)) (.param 0) = true := by
  decide
unseal normalizePatched normLt in
example : decideEqK (.imax (.param 0) (.param 1)) (.max (.param 0) (.param 1)) = false := by
  decide

end Formalization.Kernel.LevelEquivDecide
