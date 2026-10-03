/-
Completeness of the kernel's level equivalence, for a patched `normalize`. Stated, owed.

`is_equivalent l1 l2 = (l1 == l2 || normalize l1 == normalize l2)` (src/kernel/level.cpp at
470d5ce, receipt K095) is incomplete at the pin: `normalize`'s imax case returns `mk_imax`'s
result without normalizing it again, so `imax u 3` and `max u 3` get different normal forms
(leanprover/lean4#12747; reports/2026-10-01-level-equivalence-gap.md). This file states the patch
proposed in reports/2026-10-02-normalize-completeness.md and what is claimed for it.

`normalizePatched` differs from `Formalization.Kernel.LevelGeq.normalize` in one place: when
`mk_imax` returns a `max`, its arguments (already normal forms) go through the same
sort-subsume-deduplicate step as the max case (`maxCore`), with the outer offset pushed inside.
The recursion stays structural.

What is claimed:

* `complete_imaxNZ`: on levels in which every `imax` has a right side that is never zero (the
  fragment of #12747), the patched `is_equivalent` is complete.
* `equiv_iff_caseSplit`: equality under every assignment is decided by comparing patched normal
  forms after substituting, for each zero pattern `z`, `0` for the parameters `z` marks and
  `succ p` for the others. The plain normal form is not complete on levels whose normal form keeps
  an `imax` (`imax (max u 1) u` and `u` are equal, with different normal forms), so the case split
  is needed there.

Floors. Three were stated; two are paid here, and the third is split in two and owed:
1. `eval_normalizePatched` (paid): the patch preserves meaning. The counterpart of the proved
   `eval_normalize`; the only new case is `maxCore` on `maxArgs (mk_imax ..)`.
2. `imaxFree_canonical` (owed): two semantically equal levels whose patched normal forms are
   imax-free have the same patched normal form. Proved here from two sorries:
   2a. `canon_of_imaxFree`: an imax-free patched normal form is `mk_max` of a `Canon` list
       (atoms, strictly sorted, distinct bases, a dominant explicit universe or none);
   2b. `canon_eq_of_listMax`: a `Canon` list is determined by its max-plus function.
3. `imaxFree_normalizePatched` (paid): if every imax right side in `l` is either never zero or
   always zero, the patched normal form of `l` is imax-free; an always-zero level normalizes to
   `zero`.

Evidence for the floors, not a proof: tests/LevelNormalizeComplete.lean and the exhaustive search
in the report (every level up to size 9 over two parameters, size 8 over three, size 11 over one,
and 900,000 random levels over two to four parameters): no pair with imax-free patched normal
forms is semantically equal and structurally different, the patched normalizer is idempotent, and
the case split agrees with the semantic oracle on every level tried.

Crux record (CONTRACT.md). Hard step: floor 2, canonicity of imax-free normal forms (2a and 2b).
Disposition: open (stated, owed). Floor 3's hard step, that a decided guard leaves no imax, is
proved, using the exactness of `is_not_zero` (`isNotZero_iff`) and a zero case carried through
the induction.
-/
import Formalization.Kernel.LevelGeq

namespace Blueprint.Kernel.LevelNormalizeComplete

open Formalization.Kernel.Level (Level eval isNotZero isNotZero_iff)
open Formalization.Kernel.LevelGeq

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

/-! Floor 2 (the crux): imax-free patched normal forms are canonical. Split in two. -/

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

/-- Floor 2a. An imax-free patched normal form is `mk_max` of a canonical list. -/
theorem canon_of_imaxFree {sort : List Level → List Level} (hs : SortSpec sort) {l : Level}
    (h : imaxFree (normalizePatched sort l) = true) :
    ∃ xs, Canon xs ∧ normalizePatched sort l = mkMaxList xs := by
  sorry

/-- Floor 2b. A canonical list is determined by its max-plus function. -/
theorem canon_eq_of_listMax {xs ys : List Level} (hx : Canon xs) (hy : Canon ys)
    (h : ∀ σ, listMax σ xs = listMax σ ys) : xs = ys := by
  sorry

/-- Floor 2, from 2a and 2b. Imax-free patched normal forms are canonical. -/
theorem imaxFree_canonical {sort : List Level → List Level} (hs : SortSpec sort) {l1 l2 : Level}
    (h1 : imaxFree (normalizePatched sort l1) = true)
    (h2 : imaxFree (normalizePatched sort l2) = true)
    (h : ∀ σ, eval σ l1 = eval σ l2) : normalizePatched sort l1 = normalizePatched sort l2 := by
  obtain ⟨xs, cx, ex⟩ := canon_of_imaxFree hs h1
  obtain ⟨ys, cy, ey⟩ := canon_of_imaxFree hs h2
  rw [ex, ey, canon_eq_of_listMax cx cy (fun σ => ?_)]
  rw [← eval_mkMaxList, ← eval_mkMaxList, ← ex, ← ey, eval_normalizePatched hs,
    eval_normalizePatched hs, h]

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

end Blueprint.Kernel.LevelNormalizeComplete
