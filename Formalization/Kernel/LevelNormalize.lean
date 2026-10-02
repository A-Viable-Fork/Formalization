/-
Soundness of the kernel's level normalizer and of level equivalence (src/kernel/level.cpp at
470d5ce). `is_equivalent` decides definitional equality of universe levels, so it gates every
`Sort u =?= Sort v` the type checker meets; a true answer on two levels that differ under some
assignment would identify two different universes.

    bool is_equivalent(level const & lhs, level const & rhs) {
        return lhs == rhs || normalize(lhs) == normalize(rhs);
    }

The mirror of `normalize` and its helpers (`to_offset`, `push_max_args`, `is_norm_lt`, `mk_succ`,
`mk_max`, `mk_imax`) is the one in Formalization/Kernel/LevelGeq.lean, where `eval_normalize`
proves that it preserves meaning for every sort meeting `std::sort`'s postcondition. This file
adds `is_equivalent` and closes the modelling gap left by abstracting `std::sort`:

1. An insertion sort meets the postcondition (`isort_spec`), so the hypothesis is satisfiable.
2. `normalize` does not depend on which sorted permutation the sort returns
   (`normalize_sort_indep`): two permutations of one list that are both sorted by `is_norm_lt`
   are equal (`eq_of_perm_of_sorted`), because `is_norm_lt` is a strict total order. So the
   mirror computes the same normal form as the C++ for whatever `std::sort` returns, and
   `normalize isort` is the kernel's `normalize`.
3. `eval (normalize isort l) = eval l` for every level and assignment (`eval_normalizeK`), and
   `is_equivalent l1 l2 = true` implies `l1` and `l2` are equal under every assignment
   (`isEquivalent_sound`, `isEquivalentK_sound`).

The converse fails: `imax u 3` and `max u 3` are equal under every assignment and normalize to
different forms (leanprover/lean4#12747, tests/LevelEquivGap.lean). Only soundness is claimed.

Level equality `==` is structural, as the C++ `operator==` is (it compares kind, hash, depth,
then children). Level metavariables are omitted and parameter names are `Nat`, as in
LevelGeq.lean. What is proved is the mirror; its faithfulness rests on reading the receipted
source and on tests/LevelNormalizeDiff.lean, which compares the mirror's `is_equivalent` with the
compiled kernel's.

Crux record (CONTRACT.md). Hard step: the explicit-universe step of `normalize`, the one place
sortedness is needed for meaning to be preserved. Disposition: proved in LevelGeq.lean
(`listMax_dropExplicit`) and reused. Second hard step: that the abstract sort stands for
`std::sort`. Disposition: proved; the normal form is the same for every sort meeting the
postcondition, since sorted permutations under a strict total order are unique.
-/
import Formalization.Kernel.LevelGeq

namespace Formalization.Kernel.LevelNormalize

open Formalization.Kernel.Level (Level eval)
open Formalization.Kernel.LevelGeq

/-- `is_equivalent`. -/
def isEquivalent (sort : List Level → List Level) (l1 l2 : Level) : Bool :=
  l1 == l2 || normalize sort l1 == normalize sort l2

/-- `is_equivalent` is sound for every sort meeting `std::sort`'s postcondition. -/
theorem isEquivalent_sound {sort : List Level → List Level} (hs : SortSpec sort) {l1 l2 : Level}
    (h : isEquivalent sort l1 l2 = true) (σ : Nat → Nat) : eval σ l1 = eval σ l2 := by
  simp only [isEquivalent, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with h | h
  · rw [h]
  · rw [← eval_normalize hs σ l1, h, eval_normalize hs σ l2]

/-! ## The order laws `std::sort` needs -/

theorem normLt_asymm {a b : Level} (h : normLt a b = true) : normLt b a = false := by
  cases h' : normLt b a
  · rfl
  · have := normLt_trans h h'
    rw [normLt_irrefl] at this
    exact Bool.noConfusion this

/-- Not-less-than is transitive (`is_norm_lt` is a strict weak order). -/
theorem not_normLt_trans {a b c : Level} (hab : normLt b a = false) (hbc : normLt c b = false) :
    normLt c a = false := by
  cases h : normLt c a
  · rfl
  · cases hb : normLt b c
    · have := normLt_total hb hbc
      subst this
      rw [h] at hab
      exact Bool.noConfusion hab
    · rw [normLt_trans hb h] at hab
      exact Bool.noConfusion hab

/-! ## A sort meeting the postcondition -/

/-- Insert into a list sorted by `normLt`, after every element below `x`. -/
def insertK (x : Level) : List Level → List Level
  | [] => [x]
  | y :: ys => if normLt y x then y :: insertK x ys else x :: y :: ys

/-- Insertion sort by `normLt`. -/
def isort : List Level → List Level
  | [] => []
  | x :: xs => insertK x (isort xs)

theorem insertK_perm (x : Level) : ∀ ys : List Level, (insertK x ys).Perm (x :: ys)
  | [] => List.Perm.refl _
  | y :: ys => by
      unfold insertK
      split
      · exact List.Perm.trans (List.Perm.cons y (insertK_perm x ys)) (List.Perm.swap x y ys)
      · exact List.Perm.refl _

theorem mem_insertK {x z : Level} {ys : List Level} (h : z ∈ insertK x ys) : z = x ∨ z ∈ ys := by
  have := (insertK_perm x ys).mem_iff.1 h
  simpa using this

theorem insertK_sorted (x : Level) : ∀ ys : List Level,
    ys.Pairwise (fun a b => normLt b a = false) →
    (insertK x ys).Pairwise (fun a b => normLt b a = false)
  | [], _ => List.pairwise_singleton _ _
  | y :: ys, hs => by
      rw [List.pairwise_cons] at hs
      unfold insertK
      split
      · rename_i hyx
        refine List.pairwise_cons.2 ⟨fun z hz => ?_, insertK_sorted x ys hs.2⟩
        rcases mem_insertK hz with hz | hz
        · subst hz; exact normLt_asymm hyx
        · exact hs.1 z hz
      · rename_i hyx
        have hyx : normLt y x = false := by simpa using hyx
        refine List.pairwise_cons.2 ⟨fun z hz => ?_, List.pairwise_cons.2 hs⟩
        simp only [List.mem_cons] at hz
        rcases hz with hz | hz
        · subst hz; exact hyx
        · exact not_normLt_trans hyx (hs.1 z hz)

theorem isort_spec : SortSpec isort := by
  intro xs
  induction xs with
  | nil => exact ⟨List.Perm.refl _, List.Pairwise.nil⟩
  | cons x xs ih =>
    exact ⟨List.Perm.trans (insertK_perm x _) (List.Perm.cons x ih.1), insertK_sorted x _ ih.2⟩

/-! ## The normal form does not depend on the sort -/

/-- Two permutations of one list, both sorted by `normLt`, are equal. -/
theorem eq_of_perm_of_sorted : ∀ {xs ys : List Level}, xs.Perm ys →
    xs.Pairwise (fun a b => normLt b a = false) → ys.Pairwise (fun a b => normLt b a = false) →
    xs = ys
  | [], [], _, _, _ => rfl
  | [], _ :: _, p, _, _ => absurd (List.Perm.length_eq p).symm (Nat.succ_ne_zero _)
  | _ :: _, [], p, _, _ => absurd (List.Perm.length_eq p) (Nat.succ_ne_zero _)
  | x :: xs, y :: ys, p, hx, hy => by
      rw [List.pairwise_cons] at hx hy
      have hxy : x = y := by
        apply Classical.byContradiction
        intro hne
        have hx_in : x ∈ ys := by
          have := p.mem_iff.1 (List.mem_cons_self ..)
          simp only [List.mem_cons] at this
          exact this.resolve_left hne
        have hy_in : y ∈ xs := by
          have := p.mem_iff.2 (List.mem_cons_self ..)
          simp only [List.mem_cons] at this
          exact this.resolve_left (Ne.symm hne)
        exact hne (normLt_total (hy.1 x hx_in) (hx.1 y hy_in))
      subst hxy
      rw [eq_of_perm_of_sorted (List.Perm.cons_inv p) hx.2 hy.2]

/-- `normalize` gives the same level for every sort meeting `std::sort`'s postcondition. -/
theorem normalize_sort_indep {s1 s2 : List Level → List Level} (h1 : SortSpec s1)
    (h2 : SortSpec s2) (l : Level) : normalize s1 l = normalize s2 l := by
  rw [normalize, normalize]
  have hl := sizeOf_toOffset_fst l
  split
  · rename_i a b heq
    rw [heq] at hl
    have sa : sizeOf a < sizeOf l := Nat.lt_of_lt_of_le (sz_imax_l _ _) hl
    have sb : sizeOf b < sizeOf l := Nat.lt_of_lt_of_le (sz_imax_r _ _) hl
    rw [normalize_sort_indep h1 h2 a, normalize_sort_indep h1 h2 b]
  · rename_i a b heq
    rw [heq] at hl
    have ih : ∀ x ∈ maxArgs (.max a b), normalize s1 x = normalize s2 x := by
      intro x hx
      have sx : sizeOf x < sizeOf l := by
        simp only [maxArgs, List.mem_append] at hx
        rcases hx with hx | hx
        · exact Nat.lt_of_le_of_lt (sizeOf_mem_maxArgs hx) (Nat.lt_of_lt_of_le (sz_max_l _ _) hl)
        · exact Nat.lt_of_le_of_lt (sizeOf_mem_maxArgs hx) (Nat.lt_of_lt_of_le (sz_max_r _ _) hl)
      exact normalize_sort_indep h1 h2 x
    have hf : (fun x : {x // x ∈ maxArgs (.max a b)} => maxArgs (normalize s1 x.1)) =
        (fun x => maxArgs (normalize s2 x.1)) := funext fun x => by rw [ih x.1 x.2]
    dsimp only
    rw [hf]
    generalize (maxArgs (.max a b)).attach.flatMap (fun x => maxArgs (normalize s2 x.1)) = F
    rw [eq_of_perm_of_sorted ((h1 F).1.trans (h2 F).1.symm) (h1 F).2 (h2 F).2]
  · rfl
termination_by sizeOf l
decreasing_by all_goals (simp_wf; assumption)

/-- `is_equivalent` gives the same answer for every sort meeting the postcondition. -/
theorem isEquivalent_sort_indep {s1 s2 : List Level → List Level} (h1 : SortSpec s1)
    (h2 : SortSpec s2) (l1 l2 : Level) : isEquivalent s1 l1 l2 = isEquivalent s2 l1 l2 := by
  simp only [isEquivalent, normalize_sort_indep h1 h2]

/-! ## The kernel's functions, with the sort fixed -/

/-- The kernel's `normalize`: by `normalize_sort_indep`, any `std::sort` result gives this. -/
def normalizeK (l : Level) : Level := normalize isort l

/-- The kernel's `is_equivalent`. -/
def isEquivalentK (l1 l2 : Level) : Bool := isEquivalent isort l1 l2

/-- `normalize` preserves meaning: for every level and every assignment. -/
theorem eval_normalizeK (σ : Nat → Nat) (l : Level) : eval σ (normalizeK l) = eval σ l :=
  eval_normalize isort_spec σ l

/-- `is_equivalent` is sound: equivalent levels are equal under every assignment. -/
theorem isEquivalentK_sound {l1 l2 : Level} (h : isEquivalentK l1 l2 = true) (σ : Nat → Nat) :
    eval σ l1 = eval σ l2 :=
  isEquivalent_sound isort_spec h σ

/-! Non-degeneracy (CONTRACT.md, Statement fidelity): `is_equivalent` identifies syntactically
different levels, including one where the explicit-universe step needs the sort
(`max 3 (max 1 u)` and `max u 3`), and misses the known gap (`imax u 3` and `max u 3`, equal
under every assignment). Checked by kernel evaluation of the well-founded definitions. -/
unseal normalize normLt in
example : isEquivalentK (.max (.param 0) .zero) (.param 0) = true := by decide
unseal normalize normLt in
example : isEquivalentK (.max (.succ (.succ (.succ .zero))) (.max (.succ .zero) (.param 0)))
    (.max (.param 0) (.succ (.succ (.succ .zero)))) = true := by decide
unseal normalize normLt in
example : isEquivalentK (.imax (.param 0) (.succ (.succ (.succ .zero))))
    (.max (.param 0) (.succ (.succ (.succ .zero)))) = false := by decide

end Formalization.Kernel.LevelNormalize
