/-
The additive form of the `normalize` patch for leanprover/lean4#12747
(reports/normalize/normalize-additive.patch; report reports/2026-10-03-patch-additive.md).

The first patch (reports/normalize/normalize-compiled.patch, mirrored by
`LevelEquivDecide.normalizePatched`) changed `normalize` itself. `normalize` also feeds `is_geq`,
whose core is shape-sensitive, so `is_geq` lost 8 of 64,116 enumerated pairs the pin accepts
(reports/2026-10-03-patch-compiled.md). The additive patch keeps the pinned `normalize` and adds a
flag to it:

* `normalize_core(l, false)` is the pinned `normalize`, and `normalize`, `is_geq` and
  `normalizes_to_zero` keep using it;
* `normalize_core(l, true)` is the patched normalizer;
* `is_equivalent(l1, l2) = l1 == l2 || normalize l1 == normalize l2 ||
  normalize_core(l1, true) == normalize_core(l2, true)`.

Mirror: `normalizeFlag sort renorm` is `normalize_core`, `isEquivalentAdd` the new
`is_equivalent`, `isGeqAdd` the new `is_geq` (`isGeqWith` with `normalizeFlag sort false`).

Proved, for every sort meeting `std::sort`'s postcondition:

* `normalizeFlag_false`, `normalizeFlag_true`: the flag's two settings are exactly the pinned
  `normalize` and the patched `normalizePatched`. The refactor (the max case's tail moved into a
  helper both branches call) changes nothing on the pinned side.
* `isGeqAdd_eq`: the new `is_geq` is the pinned `is_geq`, on every pair and at every fuel; so
  `isGeqAdd_of_pin` (no pair the pin accepts is lost) and `isGeqAdd_sound`.
* `isEquivalentAdd_of_pin`: every pair the pinned `is_equivalent` accepts is accepted.
  `isEquivalentAdd_of_patched`: every pair the first patch's `is_equivalent` accepts is accepted.
* `isEquivalentAdd_sound`, and `complete_imaxNZ_add`: complete on #12747's fragment (every `imax`
  right side passes `is_not_zero`), from `LevelEquivDecide.complete_imaxNZ`.

Modelling as in LevelGeq.lean. What is proved is the mirror; its faithfulness to the C++ rests on
reading the patch, and the kernel built with it is checked against the mirror by
tests/LevelAdditiveKernel.lean.

Crux record (CONTRACT.md). Hard step: none; the design was chosen so that monotonicity over the
pin is an equation (`is_geq` unchanged) or a disjunct (`is_equivalent`), at the cost of a second
pair of normalizations when the pinned forms differ. Proving that the middle disjunct is redundant
would need `normalizePatched (normalize l) = normalizePatched l` (true on every level enumerated in
tests/LevelAdditiveKernel.lean, not proved).
-/
import Formalization.Kernel.LevelEquivDecide

namespace Formalization.Kernel.LevelAdditive

open Formalization.Kernel.Level (Level eval)
open Formalization.Kernel.LevelGeq
open Formalization.Kernel.LevelNormalize (isort isort_spec)
open Formalization.Kernel.LevelEquivDecide (maxCore normalizePatched imaxNZ eval_normalizePatched)

/-- `normalize_core(l, renorm_imax)`: with `renorm = false` the pinned `normalize`; with
`renorm = true` a `max` returned by `mk_imax` goes back through the max case. -/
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

/-- `is_geq` over a given normalizer: `LevelGeq.isGeq` with `normalize sort` replaced by `nf`. -/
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

/-- The revised `is_geq`: `is_geq_core` on `normalize_core(·, false)`. -/
def isGeqAdd (sort : List Level → List Level) : Nat → Level → Level → Bool :=
  isGeqWith (normalizeFlag sort false)

/-- The revised `is_equivalent`. -/
def isEquivalentAdd (sort : List Level → List Level) (l1 l2 : Level) : Bool :=
  l1 == l2 || normalizeFlag sort false l1 == normalizeFlag sort false l2 ||
    normalizeFlag sort true l1 == normalizeFlag sort true l2

/-! ## The flag's two settings -/

/-- Unfolding, by the head of `to_offset`. One macro for the three normalizers. -/
macro "unfold_case" h:ident : tactic => `(tactic| (
  split
  · rename_i heq; rw [$h:ident] at heq; cases heq; try rfl
  · rename_i heq; rw [$h:ident] at heq; cases heq; try rfl
  · first
      | (rename_i h1 _; exact absurd $h:ident (h1 _ _))
      | (rename_i _ h2; exact absurd $h:ident (h2 _ _))
      | rfl))

theorem normalize_imax (sort : List Level → List Level) {l a b : Level}
    (h : (toOffset l).1 = .imax a b) :
    normalize sort l = mkSuccN (mkImax (normalize sort a) (normalize sort b)) (toOffset l).2 := by
  rw [normalize]; unfold_case h

theorem normalize_max (sort : List Level → List Level) {l a b : Level}
    (h : (toOffset l).1 = .max a b) :
    normalize sort l = maxCore sort ((maxArgs (.max a b)).attach.flatMap
      (fun x => maxArgs (normalize sort x.1))) (toOffset l).2 := by
  rw [normalize]; unfold_case h

theorem normalize_atom (sort : List Level → List Level) {l : Level}
    (h1 : ∀ a b, (toOffset l).1 ≠ .imax a b) (h2 : ∀ a b, (toOffset l).1 ≠ .max a b) :
    normalize sort l = l := by
  rw [normalize]
  split
  · rename_i heq; exact absurd heq (h1 _ _)
  · rename_i heq; exact absurd heq (h2 _ _)
  · rfl

theorem normalizeFlag_imax (sort : List Level → List Level) (r : Bool) {l a b : Level}
    (h : (toOffset l).1 = .imax a b) :
    normalizeFlag sort r l =
      match r, mkImax (normalizeFlag sort r a) (normalizeFlag sort r b) with
      | true, m@(.max ..) => maxCore sort (maxArgs m) (toOffset l).2
      | _, m => mkSuccN m (toOffset l).2 := by
  rw [normalizeFlag]; unfold_case h

theorem normalizeFlag_max (sort : List Level → List Level) (r : Bool) {l a b : Level}
    (h : (toOffset l).1 = .max a b) :
    normalizeFlag sort r l = maxCore sort ((maxArgs (.max a b)).attach.flatMap
      (fun x => maxArgs (normalizeFlag sort r x.1))) (toOffset l).2 := by
  rw [normalizeFlag]; unfold_case h

theorem normalizeFlag_atom (sort : List Level → List Level) (r : Bool) {l : Level}
    (h1 : ∀ a b, (toOffset l).1 ≠ .imax a b) (h2 : ∀ a b, (toOffset l).1 ≠ .max a b) :
    normalizeFlag sort r l = l := by
  rw [normalizeFlag]
  split
  · rename_i heq; exact absurd heq (h1 _ _)
  · rename_i heq; exact absurd heq (h2 _ _)
  · rfl

theorem normalizePatched_imax (sort : List Level → List Level) {l a b : Level}
    (h : (toOffset l).1 = .imax a b) :
    normalizePatched sort l =
      match mkImax (normalizePatched sort a) (normalizePatched sort b) with
      | m@(.max ..) => maxCore sort (maxArgs m) (toOffset l).2
      | m => mkSuccN m (toOffset l).2 := by
  rw [normalizePatched]; unfold_case h

theorem normalizePatched_max (sort : List Level → List Level) {l a b : Level}
    (h : (toOffset l).1 = .max a b) :
    normalizePatched sort l = maxCore sort ((maxArgs (.max a b)).attach.flatMap
      (fun x => maxArgs (normalizePatched sort x.1))) (toOffset l).2 := by
  rw [normalizePatched]; unfold_case h

theorem normalizePatched_atom (sort : List Level → List Level) {l : Level}
    (h1 : ∀ a b, (toOffset l).1 ≠ .imax a b) (h2 : ∀ a b, (toOffset l).1 ≠ .max a b) :
    normalizePatched sort l = l := by
  rw [normalizePatched]
  split
  · rename_i heq; exact absurd heq (h1 _ _)
  · rename_i heq; exact absurd heq (h2 _ _)
  · rfl

theorem sizeOf_lt_of_mem_maxArgs {l a b x : Level} (hl : sizeOf (Level.max a b) ≤ sizeOf l)
    (hx : x ∈ maxArgs (.max a b)) : sizeOf x < sizeOf l := by
  simp only [maxArgs, List.mem_append] at hx
  rcases hx with hx | hx
  · exact Nat.lt_of_le_of_lt (sizeOf_mem_maxArgs hx) (Nat.lt_of_lt_of_le (sz_max_l _ _) hl)
  · exact Nat.lt_of_le_of_lt (sizeOf_mem_maxArgs hx) (Nat.lt_of_lt_of_le (sz_max_r _ _) hl)

/-- With the flag off, `normalize_core` is the pinned `normalize`. -/
theorem normalizeFlag_false (sort : List Level → List Level) (l : Level) :
    normalizeFlag sort false l = normalize sort l := by
  have hl := sizeOf_toOffset_fst l
  match hT : (toOffset l).1 with
  | .imax a b =>
    rw [hT] at hl
    have sa : sizeOf a < sizeOf l := Nat.lt_of_lt_of_le (sz_imax_l _ _) hl
    have sb : sizeOf b < sizeOf l := Nat.lt_of_lt_of_le (sz_imax_r _ _) hl
    rw [normalizeFlag_imax sort false hT, normalize_imax sort hT, normalizeFlag_false sort a,
      normalizeFlag_false sort b]
  | .max a b =>
    rw [hT] at hl
    have ih : ∀ x ∈ maxArgs (.max a b), normalizeFlag sort false x = normalize sort x := by
      intro x hx
      have sx : sizeOf x < sizeOf l := sizeOf_lt_of_mem_maxArgs hl hx
      exact normalizeFlag_false sort x
    have hf : (fun x : {x // x ∈ maxArgs (.max a b)} => maxArgs (normalizeFlag sort false x.1)) =
        (fun x => maxArgs (normalize sort x.1)) := funext fun x => by rw [ih x.1 x.2]
    rw [normalizeFlag_max sort false hT, normalize_max sort hT, hf]
  | .zero | .param _ | .succ _ =>
    rw [normalizeFlag_atom sort false (by intro _ _ h; rw [hT] at h; cases h)
      (by intro _ _ h; rw [hT] at h; cases h),
      normalize_atom sort (by intro _ _ h; rw [hT] at h; cases h)
      (by intro _ _ h; rw [hT] at h; cases h)]
termination_by sizeOf l
decreasing_by all_goals (simp_wf; assumption)

/-- With the flag on, `normalize_core` is the patched normalizer of the first patch. -/
theorem normalizeFlag_true (sort : List Level → List Level) (l : Level) :
    normalizeFlag sort true l = normalizePatched sort l := by
  have hl := sizeOf_toOffset_fst l
  match hT : (toOffset l).1 with
  | .imax a b =>
    rw [hT] at hl
    have sa : sizeOf a < sizeOf l := Nat.lt_of_lt_of_le (sz_imax_l _ _) hl
    have sb : sizeOf b < sizeOf l := Nat.lt_of_lt_of_le (sz_imax_r _ _) hl
    rw [normalizeFlag_imax sort true hT, normalizePatched_imax sort hT, normalizeFlag_true sort a,
      normalizeFlag_true sort b]
    split
    · rename_i heq; rw [heq]
    · rename_i hne
      split
      · rename_i heq; exact absurd heq (hne _ _ rfl)
      · rfl
  | .max a b =>
    rw [hT] at hl
    have ih : ∀ x ∈ maxArgs (.max a b), normalizeFlag sort true x = normalizePatched sort x := by
      intro x hx
      have sx : sizeOf x < sizeOf l := sizeOf_lt_of_mem_maxArgs hl hx
      exact normalizeFlag_true sort x
    have hf : (fun x : {x // x ∈ maxArgs (.max a b)} => maxArgs (normalizeFlag sort true x.1)) =
        (fun x => maxArgs (normalizePatched sort x.1)) := funext fun x => by rw [ih x.1 x.2]
    rw [normalizeFlag_max sort true hT, normalizePatched_max sort hT, hf]
  | .zero | .param _ | .succ _ =>
    rw [normalizeFlag_atom sort true (by intro _ _ h; rw [hT] at h; cases h)
      (by intro _ _ h; rw [hT] at h; cases h),
      normalizePatched_atom sort (by intro _ _ h; rw [hT] at h; cases h)
      (by intro _ _ h; rw [hT] at h; cases h)]
termination_by sizeOf l
decreasing_by all_goals (simp_wf; assumption)

/-! ## `is_geq`: unchanged -/

/-- `isGeqWith` over the pinned `normalize` is the pinned `is_geq`, at every fuel. -/
theorem isGeqWith_normalize (sort : List Level → List Level) :
    ∀ (n : Nat) (l1 l2 : Level), isGeqWith (normalize sort) n l1 l2 = isGeq sort n l1 l2
  | 0, _, _ => by simp [isGeqWith, isGeq]
  | n + 1, l1, l2 => by
    have ih := isGeqWith_normalize sort n
    simp only [isGeqWith, isGeq]
    generalize normalize sort l1 = a
    generalize normalize sort l2 = b
    unfold isGeqWith.core isGeq.isGeqCore
    simp only [ih]
    rfl

/-- The revised `is_geq` is the pinned `is_geq`, on every pair and at every fuel. -/
theorem isGeqAdd_eq (sort : List Level → List Level) (n : Nat) (l1 l2 : Level) :
    isGeqAdd sort n l1 l2 = isGeq sort n l1 l2 := by
  have : normalizeFlag sort false = normalize sort := funext (normalizeFlag_false sort)
  rw [isGeqAdd, this, isGeqWith_normalize]

/-- Monotonicity over the pin: every pair the pinned `is_geq` accepts, the revised one accepts. -/
theorem isGeqAdd_of_pin {sort : List Level → List Level} {n : Nat} {l1 l2 : Level}
    (h : isGeq sort n l1 l2 = true) : isGeqAdd sort n l1 l2 = true := by
  rw [isGeqAdd_eq]; exact h

/-- The revised `is_geq` is sound. -/
theorem isGeqAdd_sound {sort : List Level → List Level} (hs : SortSpec sort) {n : Nat}
    {l1 l2 : Level} (h : isGeqAdd sort n l1 l2 = true) (σ : Nat → Nat) : eval σ l2 ≤ eval σ l1 := by
  rw [isGeqAdd_eq] at h
  exact isGeq_sound hs n h σ

/-! ## `is_equivalent`: the pin, then the patched forms -/

/-- Every pair the pinned `is_equivalent` accepts, the revised one accepts. -/
theorem isEquivalentAdd_of_pin {sort : List Level → List Level} {l1 l2 : Level}
    (h : LevelNormalize.isEquivalent sort l1 l2 = true) : isEquivalentAdd sort l1 l2 = true := by
  simp only [LevelNormalize.isEquivalent, Bool.or_eq_true] at h
  simp only [isEquivalentAdd, normalizeFlag_false, Bool.or_eq_true]
  exact Or.inl h

/-- Every pair the first patch's `is_equivalent` accepts, the revised one accepts. -/
theorem isEquivalentAdd_of_patched {sort : List Level → List Level} {l1 l2 : Level}
    (h : LevelEquivDecide.isEquivalent (normalizePatched sort) l1 l2 = true) :
    isEquivalentAdd sort l1 l2 = true := by
  simp only [LevelEquivDecide.isEquivalent, Bool.or_eq_true] at h
  simp only [isEquivalentAdd, normalizeFlag_true, Bool.or_eq_true]
  rcases h with h | h
  · exact Or.inl (Or.inl h)
  · exact Or.inr h

/-- The revised `is_equivalent` is sound. -/
theorem isEquivalentAdd_sound {sort : List Level → List Level} (hs : SortSpec sort)
    {l1 l2 : Level} (h : isEquivalentAdd sort l1 l2 = true) (σ : Nat → Nat) :
    eval σ l1 = eval σ l2 := by
  simp only [isEquivalentAdd, normalizeFlag_false, normalizeFlag_true, Bool.or_eq_true,
    beq_iff_eq] at h
  rcases h with (h | h) | h
  · rw [h]
  · rw [← eval_normalize hs σ l1, h, eval_normalize hs σ l2]
  · rw [← eval_normalizePatched hs σ l1, h, eval_normalizePatched hs σ l2]

/-- On #12747's fragment the revised `is_equivalent` is complete. -/
theorem complete_imaxNZ_add {sort : List Level → List Level} (hs : SortSpec sort)
    {l1 l2 : Level} (h1 : imaxNZ l1 = true) (h2 : imaxNZ l2 = true)
    (h : ∀ σ, eval σ l1 = eval σ l2) : isEquivalentAdd sort l1 l2 = true :=
  isEquivalentAdd_of_patched (LevelEquivDecide.complete_imaxNZ hs h1 h2 h)

/-! ## The kernel's sort -/

/-- The revised `is_geq`, with the insertion sort. -/
def isGeqAddK (n : Nat) (l1 l2 : Level) : Bool := isGeqAdd isort n l1 l2

/-- The revised `is_equivalent`, with the insertion sort. -/
def isEquivalentAddK (l1 l2 : Level) : Bool := isEquivalentAdd isort l1 l2

theorem isGeqAddK_of_pin {n : Nat} {l1 l2 : Level} (h : isGeq isort n l1 l2 = true) :
    isGeqAddK n l1 l2 = true :=
  isGeqAdd_of_pin h

theorem isGeqAddK_sound {n : Nat} {l1 l2 : Level} (h : isGeqAddK n l1 l2 = true) (σ : Nat → Nat) :
    eval σ l2 ≤ eval σ l1 :=
  isGeqAdd_sound isort_spec h σ

theorem isEquivalentAddK_of_pin {l1 l2 : Level}
    (h : LevelNormalize.isEquivalentK l1 l2 = true) : isEquivalentAddK l1 l2 = true :=
  isEquivalentAdd_of_pin h

theorem isEquivalentAddK_sound {l1 l2 : Level} (h : isEquivalentAddK l1 l2 = true)
    (σ : Nat → Nat) : eval σ l1 = eval σ l2 :=
  isEquivalentAdd_sound isort_spec h σ

theorem complete_imaxNZ_addK {l1 l2 : Level} (h1 : imaxNZ l1 = true) (h2 : imaxNZ l2 = true)
    (h : ∀ σ, eval σ l1 = eval σ l2) : isEquivalentAddK l1 l2 = true :=
  complete_imaxNZ_add isort_spec h1 h2 h

/-! Non-degeneracy (CONTRACT.md, Statement fidelity), by kernel evaluation. The #12747 pair
`imax u 3` / `max u 3` is accepted by the revised `is_equivalent`; `imax u v` / `max u v`
(not equal) is rejected. The smallest pair the first patch lost from `is_geq`,
`(imax u1 (u0+1))+1 ≥ (imax u0 u1)+1`, is accepted by the revised `is_geq` and rejected by
`is_geq` over the first patch's normalizer. -/
unseal normalizeFlag normalizePatched normalize normLt in
example : isEquivalentAddK (.imax (.param 0) (.succ (.succ (.succ .zero))))
    (.max (.param 0) (.succ (.succ (.succ .zero)))) = true := by decide
unseal normalizeFlag normalizePatched normalize normLt in
example : isEquivalentAddK (.imax (.param 0) (.param 1)) (.max (.param 0) (.param 1)) = false := by
  decide
unseal normalizeFlag normalizePatched normalize normLt isGeqWith in
example : isGeqAddK 8 (.succ (.imax (.param 1) (.succ (.param 0))))
    (.succ (.imax (.param 0) (.param 1))) = true := by decide
unseal normalizeFlag normalizePatched normalize normLt isGeqWith in
example : isGeqWith (normalizePatched isort) 8 (.succ (.imax (.param 1) (.succ (.param 0))))
    (.succ (.imax (.param 0) (.param 1))) = false := by decide

end Formalization.Kernel.LevelAdditive
