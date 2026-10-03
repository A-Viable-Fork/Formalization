/-
Challenge for Formalization/Kernel/LevelNormalize.lean (node TB-K-LEVELNORM).

Written by hand: `is_equivalent`, an insertion sort standing for `std::sort`, the kernel's
functions with that sort fixed, and the five claims. All definitions are compared in full by
comparator, none is a hole (see Challenges/Kernel/Level.lean).
-/
import Challenges.Kernel.LevelGeq

namespace Formalization.Kernel.LevelNormalize

open Formalization.Kernel.Level (Level eval)
open Formalization.Kernel.LevelGeq

def isEquivalent (sort : List Level → List Level) (l1 l2 : Level) : Bool :=
  l1 == l2 || normalize sort l1 == normalize sort l2

def insertK (x : Level) : List Level → List Level
  | [] => [x]
  | y :: ys => if normLt y x then y :: insertK x ys else x :: y :: ys

def isort : List Level → List Level
  | [] => []
  | x :: xs => insertK x (isort xs)

def normalizeK (l : Level) : Level := normalize isort l

def isEquivalentK (l1 l2 : Level) : Bool := isEquivalent isort l1 l2

/-! The claims. -/

theorem isEquivalent_sound {sort : List Level → List Level} (hs : SortSpec sort) {l1 l2 : Level}
    (h : isEquivalent sort l1 l2 = true) (σ : Nat → Nat) : eval σ l1 = eval σ l2 := sorry

theorem isort_spec : SortSpec isort := sorry

theorem normalize_sort_indep {s1 s2 : List Level → List Level} (h1 : SortSpec s1)
    (h2 : SortSpec s2) (l : Level) : normalize s1 l = normalize s2 l := sorry

theorem eval_normalizeK (σ : Nat → Nat) (l : Level) : eval σ (normalizeK l) = eval σ l := sorry

theorem isEquivalentK_sound {l1 l2 : Level} (h : isEquivalentK l1 l2 = true) (σ : Nat → Nat) :
    eval σ l1 = eval σ l2 := sorry

end Formalization.Kernel.LevelNormalize
