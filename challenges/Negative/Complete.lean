/-
Negative control (scripts/gold.sh): a challenge stronger than what is proved, which comparator
must reject through the same path as the real challenges.

`isEquivalentK_sound` is restated as an equivalence: `is_equivalent` would then be complete as
well as sound. That is false at the pin (TB-K-LEVELEQ: `imax u 3` and `max u 3` are equal under
every assignment and are not identified), so no solution can prove it. Expected verdict: rejected,
"theorem statement do not match" on `isEquivalentK_sound`.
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

def isEquivalentK (l1 l2 : Level) : Bool := isEquivalent isort l1 l2

theorem isEquivalentK_sound {l1 l2 : Level} :
    isEquivalentK l1 l2 = true ↔ ∀ σ : Nat → Nat, eval σ l1 = eval σ l2 := sorry

end Formalization.Kernel.LevelNormalize
