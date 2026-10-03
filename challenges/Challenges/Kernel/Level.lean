/-
Challenge for Formalization/Kernel/Level.lean (node TB-K-LEVEL).

Written by hand. The statements are the claims; the definitions are what the statements mean, and
comparator checks every one of them against the solution in full (value, type, hints), together
with everything they in turn mention. None of them is a definition hole: `definition_names` in
comparator.json stays empty, because a hole is matched by signature only and its body would then
be the solution's to choose.

The derived `DecidableEq` instance is part of the meaning: `==` on levels elsewhere goes through
it, so it is derived here exactly as in the solution.
-/
namespace Formalization.Kernel.Level

inductive Level where
  | zero
  | succ (l : Level)
  | max (a b : Level)
  | imax (a b : Level)
  | param (n : Nat)
  deriving Repr, DecidableEq, Inhabited

def eval (σ : Nat → Nat) : Level → Nat
  | .zero => 0
  | .succ l => eval σ l + 1
  | .max a b => Nat.max (eval σ a) (eval σ b)
  | .imax a b => if eval σ b = 0 then 0 else Nat.max (eval σ a) (eval σ b)
  | .param n => σ n

def normalizesToZero : Level → Bool
  | .zero => true
  | .param _ => false
  | .succ _ => false
  | .max a b => normalizesToZero a && normalizesToZero b
  | .imax _ b => normalizesToZero b

def isNotZero : Level → Bool
  | .zero => false
  | .param _ => false
  | .succ _ => true
  | .max a b => isNotZero a || isNotZero b
  | .imax _ b => isNotZero b

theorem normalizesToZero_iff : ∀ l, normalizesToZero l = true ↔ ∀ σ, eval σ l = 0 := sorry

theorem isNotZero_iff : ∀ l, isNotZero l = true ↔ ∀ σ, eval σ l ≠ 0 := sorry

end Formalization.Kernel.Level
