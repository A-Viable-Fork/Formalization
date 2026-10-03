/-
Negative control (scripts/gold.sh): the statement text of `normalizesToZero_iff` is unchanged,
but the definition it mentions is changed so that the claim becomes stronger than what is proved.

Here `normalizesToZero` reads `imax a b` as `max a b`, so the claim says `imax a b` is always zero
only when both sides are. That is false (`imax 1 0` is always zero), and it is not what the solution
defines. Comparator checks definitions in full, so the expected verdict is rejected,
"Const does not match" on `normalizesToZero`. Listing `normalizesToZero` as a definition hole
would hide exactly this change, which is why the real challenges list none.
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
  | .imax a b => normalizesToZero a && normalizesToZero b

theorem normalizesToZero_iff : ∀ l, normalizesToZero l = true ↔ ∀ σ, eval σ l = 0 := sorry

end Formalization.Kernel.Level
