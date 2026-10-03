/-
Challenge for the parts of Formalization/Kernel/Expr.lean that the statements in
Challenges/Kernel/NestedGuard.lean mention: names, the expression type, and the two traversals
`anyName` and `anyConst` (the C++ `find` with a name predicate).

Written by hand from the solution's source and kept identical to it, because comparator compares
each definition here, with everything it mentions, against the solution's. The derived instances
are derived exactly as in the solution. No definition holes.
-/
import Challenges.Kernel.Level

namespace Formalization.Kernel.Expr

open Formalization.Kernel.Level (Level)

/-- Hierarchical names, root first. -/
abbrev Name := List String

/-- Kernel expressions (src/kernel/expr.h), without metavariables. -/
inductive Expr where
  | bvar (i : Nat)
  | fvar (id : Nat)
  | sort (l : Level)
  | const (n : Name) (ls : List Level)
  | app (f a : Expr)
  | lam (t b : Expr)
  | pi (t b : Expr)
  | letE (t v b : Expr)
  | lit (v : Nat)
  | mdata (e : Expr)
  | proj (s : Name) (i : Nat) (e : Expr)
  deriving Repr, DecidableEq, Inhabited

namespace Expr

/-- `find(e, pred)` succeeds, for a predicate on constants and projection structure names. -/
def anyName (p : Name → Bool) : Expr → Bool
  | .const n _ => p n
  | .app f a => anyName p f || anyName p a
  | .lam t b | .pi t b => anyName p t || anyName p b
  | .letE t v b => anyName p t || anyName p v || anyName p b
  | .mdata e => anyName p e
  | .proj s _ e => p s || anyName p e
  | _ => false

/-- `find(e, is_constant(·) && p(const_name(·)))`: constants only, as `has_ind_occ` and the
nestedness test use it. -/
def anyConst (p : Name → Bool) : Expr → Bool
  | .const n _ => p n
  | .app f a => anyConst p f || anyConst p a
  | .lam t b | .pi t b => anyConst p t || anyConst p b
  | .letE t v b => anyConst p t || anyConst p v || anyConst p b
  | .mdata e | .proj _ _ e => anyConst p e
  | _ => false

end Expr

end Formalization.Kernel.Expr
