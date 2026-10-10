/-
Challenge for the parts of Formalization/Kernel/Expr.lean that the statements in
Challenges/Kernel/NestedGuard.lean, InductiveUniform.lean and ExprData.lean mention: names, the
expression type, application spines, `instantiate_rev` for free variables, and the traversals
`anyName`, `anyConst` and `anyFVar`.

Written by hand from the solution's source and kept identical to it, because comparator compares
each definition here, with everything it mentions, against the solution's. The derived instances
are derived exactly as in the solution. No definition holes.
-/
import Challenges.Kernel.Level

namespace Formalization.Kernel.Expr

open Formalization.Kernel.Level (Level)

/-- Hierarchical names, root first. -/
abbrev Name := List String

/-- `name::replace_prefix(p, p')`. -/
def replacePrefix (n p p' : Name) : Name :=
  if p.isPrefixOf n then p' ++ n.drop p.length else n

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

/-- `get_app_fn`. -/
def getAppFn : Expr → Expr
  | .app f _ => getAppFn f
  | e => e

/-- `get_app_args`, in application order. -/
def getAppArgs : Expr → List Expr
  | .app f a => getAppArgs f ++ [a]
  | _ => []

/-- `mk_app(f, args)`. -/
def mkAppN (f : Expr) : List Expr → Expr
  | [] => f
  | a :: as => mkAppN (.app f a) as

/-- `has_loose_bvars` above offset `k`: some bound variable not bound inside `e` escapes the
`k` innermost binders. -/
def hasLooseBVarGE : Expr → Nat → Bool
  | .bvar i, k => k ≤ i
  | .app f a, k => hasLooseBVarGE f k || hasLooseBVarGE a k
  | .lam t b, k | .pi t b, k => hasLooseBVarGE t k || hasLooseBVarGE b (k + 1)
  | .letE t v b, k => hasLooseBVarGE t k || hasLooseBVarGE v k || hasLooseBVarGE b (k + 1)
  | .mdata e, k | .proj _ _ e, k => hasLooseBVarGE e k
  | _, _ => false

/-- `has_loose_bvars`. -/
def hasLooseBVars (e : Expr) : Bool := hasLooseBVarGE e 0

/-- `lift_loose_bvars(e, s, d)`: add `d` to every bound variable at or above `s`. -/
def liftLoose (d : Nat) : Expr → Nat → Expr
  | .bvar i, s => if s ≤ i then .bvar (i + d) else .bvar i
  | .app f a, s => .app (liftLoose d f s) (liftLoose d a s)
  | .lam t b, s => .lam (liftLoose d t s) (liftLoose d b (s + 1))
  | .pi t b, s => .pi (liftLoose d t s) (liftLoose d b (s + 1))
  | .letE t v b, s => .letE (liftLoose d t s) (liftLoose d v s) (liftLoose d b (s + 1))
  | .mdata e, s => .mdata (liftLoose d e s)
  | .proj n i e, s => .proj n i (liftLoose d e s)
  | e, _ => e

/-- `instantiate(e, v)` at offset `k`: replace bound variable `k` by `v` (lifted past the `k`
binders crossed) and lower the bound variables above it. -/
def instantiate1 (v : Expr) : Expr → Nat → Expr
  | .bvar i, k => if i < k then .bvar i else if i = k then liftLoose k v 0 else .bvar (i - 1)
  | .app f a, k => .app (instantiate1 v f k) (instantiate1 v a k)
  | .lam t b, k => .lam (instantiate1 v t k) (instantiate1 v b (k + 1))
  | .pi t b, k => .pi (instantiate1 v t k) (instantiate1 v b (k + 1))
  | .letE t w b, k => .letE (instantiate1 v t k) (instantiate1 v w k) (instantiate1 v b (k + 1))
  | .mdata e, k => .mdata (instantiate1 v e k)
  | .proj n i e, k => .proj n i (instantiate1 v e k)
  | e, _ => e

/-- Position of `x` in `xs`, from the end: `abstract` maps the last free variable to the
innermost bound variable. C++ scans from the end, so with repeats the last occurrence wins. -/
def revIndexOf (xs : List Nat) (x : Nat) : Option Nat :=
  match xs.reverse.findIdx? (· == x) with
  | some j => some j
  | none => none

/-- `abstract(e, n, fvars)` at offset `k`: free variable `fvars[i]` becomes bound variable
`k + n - 1 - i`. -/
def abstractFV (ps : List Nat) : Expr → Nat → Expr
  | .fvar x, k => match revIndexOf ps x with
    | some j => .bvar (k + j)
    | none => .fvar x
  | .app f a, k => .app (abstractFV ps f k) (abstractFV ps a k)
  | .lam t b, k => .lam (abstractFV ps t k) (abstractFV ps b (k + 1))
  | .pi t b, k => .pi (abstractFV ps t k) (abstractFV ps b (k + 1))
  | .letE t v b, k => .letE (abstractFV ps t k) (abstractFV ps v k) (abstractFV ps b (k + 1))
  | .mdata e, k => .mdata (abstractFV ps e k)
  | .proj n i e, k => .proj n i (abstractFV ps e k)
  | e, _ => e

/-- `instantiate_rev(e, n, fvars)` at offset `k`, for free-variable substitutions (which need no
lifting): bound variable `k + j`, `j < n`, becomes `fvars[n - 1 - j]`; those above drop by `n`. -/
def instantiateRevFV (ps : List Nat) : Expr → Nat → Expr
  | .bvar i, k =>
    if i < k then .bvar i
    else if i - k < ps.length then
      match ps[ps.length - 1 - (i - k)]? with
      | some x => .fvar x
      | none => .bvar i
    else .bvar (i - ps.length)
  | .app f a, k => .app (instantiateRevFV ps f k) (instantiateRevFV ps a k)
  | .lam t b, k => .lam (instantiateRevFV ps t k) (instantiateRevFV ps b (k + 1))
  | .pi t b, k => .pi (instantiateRevFV ps t k) (instantiateRevFV ps b (k + 1))
  | .letE t v b, k =>
    .letE (instantiateRevFV ps t k) (instantiateRevFV ps v k) (instantiateRevFV ps b (k + 1))
  | .mdata e, k => .mdata (instantiateRevFV ps e k)
  | .proj n i e, k => .proj n i (instantiateRevFV ps e k)
  | e, _ => e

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

/-- Some free variable satisfies `p`. -/
def anyFVar (p : Nat → Bool) : Expr → Bool
  | .fvar x => p x
  | .app f a => anyFVar p f || anyFVar p a
  | .lam t b | .pi t b => anyFVar p t || anyFVar p b
  | .letE t v b => anyFVar p t || anyFVar p v || anyFVar p b
  | .mdata e | .proj _ _ e => anyFVar p e
  | _ => false

end Expr

end Formalization.Kernel.Expr
