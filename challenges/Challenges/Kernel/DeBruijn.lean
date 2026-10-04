/-
Challenge for Formalization/Kernel/DeBruijn.lean (draft node for the kernel's de Bruijn operations
at 470d5ce: instantiate.cpp, abstract.cpp, expr.cpp and the beta step of type_checker.cpp).

Written from the solution's source and kept identical to it in every definition: the list helper
`nth`, `fvars`, the range, the substitution semantics (`upRen`, `rename`, `up`, `subst`, `upN`,
`scons`, `instSubst`, `liftRen`, `lowerRen`), the code mirrors (`replaceOff`, `isAtom`, the
callbacks and `lift`, `lower`, `instantiate`, `instantiateRev`, `looseAt`, `hasLooseBVar`,
`absLoop`, `abstract`, `abstractAt`, `getAppRevArgs`, `mkRevAppLoop`, `mkRevApp`, `isApp`,
`isLam`, `peel`, `betaFin`, `betaStep`, `lams`, `beta1`, `betaSeq`, `betaRest`, `applyBetaRec`,
`applyBeta`, `isHeadBeta`, `headBetaStep`, `cheapPeel`, `cheapBeta`), the wrong mirrors and the
example terms. Every definition is compared in full by comparator, none is a hole, and none
derives an instance. The statements are the solution's, with `sorry` proofs; the solution's
auxiliary lemmas are not restated.

The claims: each operation is the substitution semantics, early exits included; abstract and
instantiate round trips; lift and lower laws; the loose range after each operation; the beta step
of `whnf_core`, `apply_beta`, `head_beta_reduce` and `cheap_beta_reduce` instantiate the body with
the arguments last first and apply the rest in order, which is successive one-argument beta;
wrong-order and off-by-one mirrors refuted.
-/
import Challenges.Kernel.Expr
import Challenges.Kernel.ExprData

namespace Formalization.Kernel.DeBruijn
open Formalization.Kernel.Expr (Expr)
open Formalization.Kernel.Expr.Expr (mkAppN getAppFn getAppArgs liftLoose instantiate1 anyFVar)
open Formalization.Kernel.ExprData (lbr ofExpr LooseIn)
/-! ## Lists, without the core lemmas that reach `omega` -/

/-- `subst[i]`, with a default outside the list (never read by the C++). -/
def nth {α : Type} (d : α) : List α → Nat → α
  | [], _ => d
  | a :: _, 0 => a
  | _ :: l, i + 1 => nth d l i
/-- The ids of a list of free variables, as terms. -/
def fvars (ps : List Nat) : List Expr := ps.map .fvar
/-! ## The loose range, and the substitution semantics -/

/-- One more than the largest loose bound-variable index: `get_loose_bvar_range`. -/
def range : Expr → Nat
  | .bvar i => i + 1
  | .app f a => max (range f) (range a)
  | .lam t b | .pi t b => max (range t) (range b - 1)
  | .letE t v b => max (max (range t) (range v)) (range b - 1)
  | .mdata e | .proj _ _ e => range e
  | _ => 0
/-- The cached `has_fvar` flag (exact by TB-K-EXPRDATA, `occFVar_ofExpr`). -/
def hasFVar (e : Expr) : Bool := anyFVar (fun _ => true) e
/-- The range is TB-K-EXPRDATA's `lbr`, which the cached word holds exactly (`range_data`). -/
theorem range_eq_lbr : ∀ e : Expr, range e = lbr (ofExpr e) :=
  sorry
/-- Renaming under a binder. -/
def upRen (ρ : Nat → Nat) : Nat → Nat
  | 0 => 0
  | i + 1 => ρ i + 1
/-- Renaming of bound variables: `bvar i` becomes `bvar (ρ i)`, adjusted under binders. -/
def rename (ρ : Nat → Nat) : Expr → Expr
  | .bvar i => .bvar (ρ i)
  | .app f a => .app (rename ρ f) (rename ρ a)
  | .lam t b => .lam (rename ρ t) (rename (upRen ρ) b)
  | .pi t b => .pi (rename ρ t) (rename (upRen ρ) b)
  | .letE t v b => .letE (rename ρ t) (rename ρ v) (rename (upRen ρ) b)
  | .mdata e => .mdata (rename ρ e)
  | .proj s i e => .proj s i (rename ρ e)
  | e => e
/-- A substitution under a binder: variable 0 is the binder's, the others are shifted past it. -/
def up (σ : Nat → Expr) : Nat → Expr
  | 0 => .bvar 0
  | i + 1 => rename Nat.succ (σ i)
/-- Parallel substitution: `bvar i` becomes `σ i`, adjusted under binders. -/
def subst (σ : Nat → Expr) : Expr → Expr
  | .bvar i => σ i
  | .app f a => .app (subst σ f) (subst σ a)
  | .lam t b => .lam (subst σ t) (subst (up σ) b)
  | .pi t b => .pi (subst σ t) (subst (up σ) b)
  | .letE t v b => .letE (subst σ t) (subst σ v) (subst (up σ) b)
  | .mdata e => .mdata (subst σ e)
  | .proj s i e => .proj s i (subst σ e)
  | e => e
/-- `up` applied `k` times: the substitution seen under `k` binders. -/
def upN : Nat → (Nat → Expr) → Nat → Expr
  | 0, σ => σ
  | k + 1, σ => up (upN k σ)
/-- `vs[0], vs[1], …` for the first variables, then `σ` for the rest, renumbered from 0. -/
def scons : List Expr → (Nat → Expr) → Nat → Expr
  | [], σ, i => σ i
  | v :: _, _, 0 => v
  | _ :: vs, σ, i + 1 => scons vs σ i
/-- The specification of `instantiate(e, s, n, vs)`: the variables below `s` stay, the next `n`
are `vs`, the ones above drop by `n`. -/
def instSubst (s : Nat) (vs : List Expr) (i : Nat) : Expr :=
  if i < s then .bvar i else scons vs (fun j => .bvar (j + s)) (i - s)
/-- The specification of `lift_loose_bvars(e, s, d)`. -/
def liftRen (s d i : Nat) : Nat := if i < s then i else i + d
/-- The specification of `lower_loose_bvars(e, s, d)`. -/
def lowerRen (s d i : Nat) : Nat := if i < s then i else i - d
/-- Composition of substitutions. -/
theorem subst_subst : ∀ (e : Expr) (σ τ : Nat → Expr),
    subst τ (subst σ e) = subst (fun i => subst τ (σ i)) e :=
  sorry
theorem upN_lt : ∀ (k : Nat) (σ : Nat → Expr) (i : Nat), i < k → upN k σ i = .bvar i :=
  sorry
/-- Under `k` binders, the substituted term is lifted by exactly `k`. -/
theorem upN_add : ∀ (k : Nat) (σ : Nat → Expr) (j : Nat), upN k σ (k + j) = rename (· + k) (σ j) :=
  sorry
/-! ## The code: `replace` and the callbacks -/

/-- `replace_rec_fn::apply` (replace_fn.cpp), without its cache: the callback sees each subterm
with the number of binders crossed; `some r` replaces it, `none` descends into the children. -/
def replaceOff (f : Expr → Nat → Option Expr) : Expr → Nat → Expr
  | .app a b, k => (f (.app a b) k).getD (.app (replaceOff f a k) (replaceOff f b k))
  | .lam t b, k => (f (.lam t b) k).getD (.lam (replaceOff f t k) (replaceOff f b (k + 1)))
  | .pi t b, k => (f (.pi t b) k).getD (.pi (replaceOff f t k) (replaceOff f b (k + 1)))
  | .letE t v b, k => (f (.letE t v b) k).getD
      (.letE (replaceOff f t k) (replaceOff f v k) (replaceOff f b (k + 1)))
  | .mdata e, k => (f (.mdata e) k).getD (.mdata (replaceOff f e k))
  | .proj s i e, k => (f (.proj s i e) k).getD (.proj s i (replaceOff f e k))
  | e, k => (f e k).getD e
/-- Terms without children. -/
def isAtom : Expr → Bool
  | .bvar _ | .fvar _ | .sort _ | .const _ _ | .lit _ => true
  | _ => false
/-! ### `lift_loose_bvars` and `lower_loose_bvars` (expr.cpp 417-463) -/

/-- The callback of `lift_loose_bvars` (expr.cpp 451-461). -/
def liftCb (s d : Nat) (m : Expr) (off : Nat) : Option Expr :=
  if range m ≤ s + off then some m
  else match m with
    | .bvar i => if s + off ≤ i then some (.bvar (i + d)) else none
    | _ => none
/-- `lift_loose_bvars(e, s, d)`: add `d` to the loose bound variables at or above `s`. -/
def lift (e : Expr) (s d : Nat) : Expr :=
  if d = 0 ∨ range e ≤ s then e else replaceOff (liftCb s d) e 0
/-- The callback of `lower_loose_bvars` (expr.cpp 421-433). -/
def lowerCb (s d : Nat) (m : Expr) (off : Nat) : Option Expr :=
  if range m ≤ s + off then some m
  else match m with
    | .bvar i => if s + off ≤ i then some (.bvar (i - d)) else none
    | _ => none
/-- `lower_loose_bvars(e, s, d)`: subtract `d` from the loose bound variables at or above `s`
(precondition `s ≥ d`, asserted). -/
def lower (e : Expr) (s d : Nat) : Expr :=
  if d = 0 ∨ range e ≤ s then e else replaceOff (lowerCb s d) e 0
/-- `lift_loose_bvars` is the renaming `liftRen`, early exits included. -/
theorem lift_eq (e : Expr) (s d : Nat) : lift e s d = rename (liftRen s d) e :=
  sorry
/-- `lower_loose_bvars` is the renaming `lowerRen`, given its precondition `d ≤ s`. -/
theorem lower_eq (e : Expr) {s d : Nat} (hd : d ≤ s) : lower e s d = rename (lowerRen s d) e :=
  sorry
/-! ### `instantiate` and `instantiate_rev` (instantiate.cpp 15-42, 99-118) -/

/-- The callback of `instantiate(e, s, n, subst)` (instantiate.cpp 18-36). -/
def instCb (s : Nat) (vs : List Expr) (m : Expr) (off : Nat) : Option Expr :=
  if range m ≤ s + off then some m
  else match m with
    | .bvar i => if s + off ≤ i then
        (if i < s + off + vs.length then some (lift (nth (.bvar 0) vs (i - (s + off))) 0 off)
         else some (.bvar (i - vs.length)))
      else none
    | _ => none
/-- `instantiate(e, s, n, subst)` with `n = vs.length`: loose bound variable `s + j` becomes
`vs[j]`; the kernel's `instantiate(e, n, s)` and `instantiate(e, s)` are `s = 0`. -/
def instantiate (e : Expr) (s : Nat) (vs : List Expr) : Expr :=
  if range e ≤ s ∨ vs.length = 0 then e else replaceOff (instCb s vs) e 0
/-- The callback of `instantiate_rev(e, n, subst)` (instantiate.cpp 102-117). -/
def instRevCb (vs : List Expr) (m : Expr) (off : Nat) : Option Expr :=
  if range m ≤ off then some m
  else match m with
    | .bvar i => if off ≤ i then
        (if i < off + vs.length then
          some (lift (nth (.bvar 0) vs (vs.length - (i - off) - 1)) 0 off)
         else some (.bvar (i - vs.length)))
      else none
    | _ => none
/-- `instantiate_rev(e, n, subst)`: loose bound variable `j` becomes `vs[n - j - 1]`. -/
def instantiateRev (e : Expr) (vs : List Expr) : Expr :=
  if range e = 0 then e else replaceOff (instRevCb vs) e 0
/-- `instantiate` is the substitution `instSubst`, early exits included. -/
theorem instantiate_eq (e : Expr) (s : Nat) (vs : List Expr) :
    instantiate e s vs = subst (instSubst s vs) e :=
  sorry
/-- At offset 0, `instantiate` is `scons vs` followed by the identity: the textbook substitution. -/
theorem instantiate_zero (e : Expr) (vs : List Expr) :
    instantiate e 0 vs = subst (scons vs .bvar) e :=
  sorry
/-- `instantiate_rev` is `instantiate` with the list reversed: the last element replaces `bvar 0`. -/
theorem instantiateRev_eq (e : Expr) (vs : List Expr) :
    instantiateRev e vs = subst (instSubst 0 vs.reverse) e :=
  sorry
theorem instantiateRev_eq_instantiate (e : Expr) (vs : List Expr) :
    instantiateRev e vs = instantiate e 0 vs.reverse :=
  sorry
/-! ### `has_loose_bvar` (expr.cpp 389-409) -/

/-- The `for_each` search of `has_loose_bvar(e, i)`: skip a subterm whose range is at most
`i + offset`, succeed on `bvar (i + offset)`. -/
def looseAt (i : Nat) : Expr → Nat → Bool
  | .bvar j, off => if range (.bvar j) ≤ i + off then false else j == i + off
  | .app f a, off => if range (.app f a) ≤ i + off then false else looseAt i f off || looseAt i a off
  | .lam t b, off =>
      if range (.lam t b) ≤ i + off then false else looseAt i t off || looseAt i b (off + 1)
  | .pi t b, off =>
      if range (.pi t b) ≤ i + off then false else looseAt i t off || looseAt i b (off + 1)
  | .letE t v b, off =>
      if range (.letE t v b) ≤ i + off then false
      else looseAt i t off || looseAt i v off || looseAt i b (off + 1)
  | .mdata e, off => if range (.mdata e) ≤ i + off then false else looseAt i e off
  | .proj s n e, off => if range (.proj s n e) ≤ i + off then false else looseAt i e off
  | _, _ => false
/-- `has_loose_bvar(e, i)`. -/
def hasLooseBVar (e : Expr) (i : Nat) : Bool := if range e = 0 then false else looseAt i e 0
/-- `has_loose_bvar(e, i)` holds exactly when bound variable `i` occurs loose in `e`. -/
theorem hasLooseBVar_iff (e : Expr) (i : Nat) : hasLooseBVar e i = true ↔ LooseIn i (ofExpr e) :=
  sorry
/-! ### `abstract` (abstract.cpp 14-32) -/

/-- The search loop of `abstract`: `i` counts down from `n`; the first match from the end wins. -/
def absLoop (ps : List Nat) (x off : Nat) : Nat → Option Expr
  | 0 => none
  | i + 1 => if nth 0 ps i = x then some (.bvar (off + ps.length - i - 1)) else absLoop ps x off i
/-- The callback of `abstract(e, n, subst)` (abstract.cpp 18-31); `ps` are the free variables'
names. -/
def abstractCb (ps : List Nat) (m : Expr) (off : Nat) : Option Expr :=
  if !hasFVar m then some m
  else match m with
    | .fvar x => absLoop ps x off ps.length
    | _ => none
/-- `abstract(e, n, subst)`: free variable `ps[i]` becomes bound variable `n - 1 - i`. -/
def abstract (e : Expr) (ps : List Nat) : Expr :=
  if !hasFVar e then e else replaceOff (abstractCb ps) e 0
/-- `abstract` without its early exits, at offset `k`. -/
def abstractAt (ps : List Nat) : Expr → Nat → Expr
  | .fvar x, k => (absLoop ps x k ps.length).getD (.fvar x)
  | .app f a, k => .app (abstractAt ps f k) (abstractAt ps a k)
  | .lam t b, k => .lam (abstractAt ps t k) (abstractAt ps b (k + 1))
  | .pi t b, k => .pi (abstractAt ps t k) (abstractAt ps b (k + 1))
  | .letE t v b, k => .letE (abstractAt ps t k) (abstractAt ps v k) (abstractAt ps b (k + 1))
  | .mdata e, k => .mdata (abstractAt ps e k)
  | .proj s i e, k => .proj s i (abstractAt ps e k)
  | e, _ => e
/-- `abstract` is `abstractAt` at offset 0, early exits included. -/
theorem abstract_eq (e : Expr) (ps : List Nat) : abstract e ps = abstractAt ps e 0 :=
  sorry
/-! ## The earlier mirrors of Formalization/Kernel/Expr.lean -/

/-- Expr.lean's `liftLoose`, written without exits, is `lift_loose_bvars`. -/
theorem liftLoose_eq (d : Nat) : ∀ (e : Expr) (s : Nat), liftLoose d e s = lift e s d :=
  sorry
/-- Expr.lean's `instantiate1 v e k` is the one-variable substitution seen under `k` binders. -/
theorem instantiate1_eq (v : Expr) : ∀ (e : Expr) (k : Nat),
    instantiate1 v e k = subst (upN k (scons [v] .bvar)) e :=
  sorry
theorem instantiate1_eq_instantiate (v e : Expr) : instantiate1 v e 0 = instantiate e 0 [v] :=
  sorry
/-- Abstracting free variables out of a term with no loose bound variable, then instantiating
with the same free variables, gives the term back. Repeated variables are allowed: `abstract`
takes the last occurrence, and `instantiate_rev` reads that position back. -/
theorem instantiateRev_abstract (e : Expr) (ps : List Nat) (h : range e = 0) :
    instantiateRev (abstract e ps) (fvars ps) = e :=
  sorry
/-- Instantiating with distinct free variables that do not occur in the term, then abstracting
them, gives the term back, when every loose bound variable is one of the instantiated ones. -/
theorem abstract_instantiateRev (e : Expr) (ps : List Nat) (hnd : ps.Nodup)
    (hfv : ∀ x ∈ ps, anyFVar (· == x) e = false) (hr : range e ≤ ps.length) :
    abstract (instantiateRev e (fvars ps)) ps = e :=
  sorry
/-! ## Lifting and lowering -/

theorem lift_zero (e : Expr) (s : Nat) : lift e s 0 = e :=
  sorry
theorem lift_lift (e : Expr) {s s' d d' : Nat} (h1 : s ≤ s') (h2 : s' ≤ s + d) :
    lift (lift e s d) s' d' = lift e s (d + d') :=
  sorry
theorem lower_lift (e : Expr) (s d : Nat) : lower (lift e s d) (s + d) d = e :=
  sorry
/-- Instantiating a variable that lifting has just skipped gives the term back. -/
theorem instantiate_lift (e v : Expr) (s : Nat) : instantiate (lift e s 1) s [v] = e :=
  sorry
/-- When bound variable `s` does not occur, lowering past it is instantiating it with anything:
the dead-`let` branch of `local_ctx::mk_binding` (`lower_loose_bvars(r, 1, 1)` after
`has_loose_bvar(r, 0)` fails). -/
theorem lower_eq_instantiate (e v : Expr) (s : Nat) (h : hasLooseBVar e s = false) :
    lower e (s + 1) 1 = instantiate e s [v] :=
  sorry
/-! ## The loose range after each operation -/

theorem range_lift (e : Expr) (s d : Nat) : range (lift e s d) ≤ range e + d :=
  sorry
theorem range_lower (e : Expr) {s d : Nat} (hd : d ≤ s) : range (lower e s d) ≤ max s (range e - d) :=
  sorry
theorem range_instantiate (e : Expr) (s : Nat) (vs : List Expr) (R : Nat) (hv : ∀ v ∈ vs, range v ≤ R) :
    range (instantiate e s vs) ≤ max (max s (range e - vs.length)) R :=
  sorry
/-- Instantiating every loose variable with closed terms gives a closed term: what `whnf_core`'s
unreachable `BVar` case and the checker's openings of binders rely on. -/
theorem range_instantiate_closed (e : Expr) (vs : List Expr) (hv : ∀ v ∈ vs, range v = 0)
    (h : range e ≤ vs.length) : range (instantiate e 0 vs) = 0 :=
  sorry
theorem range_instantiateRev_closed (e : Expr) (vs : List Expr) (hv : ∀ v ∈ vs, range v = 0)
    (h : range e ≤ vs.length) : range (instantiateRev e vs) = 0 :=
  sorry
/-- After `abstract` over `n` free variables, the loose range is at most `n` more than nothing:
`mk_binding` then wraps `n` binders, and the result is closed when `e` was. -/
theorem range_abstract (e : Expr) (ps : List Nat) : range (abstract e ps) ≤ max (range e) ps.length :=
  sorry
/-! ## Beta reduction -/

/-- `get_app_rev_args` (expr.cpp 257-264): the arguments, last first. -/
def getAppRevArgs : Expr → List Expr
  | .app f a => a :: getAppRevArgs f
  | _ => []
/-- The loop of `mk_rev_app(f, n, args)` (expr.cpp 216-224): `r := app(r, args[i])` for `i` from
`n - 1` down to 0. -/
def mkRevAppLoop (args : List Expr) : Expr → Nat → Expr
  | r, 0 => r
  | r, i + 1 => mkRevAppLoop args (.app r (nth (.bvar 0) args i)) i
/-- `mk_rev_app(f, n, args)`. -/
def mkRevApp (f : Expr) (n : Nat) (args : List Expr) : Expr := mkRevAppLoop args f n
def isApp : Expr → Bool
  | .app _ _ => true
  | _ => false
def isLam : Expr → Bool
  | .lam _ _ => true
  | _ => false
/-- The lambda-counting loop of `whnf_core`'s beta step (type_checker.cpp 515-520): from the
head lambda with `m = 1`, step into the body while it is a lambda and `m < n`. -/
def peel (n : Nat) : Expr → Nat → Expr × Nat
  | .lam t b, m => if isLam b && decide (m < n) then peel n b (m + 1) else (.lam t b, m)
  | e, m => (e, m)
/-- The rest of the beta step (type_checker.cpp 523): instantiate the body of the last lambda
with the sub-array of `m` arguments starting at `n - m`, then `mk_rev_app` the first `n - m`. -/
def betaFin (rargs : List Expr) : Expr × Nat → Expr
  | (.lam _ b, m) =>
      mkRevApp (instantiate b 0 (rargs.drop (rargs.length - m))) (rargs.length - m) rargs
  | (g, _) => g
/-- The beta step of `whnf_core` (type_checker.cpp 512-523) on its head `f`, a lambda, and the
arguments `rargs` as `get_app_rev_args` leaves them. -/
def betaStep (f : Expr) (rargs : List Expr) : Expr := betaFin rargs (peel rargs.length f 1)
/-- Lambdas with the given binder types around a body. -/
def lams : List Expr → Expr → Expr
  | [], b => b
  | t :: ts, b => .lam t (lams ts b)
/-- One beta step in the substitution semantics: `(λ x. b) a ↦ b[a/x]`. -/
def beta1 (b a : Expr) : Expr := subst (scons [a] .bvar) b
/-- Beta steps one argument at a time while the head is a lambda; then the rest applied. -/
def betaSeq : Expr → List Expr → Expr
  | .lam _ b, a :: as => betaSeq (beta1 b a) as
  | f, as => mkAppN f as
/-- On `f a₁ … aₙ` with `f` not an application, `get_app_rev_args` gives `[aₙ, …, a₁]`. -/
theorem getAppRevArgs_mkAppN (f : Expr) (as : List Expr) (hf : getAppArgs f = []) :
    getAppRevArgs (mkAppN f as) = as.reverse :=
  sorry
/-- `mk_rev_app(f, n, args)` is `f args[n-1] … args[0]`: it applies the first `n` entries in
reverse. -/
theorem mkRevApp_eq : ∀ (f : Expr) (n : Nat) (args : List Expr), n ≤ args.length →
    mkRevApp f n args = mkAppN f (args.take n).reverse :=
  sorry
/-- The beta step of `whnf_core` on `(λ x₁ … xₘ. b) a₁ … aₘ a'₁ … a'ₖ`: `b` is instantiated with
`[aₘ, …, a₁]` (the last argument for bound variable 0), and the remaining arguments are applied in
their original order. The step stops at `m` lambdas because `b` is not a lambda or no argument is
left. -/
theorem betaStep_lams (t : Expr) (ts : List Expr) (body : Expr) (pre post : List Expr)
    (hlen : pre.length = ts.length + 1) (hstop : post = [] ∨ isLam body = false) :
    betaStep (lams (t :: ts) body) (pre ++ post).reverse = mkAppN (instantiate body 0 pre.reverse) post :=
  sorry
/-- `m` successive one-argument beta steps on `m` lambdas substitute the arguments at once, the
last argument for bound variable 0. -/
theorem betaSeq_lams : ∀ (pre ts : List Expr) (body : Expr), ts.length = pre.length →
    betaSeq (lams ts body) pre = subst (scons pre.reverse .bvar) body :=
  sorry
/-- The beta step of `whnf_core` is `m` successive one-argument beta steps. -/
theorem betaStep_betaSeq (t : Expr) (ts : List Expr) (body : Expr) (pre post : List Expr)
    (hlen : pre.length = ts.length + 1) (hstop : post = [] ∨ isLam body = false) :
    betaStep (lams (t :: ts) body) (pre ++ post).reverse = mkAppN (betaSeq (lams (t :: ts) body) pre) post :=
  sorry
/-! ### `apply_beta`, `is_head_beta`, `head_beta_reduce` (instantiate.cpp 164-209) -/

/-- The fallback branch of `apply_beta_rec`: instantiate with the first `i` arguments and apply
the rest. -/
def betaRest (rargs : List Expr) (e : Expr) (i : Nat) : Expr :=
  mkRevApp (instantiate e 0 (rargs.drop (rargs.length - i))) (rargs.length - i) rargs
/-- `apply_beta_rec` (instantiate.cpp 168-193) with `zeta = false`; `pd` is `preserve_data`. -/
def applyBetaRec (pd : Bool) (rargs : List Expr) : Expr → Nat → Expr
  | .lam _ b, i => if i + 1 < rargs.length then applyBetaRec pd rargs b (i + 1) else instantiate b 0 rargs
  | .mdata e, i => if pd then betaRest rargs (.mdata e) i else applyBetaRec pd rargs e i
  | e, i => betaRest rargs e i
/-- `apply_beta(f, n, rev_args, preserve_data, false)`. -/
def applyBeta (f : Expr) (rargs : List Expr) (pd : Bool := true) : Expr :=
  if rargs.length = 0 then f else applyBetaRec pd rargs f 0
/-- `is_head_beta`. -/
def isHeadBeta (t : Expr) : Bool := isApp t && isLam (getAppFn t)
/-- One round of `head_beta_reduce`; the C++ repeats it while `is_head_beta` holds. -/
def headBetaStep (t : Expr) : Expr :=
  if isHeadBeta t then applyBeta (getAppFn t) (getAppRevArgs t) else t
/-- `apply_beta` with its default flags computes `whnf_core`'s beta step. -/
theorem applyBeta_eq_betaStep (t b : Expr) (rargs : List Expr) (h : rargs ≠ []) :
    applyBeta (.lam t b) rargs = betaStep (.lam t b) rargs :=
  sorry
/-- One round of `head_beta_reduce` on a redex. -/
theorem headBetaStep_lams (t : Expr) (ts : List Expr) (body : Expr) (pre post : List Expr)
    (hlen : pre.length = ts.length + 1) (hstop : post = [] ∨ isLam body = false) :
    headBetaStep (mkAppN (lams (t :: ts) body) (pre ++ post)) = mkAppN (instantiate body 0 pre.reverse) post :=
  sorry
/-! ### `cheap_beta_reduce` (instantiate.cpp 211-230), called by `infer_lambda` and `infer_let` -/

/-- Its lambda-counting loop. -/
def cheapPeel (n : Nat) : Expr → Nat → Expr × Nat
  | .lam t b, i => if i < n then cheapPeel n b (i + 1) else (.lam t b, i)
  | e, i => (e, i)
/-- `cheap_beta_reduce`: reduce only when the remaining body is closed or a bound variable. -/
def cheapBeta (e : Expr) : Expr :=
  if isApp e && isLam (getAppFn e) then
    match cheapPeel (getAppArgs e).length (getAppFn e) 0 with
    | (fn, i) =>
      if range fn = 0 then mkAppN fn ((getAppArgs e).drop i)
      else match fn with
        | .bvar j => mkAppN (nth (.bvar 0) (getAppArgs e) (i - j - 1)) ((getAppArgs e).drop i)
        | _ => e
  else e
/-- `cheap_beta_reduce` returns its input or the beta reduct, on a redex whose body's loose
variables are all bound by the redex's lambdas (as on the closed types it is given). -/
theorem cheapBeta_sound (t : Expr) (ts : List Expr) (body : Expr) (pre post : List Expr)
    (hlen : pre.length = ts.length + 1) (hstop : post = [] ∨ isLam body = false)
    (hr : range body ≤ pre.length) :
    cheapBeta (mkAppN (lams (t :: ts) body) (pre ++ post)) = mkAppN (lams (t :: ts) body) (pre ++ post) ∨
    cheapBeta (mkAppN (lams (t :: ts) body) (pre ++ post)) = mkAppN (instantiate body 0 pre.reverse) post :=
  sorry
/-! ## Non-degeneracy: wrong mirrors refuted on concrete terms -/

/-- Wrong: the beta step instantiating with the arguments in application order. -/
def betaStepFwd (f : Expr) (rargs : List Expr) : Expr :=
  match peel rargs.length f 1 with
  | (.lam _ b, m) =>
      mkRevApp (instantiate b 0 (rargs.drop (rargs.length - m)).reverse) (rargs.length - m) rargs
  | (g, _) => g
/-- Wrong: the beta step applying the remaining arguments with `mk_app` on the reversed buffer. -/
def betaStepApp (f : Expr) (rargs : List Expr) : Expr :=
  match peel rargs.length f 1 with
  | (.lam _ b, m) => mkAppN (instantiate b 0 (rargs.drop (rargs.length - m))) (rargs.take (rargs.length - m))
  | (g, _) => g
/-- Wrong: `instantiate` with `<` for `≤` at the lower end of the block (off by one). -/
def instCbStrict (s : Nat) (vs : List Expr) (m : Expr) (off : Nat) : Option Expr :=
  if range m ≤ s + off then some m
  else match m with
    | .bvar i => if s + off < i then
        (if i < s + off + vs.length then some (lift (nth (.bvar 0) vs (i - (s + off))) 0 off)
         else some (.bvar (i - vs.length)))
      else none
    | _ => none
/-- Wrong: `instantiate` lifting the substituted term by one more than the binders crossed. -/
def instCbLift1 (s : Nat) (vs : List Expr) (m : Expr) (off : Nat) : Option Expr :=
  if range m ≤ s + off then some m
  else match m with
    | .bvar i => if s + off ≤ i then
        (if i < s + off + vs.length then some (lift (nth (.bvar 0) vs (i - (s + off))) 0 (off + 1))
         else some (.bvar (i - vs.length)))
      else none
    | _ => none
/-- Wrong: `instantiate_rev` reading `vs[n - j]` (off by one). -/
def instRevCbOff (vs : List Expr) (m : Expr) (off : Nat) : Option Expr :=
  if range m ≤ off then some m
  else match m with
    | .bvar i => if off ≤ i then
        (if i < off + vs.length then some (lift (nth (.bvar 0) vs (vs.length - (i - off))) 0 off)
         else some (.bvar (i - vs.length)))
      else none
    | _ => none
/-- Wrong: `lift_loose_bvars` with `<` for `≤` (off by one). -/
def liftCbStrict (s d : Nat) (m : Expr) (off : Nat) : Option Expr :=
  if range m ≤ s + off then some m
  else match m with
    | .bvar i => if s + off < i then some (.bvar (i + d)) else none
    | _ => none
/-- Wrong: `abstract` scanning the free variables from the front. -/
def absLoopFwd (ps : List Nat) (x off : Nat) : Nat → Nat → Option Expr
  | 0, _ => none
  | k + 1, i => if nth 0 ps i = x then some (.bvar (off + ps.length - i - 1)) else absLoopFwd ps x off k (i + 1)
def abstractCbFwd (ps : List Nat) (m : Expr) (off : Nat) : Option Expr :=
  if !hasFVar m then some m
  else match m with
    | .fvar x => absLoopFwd ps x off ps.length 0
    | _ => none
/-- `λ x y. x`, `λ x. x`, and three free variables. -/
def exK : Expr := .lam (.lit 0) (.lam (.lit 0) (.bvar 1))
def exI : Expr := .lam (.lit 0) (.bvar 0)
/-- `(λ x y. x) a b` reduces to `a`; instantiating in application order gives `b`. -/
theorem betaStepFwd_refuted :
    betaStep exK [.fvar 2, .fvar 1] = .fvar 1 ∧ betaStepFwd exK [.fvar 2, .fvar 1] = .fvar 2 :=
  sorry
/-- `(λ x. x) a b c` reduces to `a b c`; `mk_app` on the reversed buffer gives `a c b`. -/
theorem betaStepApp_refuted :
    betaStep exI [.fvar 3, .fvar 2, .fvar 1] = .app (.app (.fvar 1) (.fvar 2)) (.fvar 3) ∧
    betaStepApp exI [.fvar 3, .fvar 2, .fvar 1] = .app (.app (.fvar 1) (.fvar 3)) (.fvar 2) :=
  sorry
/-- `mk_rev_app f 2 [a, b]` is `f b a`. -/
theorem mkRevApp_example : mkRevApp (.fvar 0) 2 [.fvar 1, .fvar 2] = .app (.app (.fvar 0) (.fvar 2)) (.fvar 1) :=
  sorry
/-- `instantiate` with `<` misses bound variable `s`. -/
theorem instStrict_refuted :
    instantiate (.bvar 0) 0 [.fvar 1] = .fvar 1 ∧ replaceOff (instCbStrict 0 [.fvar 1]) (.bvar 0) 0 = .bvar 0 :=
  sorry
/-- Under one binder, `[x := #0]` turns `λ. #1` into `λ. #1`; lifting by one more gives `λ. #2`. -/
theorem instLift1_refuted :
    instantiate (.lam (.lit 0) (.bvar 1)) 0 [.bvar 0] = .lam (.lit 0) (.bvar 1) ∧
    replaceOff (instCbLift1 0 [.bvar 0]) (.lam (.lit 0) (.bvar 1)) 0 = .lam (.lit 0) (.bvar 2) :=
  sorry
/-- `instantiate_rev #0 [a, b]` is `b`; reading `vs[n - j]` falls off the list. -/
theorem instRevOff_refuted :
    instantiateRev (.bvar 0) [.fvar 1, .fvar 2] = .fvar 2 ∧
    replaceOff (instRevCbOff [.fvar 1, .fvar 2]) (.bvar 0) 0 = .bvar 0 :=
  sorry
/-- `instantiate` and `instantiate_rev` differ: `#0` takes the first and the last element. -/
theorem instantiate_vs_rev :
    instantiate (.bvar 0) 0 [.fvar 1, .fvar 2] = .fvar 1 ∧ instantiateRev (.bvar 0) [.fvar 1, .fvar 2] = .fvar 2 :=
  sorry
/-- `lift_loose_bvars #0 0 1` is `#1`; with `<` it is `#0`. -/
theorem liftStrict_refuted :
    lift (.bvar 0) 0 1 = .bvar 1 ∧ replaceOff (liftCbStrict 0 1) (.bvar 0) 0 = .bvar 0 :=
  sorry
/-- With a repeated free variable, `abstract` binds the last occurrence; scanning from the front
binds the first. Both round trips hold here, so the choice is invisible to `instantiateRev_abstract`
and visible to the bound term. -/
theorem abstractFwd_refuted :
    abstract (.fvar 5) [5, 5] = .bvar 0 ∧ replaceOff (abstractCbFwd [5, 5]) (.fvar 5) 0 = .bvar 1 :=
  sorry
/-- `lower_loose_bvars` without its precondition `d ≤ s` is not the renaming `lowerRen`: under a
binder it lowers a variable the renaming keeps. The exported `lean_expr_lower_loose_bvars`
returns its argument when `s < d`. -/
theorem lower_needs_precondition :
    lower (.lam (.lit 0) (.bvar 1)) 0 1 = .lam (.lit 0) (.bvar 0) ∧
    rename (lowerRen 0 1) (.lam (.lit 0) (.bvar 1)) = .lam (.lit 0) (.bvar 1) :=
  sorry
/-- `cheap_beta_reduce` takes both branches and also declines: a closed body, a bound-variable
body, and a body that is neither. -/
theorem cheapBeta_examples :
    cheapBeta (.app (.lam (.lit 0) (.lit 7)) (.fvar 1)) = .lit 7 ∧
    cheapBeta (.app (.app exK (.fvar 1)) (.fvar 2)) = .fvar 1 ∧
    cheapBeta (.app (.lam (.lit 0) (.app (.bvar 0) (.bvar 0))) (.fvar 1)) =
      .app (.lam (.lit 0) (.app (.bvar 0) (.bvar 0))) (.fvar 1) :=
  sorry
end Formalization.Kernel.DeBruijn
