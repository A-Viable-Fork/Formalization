/-
Kernel expressions, for the inductive.cpp floors (src/kernel/expr.h, instantiate.cpp,
abstract.cpp, replace_fn.cpp, for_each_fn.cpp at 470d5ce). Definitions only, plus the lemmas the
floors share; no theory of typing.

Written for the blueprint (as Blueprint/Kernel/InductiveExpr.lean) and moved to the closed library
unchanged apart from its namespace, once Formalization/Kernel/NestedGuard.lean needed it: it has no
`sorry`, and no theorem here reaches `omega`, `Nat.gcd`, `Lean.Syntax` or `LawfulGetElem`
(tests/KernelExposure.lean).

Modelling choices.
* Names are lists of string components, root first (`List.cons` is `["List", "cons"]`); numeric
  components (`append_after`) are rendered as strings. `is_prefix_of` is list prefix, and
  `replace_prefix` swaps a prefix.
* Free variables are `Nat` identifiers; the local context is not modelled, since the floors here
  never read a free variable's type. Binder names and binder info are dropped: they do not change
  structural equality in the places the floors use it.
* Metavariables are omitted: `add_inductive` rejects them first (`check_no_metavar_no_fvar`).
  Literals carry a `Nat`; string literals are not distinguished, since no floor inspects them.
* `replace` and `for_each` are mirrored without their caches. The caches are keyed on the
  subterm and the binder offset, and the callbacks here are pure, so caching does not change the
  result.
-/
import Formalization.Kernel.Level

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

/-! ## List facts, proved by induction: the core versions reach `omega` or `LawfulGetElem` -/

theorem getElem?_append_left' {α : Type} :
    ∀ (l l' : List α) (i : Nat), i < l.length → (l ++ l')[i]? = l[i]?
  | [], _, _, h => absurd h (Nat.not_lt_zero _)
  | _ :: _, _, 0, _ => rfl
  | _ :: l, l', i + 1, h => by
      simp only [List.cons_append, List.getElem?_cons_succ]
      exact getElem?_append_left' l l' i (Nat.lt_of_succ_lt_succ h)

theorem drop_append_of_le' {α : Type} :
    ∀ (n : Nat) (l l' : List α), n ≤ l.length → (l ++ l').drop n = l.drop n ++ l'
  | 0, _, _, _ => rfl
  | _ + 1, [], _, h => absurd h (Nat.not_succ_le_zero _)
  | n + 1, _ :: l, l', h => by
      simp only [List.cons_append, List.drop_succ_cons]
      exact drop_append_of_le' n l l' (Nat.le_of_succ_le_succ h)

theorem getElem?_map' {α β : Type} (f : α → β) :
    ∀ (l : List α) (i : Nat), (l.map f)[i]? = l[i]?.map f
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: l, i + 1 => by
      simp only [List.map_cons, List.getElem?_cons_succ]
      exact getElem?_map' f l i

/-! ## Shared lemmas -/

theorem getAppFn_mkAppN : ∀ (f : Expr) (as : List Expr), getAppFn (mkAppN f as) = getAppFn f
  | f, [] => rfl
  | f, a :: as => by rw [mkAppN, getAppFn_mkAppN]; rfl

theorem getAppArgs_mkAppN : ∀ (f : Expr) (as : List Expr), getAppArgs (mkAppN f as) = getAppArgs f ++ as
  | f, [] => by simp [mkAppN]
  | f, a :: as => by rw [mkAppN, getAppArgs_mkAppN]; simp [getAppArgs]

theorem mkAppN_append (f : Expr) (as bs : List Expr) : mkAppN f (as ++ bs) = mkAppN (mkAppN f as) bs := by
  induction as generalizing f with
  | nil => rfl
  | cons a as ih => exact ih _

theorem mkAppN_getApp : ∀ e : Expr, mkAppN (getAppFn e) (getAppArgs e) = e
  | .app f a => by
      simp only [getAppFn, getAppArgs]
      rw [mkAppN_append, mkAppN_getApp f]; rfl
  | .bvar _ | .fvar _ | .sort _ | .const _ _ | .lam _ _ | .pi _ _ | .letE _ _ _ | .lit _
  | .mdata _ | .proj _ _ _ => rfl

theorem getAppFn_app (f a : Expr) : getAppFn (.app f a) = getAppFn f := rfl

theorem instantiateRevFV_mkAppN (ps : List Nat) (k : Nat) :
    ∀ (f : Expr) (as : List Expr),
      instantiateRevFV ps (mkAppN f as) k = mkAppN (instantiateRevFV ps f k) (as.map (instantiateRevFV ps · k))
  | f, [] => rfl
  | f, a :: as => by
      simp only [mkAppN, List.map_cons]
      rw [instantiateRevFV_mkAppN ps k (.app f a) as]; rfl

theorem getAppFn_instantiateRevFV_const (ps : List Nat) (k : Nat) :
    ∀ (f : Expr) {n : Name} {ls : List Level}, getAppFn (instantiateRevFV ps f k) = .const n ls →
      getAppFn f = .const n ls
  | .app f a, n, ls, h => by
      simp only [instantiateRevFV, getAppFn] at h ⊢
      exact getAppFn_instantiateRevFV_const ps k f h
  | .bvar i, n, ls, h => by
      simp only [instantiateRevFV] at h
      split at h
      · simp [getAppFn] at h
      · split at h
        · split at h <;> simp [getAppFn] at h
        · simp [getAppFn] at h
  | .const _ _, _, _, h => h
  | .fvar _, _, _, h | .sort _, _, _, h | .lit _, _, _, h => by simp [instantiateRevFV, getAppFn] at h
  | .lam _ _, _, _, h | .pi _ _, _, _, h | .letE _ _ _, _, _, h | .mdata _, _, _, h
  | .proj _ _ _, _, _, h => by simp [instantiateRevFV, getAppFn] at h

/-- The parameter variable `#(np + k - 1 - i)` becomes `ps[i]`. -/
theorem instantiateRevFV_param {np : Nat} {ps : List Nat} (hps : ps.length = np) (k : Nat) {i : Nat}
    (hi : i < np) :
    instantiateRevFV ps (.bvar (np + k - 1 - i)) k = .fvar (ps[i]'(hps ▸ hi)) := by
  have h1 : np - 1 - i < np := Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.sub_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) hi) Nat.one_pos)
  have hj : np + k - 1 - i = k + (np - 1 - i) := by
    rw [Nat.add_comm np k, Nat.add_sub_assoc (Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) hi)),
      Nat.add_sub_assoc (Nat.le_sub_of_add_le (Nat.succ_le_of_lt hi))]
  rw [hj]
  simp only [instantiateRevFV]
  have hnlt : ¬ k + (np - 1 - i) < k := Nat.not_lt_of_le (Nat.le_add_right _ _)
  simp only [hnlt, ite_false, Nat.add_sub_cancel_left]
  have hlt : np - 1 - i < ps.length := by rw [hps]; exact h1
  have hidx : ps.length - 1 - (np - 1 - i) = i := by
    rw [hps]; exact Nat.sub_sub_self (Nat.le_sub_one_of_lt hi)
  simp only [hlt, ite_true, hidx, List.getElem?_eq_getElem (hps ▸ hi)]



theorem anyConst_liftLoose (p : Name → Bool) (d : Nat) :
    ∀ (e : Expr) (s : Nat), anyConst p (liftLoose d e s) = anyConst p e
  | .bvar i, s => by unfold liftLoose; split <;> rfl
  | .fvar _, _ | .sort _, _ | .const _ _, _ | .lit _, _ => rfl
  | .app f a, s => by simp only [liftLoose, anyConst, anyConst_liftLoose p d f, anyConst_liftLoose p d a]
  | .lam t b, s => by simp only [liftLoose, anyConst, anyConst_liftLoose p d t, anyConst_liftLoose p d b]
  | .pi t b, s => by simp only [liftLoose, anyConst, anyConst_liftLoose p d t, anyConst_liftLoose p d b]
  | .letE t v b, s => by
      simp only [liftLoose, anyConst, anyConst_liftLoose p d t, anyConst_liftLoose p d v,
        anyConst_liftLoose p d b]
  | .mdata e, s => by simp only [liftLoose, anyConst, anyConst_liftLoose p d e]
  | .proj _ _ e, s => by simp only [liftLoose, anyConst, anyConst_liftLoose p d e]

/-- Instantiation creates no constant: any constant in `b[v/k]` was in `b` or in `v`. This is
the substitution half of the claim in the comment on `check_uniform_ind_occs` that reduction
never creates an occurrence of a type being declared; the other half needs a model of `whnf`
(delta, iota, projection and literal reduction) and is not stated here. -/
theorem anyConst_instantiate1 (p : Name → Bool) (v : Expr) :
    ∀ (b : Expr) (k : Nat), anyConst p (instantiate1 v b k) = true →
      anyConst p b = true ∨ anyConst p v = true
  | .bvar i, k, h => by
      unfold instantiate1 at h
      split at h
      · exact absurd h (by simp [anyConst])
      · split at h
        · rw [anyConst_liftLoose] at h; exact Or.inr h
        · exact absurd h (by simp [anyConst])
  | .fvar _, _, h | .sort _, _, h | .const _ _, _, h | .lit _, _, h => Or.inl h
  | .app f a, k, h => by
      simp only [instantiate1, anyConst, Bool.or_eq_true] at h ⊢
      rcases h with h | h
      · exact (anyConst_instantiate1 p v f k h).imp Or.inl id
      · exact (anyConst_instantiate1 p v a k h).imp Or.inr id
  | .lam t b, k, h | .pi t b, k, h => by
      simp only [instantiate1, anyConst, Bool.or_eq_true] at h ⊢
      rcases h with h | h
      · exact (anyConst_instantiate1 p v t k h).imp Or.inl id
      · exact (anyConst_instantiate1 p v b (k + 1) h).imp Or.inr id
  | .letE t w b, k, h => by
      simp only [instantiate1, anyConst, Bool.or_eq_true] at h ⊢
      rcases h with (h | h) | h
      · exact (anyConst_instantiate1 p v t k h).imp (fun h => Or.inl (Or.inl h)) id
      · exact (anyConst_instantiate1 p v w k h).imp (fun h => Or.inl (Or.inr h)) id
      · exact (anyConst_instantiate1 p v b (k + 1) h).imp Or.inr id
  | .mdata e, k, h | .proj _ _ e, k, h => by
      simp only [instantiate1, anyConst] at h ⊢
      exact anyConst_instantiate1 p v e k h

end Expr

end Formalization.Kernel.Expr
