/-
Challenge for Formalization/Kernel/InductiveUniform.lean (`check_uniform_ind_occs`, inductive.cpp
at 470d5ce, the structural fix after #14576; drafted for TB-K-INDUNIFORM under TB-K-INDUCTIVE).

Written by hand. The claims: the traversal accepts only constructor types in which every
occurrence of a declared type heads a spine applied to the parameters' bound variables at the
declaration's levels (`checkUniform_sound`, `checkUniform_spec`, against the declarative
`Uniform`), and that property becomes "applied to exactly the parameter free variables" after
`instantiate_rev` (`uniform_instantiate`, against `UniformFV`). No definition holes.
-/
import Challenges.Kernel.Expr

namespace Formalization.Kernel.InductiveUniform

open Formalization.Kernel.Level (Level)
open Formalization.Kernel.Expr
open Formalization.Kernel.Expr.Expr

/-- `is_bvar(e, i)`: `e` is the bound variable `i` (an absent argument is not). Written by hand
rather than through `==` on `Option Expr`, whose derived instance carries a module-hygienic
auxiliary name that a challenge cannot restate. -/
def isBVarAt (i : Nat) : Option Expr → Bool
  | some (.bvar j) => j == i
  | _ => false

/-- The callback of `check_uniform_ind_occs` at a subterm `t` under `offset` binders:
`none` throws, `some true` descends into the children, `some false` stops. -/
def uniformStep (ind : List Name) (np : Nat) (lvls : List Level) (t : Expr) (offset : Nat) :
    Option Bool :=
  match getAppFn t with
  | .const n ls =>
    if ind.contains n then
      let args := getAppArgs t
      if np < args.length then some true
      else if args.length == np && np ≤ offset && ls == lvls &&
          (List.range np).all (fun i => isBVarAt (offset - 1 - i) args[i]?) then some false
      else none
    else some true
  | _ => some true

/-- Continue the traversal according to the callback's answer. -/
def visit : Option Bool → Bool → Bool
  | none, _ => false
  | some false, _ => true
  | some true, kids => kids

/-- `for_each(e, f)` with the binder offset, answering whether it finished without throwing. -/
def forEachOk (step : Expr → Nat → Option Bool) : Expr → Nat → Bool
  | e@(.app f a), k => visit (step e k) (forEachOk step f k && forEachOk step a k)
  | e@(.lam t b), k => visit (step e k) (forEachOk step t k && forEachOk step b (k + 1))
  | e@(.pi t b), k => visit (step e k) (forEachOk step t k && forEachOk step b (k + 1))
  | e@(.letE t v b), k =>
    visit (step e k) (forEachOk step t k && forEachOk step v k && forEachOk step b (k + 1))
  | e@(.mdata x), k => visit (step e k) (forEachOk step x k)
  | e@(.proj _ _ x), k => visit (step e k) (forEachOk step x k)
  | e, k => visit (step e k) true

/-- Mirror of `check_uniform_ind_occs` (the `is_small` test on `nparams` is omitted: `Nat`). -/
def checkUniform (ind : List Name) (np : Nat) (lvls : List Level) (ctorTypes : List Expr) : Bool :=
  ctorTypes.all fun c => forEachOk (uniformStep ind np lvls) c 0

/-- `e` is not an application spine headed by a declared type. -/
def NotIndHead (ind : List Name) (e : Expr) : Prop :=
  ∀ n ls, getAppFn e = .const n ls → n ∉ ind

/-- The specification: every occurrence of a declared type, at binder depth `d`, heads a spine
`I.{lvls} #(d-1) … #(d-np) as` whose remaining arguments `as` are again uniform. -/
inductive Uniform (ind : List Name) (np : Nat) (lvls : List Level) : Nat → Expr → Prop where
  | occ {d : Nat} {n : Name} {args : List Expr} :
      n ∈ ind → np ≤ d → np ≤ args.length →
      (∀ i, i < np → args[i]? = some (.bvar (d - 1 - i))) →
      (∀ a ∈ args.drop np, Uniform ind np lvls d a) →
      Uniform ind np lvls d (mkAppN (.const n lvls) args)
  | app {d : Nat} {f a : Expr} :
      NotIndHead ind f → Uniform ind np lvls d f → Uniform ind np lvls d a →
      Uniform ind np lvls d (.app f a)
  | const {d : Nat} {n : Name} {ls : List Level} : n ∉ ind → Uniform ind np lvls d (.const n ls)
  | bvar {d i : Nat} : Uniform ind np lvls d (.bvar i)
  | fvar {d x : Nat} : Uniform ind np lvls d (.fvar x)
  | sort {d : Nat} {l : Level} : Uniform ind np lvls d (.sort l)
  | lit {d v : Nat} : Uniform ind np lvls d (.lit v)
  | lam {d : Nat} {t b : Expr} :
      Uniform ind np lvls d t → Uniform ind np lvls (d + 1) b → Uniform ind np lvls d (.lam t b)
  | pi {d : Nat} {t b : Expr} :
      Uniform ind np lvls d t → Uniform ind np lvls (d + 1) b → Uniform ind np lvls d (.pi t b)
  | letE {d : Nat} {t v b : Expr} :
      Uniform ind np lvls d t → Uniform ind np lvls d v → Uniform ind np lvls (d + 1) b →
      Uniform ind np lvls d (.letE t v b)
  | mdata {d : Nat} {e : Expr} : Uniform ind np lvls d e → Uniform ind np lvls d (.mdata e)
  | proj {d i : Nat} {s : Name} {e : Expr} :
      Uniform ind np lvls d e → Uniform ind np lvls d (.proj s i e)

/-- The specification once the parameters are free variables `ps`: every occurrence is applied
to exactly `ps`. This is the form `is_valid_ind_app` and nested elimination consume. -/
inductive UniformFV (ind : List Name) (lvls : List Level) (ps : List Nat) : Expr → Prop where
  | occ {n : Name} {args : List Expr} :
      n ∈ ind → ps.length ≤ args.length →
      (∀ i, i < ps.length → args[i]? = (ps[i]?).map Expr.fvar) →
      (∀ a ∈ args.drop ps.length, UniformFV ind lvls ps a) →
      UniformFV ind lvls ps (mkAppN (.const n lvls) args)
  | app {f a : Expr} :
      NotIndHead ind f → UniformFV ind lvls ps f → UniformFV ind lvls ps a →
      UniformFV ind lvls ps (.app f a)
  | const {n : Name} {ls : List Level} : n ∉ ind → UniformFV ind lvls ps (.const n ls)
  | bvar {i : Nat} : UniformFV ind lvls ps (.bvar i)
  | fvar {x : Nat} : UniformFV ind lvls ps (.fvar x)
  | sort {l : Level} : UniformFV ind lvls ps (.sort l)
  | lit {v : Nat} : UniformFV ind lvls ps (.lit v)
  | lam {t b : Expr} : UniformFV ind lvls ps t → UniformFV ind lvls ps b →
      UniformFV ind lvls ps (.lam t b)
  | pi {t b : Expr} : UniformFV ind lvls ps t → UniformFV ind lvls ps b →
      UniformFV ind lvls ps (.pi t b)
  | letE {t v b : Expr} : UniformFV ind lvls ps t → UniformFV ind lvls ps v →
      UniformFV ind lvls ps b → UniformFV ind lvls ps (.letE t v b)
  | mdata {e : Expr} : UniformFV ind lvls ps e → UniformFV ind lvls ps (.mdata e)
  | proj {i : Nat} {s : Name} {e : Expr} : UniformFV ind lvls ps e →
      UniformFV ind lvls ps (.proj s i e)

theorem checkUniform_sound {ind : List Name} {np : Nat} {lvls : List Level} :
    ∀ (e : Expr) (d : Nat), forEachOk (uniformStep ind np lvls) e d = true →
      Uniform ind np lvls d e := sorry

theorem checkUniform_spec {ind : List Name} {np : Nat} {lvls : List Level} {cs : List Expr}
    (h : checkUniform ind np lvls cs = true) : ∀ c ∈ cs, Uniform ind np lvls 0 c := sorry

theorem uniform_instantiate {ind : List Name} {np : Nat} {lvls : List Level} {ps : List Nat}
    (hps : ps.length = np) :
    ∀ (e : Expr) (k : Nat), Uniform ind np lvls (np + k) e →
      UniformFV ind lvls ps (instantiateRevFV ps e k) := sorry

end Formalization.Kernel.InductiveUniform
