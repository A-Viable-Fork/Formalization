/-
Challenge for Formalization/Kernel/InductiveNested.lean (the nested-inductive round trip of
inductive.cpp at 470d5ce: `elim_nested_inductive_fn`, `replace_if_nested`, `replace_params`,
`restore_nested`; formerly blueprint floor IND-NESTED-1; drafted for TB-K-INDUCTIVE).

Written by hand: the definitions are copied from the solution in its order (comparator compares
each, with everything it mentions), and the theorems are restated with `sorry` proofs. The claims:
on a constructor type with no free variable, no loose bound variable and no `_nested` name,
restoration over fresh distinct parameters inverts elimination (`restore_eliminateCtor`; with the
#14616 guard supplying the reserved-name hypothesis, `restore_guarded`); one rewritten node comes
back renamed (`restore_rewritten`, the parameter round trip); the statement the blueprint carried
is false (`blueprintStatement_false`, `blueprintStatement_false'`, with the witnesses
`loose_breaks` and `recMap_breaks`); `Tree.node` round-trips and the #14616 shape does not
(`node_roundTrip`, `nestedAux_breaks`); term equality is written out and exact (`exprEq_iff`).
No definition holes.
-/
import Challenges.Kernel.NestedGuard

namespace Formalization.Kernel.InductiveNested

open Formalization.Kernel.Level (Level)
open Formalization.Kernel.Expr
open Formalization.Kernel.Expr.Expr
open Formalization.Kernel.NestedGuard (nestedPrefix guardDecl IndType)

/-- Structural equality of levels. Written out: the derived instance's auxiliary definitions are
private to their module, so a challenge could not restate them. -/
def levelEq : Level → Level → Bool
  | .zero, .zero => true
  | .succ a, .succ b => levelEq a b
  | .max a b, .max c d => levelEq a c && levelEq b d
  | .imax a b, .imax c d => levelEq a c && levelEq b d
  | .param m, .param n => m == n
  | _, _ => false

/-- Structural equality of level lists. -/
def levelsEq : List Level → List Level → Bool
  | [], [] => true
  | a :: as, b :: bs => levelEq a b && levelsEq as bs
  | _, _ => false

/-- Structural equality of terms (`operator==` on `expr`, binder names and info not modelled). -/
def exprEq : Expr → Expr → Bool
  | .bvar i, .bvar j => i == j
  | .fvar i, .fvar j => i == j
  | .sort a, .sort b => levelEq a b
  | .const m as, .const n bs => m == n && levelsEq as bs
  | .app f a, .app g b => exprEq f g && exprEq a b
  | .lam f a, .lam g b => exprEq f g && exprEq a b
  | .pi f a, .pi g b => exprEq f g && exprEq a b
  | .letE t v b, .letE t' v' b' => exprEq t t' && exprEq v v' && exprEq b b'
  | .lit i, .lit j => i == j
  | .mdata e, .mdata e' => exprEq e e'
  | .proj s i e, .proj s' i' e' => s == s' && i == i' && exprEq e e'
  | _, _ => false

/-! ## The mirror (as the blueprint stated it, with `==` written out) -/

/-- `replace(e, f)` with the binder offset: top down, a node the callback rewrites is not
descended into. The callback may throw. -/
def replaceM (f : Expr → Nat → Except Unit (Option Expr)) : Expr → Nat → Except Unit Expr
  | e@(.app g a), k => do
    match ← f e k with
    | some r => pure r
    | none => do let g' ← replaceM f g k; let a' ← replaceM f a k; pure (.app g' a')
  | e@(.lam t b), k => do
    match ← f e k with
    | some r => pure r
    | none => do let t' ← replaceM f t k; let b' ← replaceM f b (k + 1); pure (.lam t' b')
  | e@(.pi t b), k => do
    match ← f e k with
    | some r => pure r
    | none => do let t' ← replaceM f t k; let b' ← replaceM f b (k + 1); pure (.pi t' b')
  | e@(.letE t v b), k => do
    match ← f e k with
    | some r => pure r
    | none => do
      let t' ← replaceM f t k; let v' ← replaceM f v k; let b' ← replaceM f b (k + 1)
      pure (.letE t' v' b')
  | e@(.mdata x), k => do
    match ← f e k with
    | some r => pure r
    | none => do let x' ← replaceM f x k; pure (.mdata x')
  | e@(.proj s i x), k => do
    match ← f e k with
    | some r => pure r
    | none => do let x' ← replaceM f x k; pure (.proj s i x')
  | e, k => do
    match ← f e k with
    | some r => pure r
    | none => pure e

/-- Consume one binder per free variable, instantiating it (`get_params`; restoration also
accepts `fun` binders). Returns the binder domains and the body. -/
def openBinders (lamOk : Bool) : List Nat → Expr → Except Unit (List Expr × Expr)
  | [], e => .ok ([], e)
  | x :: xs, .pi t b => do
    let (ds, body) ← openBinders lamOk xs (instantiate1 (.fvar x) b 0)
    pure (t :: ds, body)
  | x :: xs, .lam t b =>
    if lamOk then do
      let (ds, body) ← openBinders lamOk xs (instantiate1 (.fvar x) b 0)
      pure (t :: ds, body)
    else .error ()
  | _ :: _, _ => .error ()

/-- `local_ctx::mk_pi(fvars, e)` (or `mk_lambda`): abstract the body over all free variables and
domain `i` over the first `i`, and wrap. -/
def closeBinders (isPi : Bool) (xs : List Nat) (doms : List Expr) (body : Expr) : Expr :=
  go xs.length (abstractFV xs body 0)
where
  go : Nat → Expr → Expr
    | 0, e => e
    | i + 1, e =>
      let d := abstractFV (xs.take i) (doms.getD i default) 0
      go i (if isPi then .pi d e else .lam d e)

/-- The final state of `elim_nested_inductive_fn`. -/
structure NestedCtx where
  /-- Inductive types of the environment, with their number of parameters. -/
  envNParams : Name → Option Nat
  /-- Names of every type in the auxiliary declaration (`m_new_types`). -/
  newTypes : List Name
  /-- `m_params`. -/
  params : List Nat
  /-- `m_nested_aux`: `I Ds` over `m_params`, and the auxiliary type's name. -/
  table : List (Expr × Name)
  /-- `m_lvls`. -/
  lvls : List Level

/-- `is_nested_inductive_app`: `some np` when `e` is `I Ds is` with `I` an inductive type of the
environment with `np` parameters and `Ds` mentioning a type of the declaration; throws when such
`Ds` has loose bound variables. -/
def isNestedApp (ctx : NestedCtx) (e : Expr) : Except Unit (Option Nat) :=
  match e, getAppFn e with
  | .app _ _, .const I _ =>
    match ctx.envNParams I with
    | none => .ok none
    | some np =>
      let args := getAppArgs e
      if args.length < np then .ok none
      else
        let ds := args.take np
        if ds.any (anyConst (fun n => ctx.newTypes.contains n)) then
          if ds.any hasLooseBVars then .error () else .ok (some np)
        else .ok none
  | _, _ => .ok none

/-- `replace_params(e, As)`: re-express a term over `As` as one over `m_params`. -/
def replaceParams (ctx : NestedCtx) (As : List Nat) (e : Expr) : Expr :=
  instantiateRevFV ctx.params (abstractFV As e 0) 0

/-- `replace_if_nested` against the final table. -/
def replaceIfNested (ctx : NestedCtx) (As : List Nat) (e : Expr) : Except Unit (Option Expr) := do
  match ← isNestedApp ctx e with
  | none => pure none
  | some np =>
    let args := getAppArgs e
    let key := replaceParams ctx As (mkAppN (getAppFn e) (args.take np))
    match ctx.table.find? (fun p => exprEq p.1 key) with
    | some (_, aux) =>
      pure (some (mkAppN (mkAppN (.const aux ctx.lvls) (As.map .fvar)) (args.drop np)))
    | none => .error ()  -- the C++ creates the auxiliary types here; outside this floor

/-- One constructor type through the main elimination loop: open the parameters as `As`,
replace every nested occurrence, close. -/
def eliminateCtor (ctx : NestedCtx) (As : List Nat) (c : Expr) : Except Unit Expr := do
  if As.length ≠ ctx.params.length then .error () else
  let (doms, body) ← openBinders false As c
  let body' ← replaceM (fun t _ => replaceIfNested ctx As t) body 0
  pure (closeBinders true As doms body')

/-- What restoration reads from the auxiliary environment and the recursor-name map. -/
structure RestoreCtx where
  /-- `m_aux2nested`. -/
  aux2nested : Name → Option Expr
  /-- `get_nested_if_aux_constructor`: for a constructor of an auxiliary type, the nested
  occurrence and the auxiliary type's name. -/
  auxCtor : Name → Option (Expr × Name)
  /-- `aux_rec_name_map`. -/
  recMap : Name → Option Name

/-- The `replace` callback of `restore_nested`, after the parameters are opened as `As`. -/
def restoreStep (params : List Nat) (rc : RestoreCtx) (As : List Nat) (t : Expr) :
    Except Unit (Option Expr) :=
  let np := params.length
  let viaRec : Option Expr := match t with
    | .const n ls => (rc.recMap n).map (fun r => .const r ls)
    | _ => none
  match viaRec with
  | some r => .ok (some r)
  | none =>
    match getAppFn t with
    | .const fn _ =>
      let args := getAppArgs t
      match rc.aux2nested fn with
      | some nested =>
        if args.length < np then .error ()
        else .ok (some (mkAppN (instantiateRevFV As (abstractFV params nested 0) 0) (args.drop np)))
      | none =>
        match rc.auxCtor fn with
        | some (nested, auxI) =>
          if args.length < np then .error ()
          else
            let newNested := instantiateRevFV As (abstractFV params nested 0) 0
            match getAppFn newNested with
            | .const I ls =>
              .ok (some (mkAppN (mkAppN (.const (replacePrefix fn auxI I) ls)
                (getAppArgs newNested)) (args.drop np)))
            | _ => .error ()
        | none => .ok none
    | _ => .ok none

/-- `restore_nested(e)`, opening the parameters as the fresh free variables `As`. -/
def restoreNested (params : List Nat) (rc : RestoreCtx) (As : List Nat) (e : Expr) :
    Except Unit Expr := do
  if As.length ≠ params.length then .error () else
  let isPi := match e with | .pi .. => true | _ => false
  let (doms, body) ← openBinders true As e
  let body' ← replaceM (fun t _ => restoreStep params rc As t) body 0
  pure (closeBinders isPi As doms body')

/-! ## Equality -/

theorem exprEq_iff : ∀ a b : Expr, exprEq a b = true ↔ a = b := sorry

/-- The renaming of the parameters `xs` to `ys` at offset `k`, as the round trip computes it. -/
def rn (xs ys : List Nat) (e : Expr) (k : Nat) : Expr := instantiateRevFV ys (abstractFV xs e k) k

/-- Free variables of `e` among `xs`. -/
abbrev FVIn (xs : List Nat) (e : Expr) : Prop := anyFVar (fun x => !(revIndexOf xs x).isSome) e = false

/-- Restoration undoes one rewritten node: the parameter round trip. The key was stored over
`m_params` (`replace_params`), and restoration reads it back over `ys`; the three passes compose
to the renaming `rn xs ys` because the nested occurrence `I Ds` has no loose bound variable
(the `is_nested_inductive_app` check) and its free variables are among `xs`. -/
theorem restore_rewritten (ctx : NestedCtx) (rc : RestoreCtx) (xs ys : List Nat)
    (hP : ctx.params.Nodup) (hlx : xs.length = ctx.params.length)
    (hly : ys.length = ctx.params.length)
    (hinv : ∀ key n, (key, n) ∈ ctx.table → rc.aux2nested n = some key)
    (hrecAux : ∀ key n, (key, n) ∈ ctx.table → rc.recMap n = none)
    {e r : Expr} (k : Nat) (hfv : FVIn xs e) (hr : replaceIfNested ctx xs e = .ok (some r)) :
    restoreStep ctx.params rc ys (rn xs ys r k) = .ok (some (rn xs ys e k)) := sorry

theorem restore_eliminateCtor (ctx : NestedCtx) (rc : RestoreCtx) (As As' : List Nat)
    (c c' : Expr)
    (hP : ctx.params.Nodup) (hAs : As.Nodup) (hAs' : As'.Nodup)
    (hlen' : As'.length = ctx.params.length)
    (hclosed : anyFVar (fun _ => true) c = false)
    (hbv : hasLooseBVars c = false)
    (hres : anyName (fun n => nestedPrefix.isPrefixOf n) c = false)
    (hinv : ∀ key n, (key, n) ∈ ctx.table → rc.aux2nested n = some key)
    (hrecAux : ∀ key n, (key, n) ∈ ctx.table → rc.recMap n = none)
    (haux : ∀ n key, rc.aux2nested n = some key → nestedPrefix.isPrefixOf n = true)
    (hctor : ∀ n r, rc.auxCtor n = some r → nestedPrefix.isPrefixOf n = true)
    (hrec : ∀ n r, rc.recMap n = some r → nestedPrefix.isPrefixOf n = true)
    (h : eliminateCtor ctx As c = .ok c') :
    restoreNested ctx.params rc As' c' = .ok c := sorry

/-- An accepted declaration's constructor types meet the reserved-name hypothesis, so the round
trip holds for each of them (with `guardDecl_restore_hyp`, TB-K-NESTEDGUARD). -/
theorem restore_guarded (ctx : NestedCtx) (rc : RestoreCtx) (As As' : List Nat)
    {ts : List IndType} (hg : guardDecl ts = true) {t : IndType} (ht : t ∈ ts)
    {cn : Name × Expr} (hcn : cn ∈ t.ctors) (c' : Expr)
    (hP : ctx.params.Nodup) (hAs : As.Nodup) (hAs' : As'.Nodup)
    (hlen' : As'.length = ctx.params.length)
    (hclosed : anyFVar (fun _ => true) cn.2 = false)
    (hbv : hasLooseBVars cn.2 = false)
    (hinv : ∀ key n, (key, n) ∈ ctx.table → rc.aux2nested n = some key)
    (hrecAux : ∀ key n, (key, n) ∈ ctx.table → rc.recMap n = none)
    (haux : ∀ n key, rc.aux2nested n = some key → nestedPrefix.isPrefixOf n = true)
    (hctor : ∀ n r, rc.auxCtor n = some r → nestedPrefix.isPrefixOf n = true)
    (hrec : ∀ n r, rc.recMap n = some r → nestedPrefix.isPrefixOf n = true)
    (h : eliminateCtor ctx As cn.2 = .ok c') :
    restoreNested ctx.params rc As' c' = .ok cn.2 := sorry

/-- The statement Blueprint/Kernel/InductiveNested.lean carried for IND-NESTED-1, verbatim. -/
def BlueprintStatement : Prop :=
  ∀ (ctx : NestedCtx) (rc : RestoreCtx) (As As' : List Nat) (c c' : Expr),
    ctx.params.Nodup → As.Nodup → As'.Nodup → (∀ x ∈ As, x ∉ ctx.params) →
    As'.length = ctx.params.length →
    anyFVar (fun _ => true) c = false →
    anyName (fun n => nestedPrefix.isPrefixOf n) c = false →
    (∀ key n, (key, n) ∈ ctx.table → rc.aux2nested n = some key) →
    (∀ n key, rc.aux2nested n = some key → nestedPrefix.isPrefixOf n = true) →
    (∀ n r, rc.auxCtor n = some r → nestedPrefix.isPrefixOf n = true) →
    (∀ n r, rc.recMap n = some r → nestedPrefix.isPrefixOf n = true) →
    eliminateCtor ctx As c = .ok c' →
    restoreNested ctx.params rc As' c' = .ok c

/-- `Tree`, `List`, and the auxiliary name `_nested.List_1`. -/
def exTree : Name := ["Tree"]

def exList : Name := ["List"]

def exAux : Name := ["_nested", "List_1"]

/-- One parameter, free variable `100`; the table holds `List (Tree p) ↦ _nested.List_1`. -/
def exCtx : NestedCtx where
  envNParams n := if n = exList then some 1 else none
  newTypes := [exTree, exAux]
  params := [100]
  table := [(.app (.const exList [.zero]) (.app (.const exTree []) (.fvar 100)), exAux)]
  lvls := []

def exRc : RestoreCtx where
  aux2nested n := if n = exAux then
    some (.app (.const exList [.zero]) (.app (.const exTree []) (.fvar 100))) else none
  auxCtor _ := none
  recMap _ := none

/-- A constructor type with a loose bound variable: `(α : Type 0) → #5`. -/
def exLoose : Expr := .pi (.sort .zero) (.bvar 5)

/-- Elimination lowers the loose variable when it opens the parameter and does not raise it when
it closes; restoration does the same again. -/
theorem loose_breaks :
    eliminateCtor exCtx [7] exLoose = .ok (.pi (.sort .zero) (.bvar 4)) ∧
      restoreNested exCtx.params exRc [9] (.pi (.sort .zero) (.bvar 4)) =
        .ok (.pi (.sort .zero) (.bvar 3)) := sorry

/-- No parameters, so the occurrence `List Tree` becomes the bare constant `_nested.List_1`,
which a recursor-name map answering for that name rewrites first. -/
def exCtx0 : NestedCtx where
  envNParams n := if n = exList then some 1 else none
  newTypes := [exTree, exAux]
  params := []
  table := [(.app (.const exList [.zero]) (.const exTree []), exAux)]
  lvls := []

def exRc0 : RestoreCtx where
  aux2nested n := if n = exAux then some (.app (.const exList [.zero]) (.const exTree [])) else none
  auxCtor _ := none
  recMap n := if n = exAux then some ["_nested", "rec_1"] else none

/-- `List Tree → Tree`. -/
def exNode0 : Expr := .pi (.app (.const exList [.zero]) (.const exTree [])) (.const exTree [])

theorem recMap_breaks :
    eliminateCtor exCtx0 [] exNode0 = .ok (.pi (.const exAux []) (.const exTree [])) ∧
      restoreNested exCtx0.params exRc0 [] (.pi (.const exAux []) (.const exTree [])) =
        .ok (.pi (.const ["_nested", "rec_1"] []) (.const exTree [])) := sorry

/-- **The blueprint statement was false**, on two counts: a loose bound variable in `c`
(`loose_breaks`), and a recursor-name map answering for an auxiliary type's name
(`recMap_breaks`). Each witness meets every other hypothesis. -/
theorem blueprintStatement_false : ¬ BlueprintStatement := sorry

theorem blueprintStatement_false' :
    ∃ (ctx : NestedCtx) (rc : RestoreCtx) (c c' : Expr),
      ctx.params = [] ∧ anyFVar (fun _ => true) c = false ∧ hasLooseBVars c = false ∧
      anyName (fun n => nestedPrefix.isPrefixOf n) c = false ∧
      (∀ key n, (key, n) ∈ ctx.table → rc.aux2nested n = some key) ∧
      (∀ n key, rc.aux2nested n = some key → nestedPrefix.isPrefixOf n = true) ∧
      (∀ n r, rc.auxCtor n = some r → nestedPrefix.isPrefixOf n = true) ∧
      (∀ n r, rc.recMap n = some r → nestedPrefix.isPrefixOf n = true) ∧
      eliminateCtor ctx [] c = .ok c' ∧ restoreNested ctx.params rc [] c' ≠ .ok c := sorry

/-- `Tree.node : (α : Type) → List (Tree α) → Tree α`. -/
def exNode : Expr :=
  .pi (.sort (.succ .zero)) (.pi (.app (.const exList [.zero]) (.app (.const exTree []) (.bvar 0)))
    (.app (.const exTree []) (.bvar 1)))

/-- Elimination rewrites the field to `_nested.List_1 α`, and restoration over a different
parameter gives `Tree.node` back. -/
theorem node_roundTrip :
    eliminateCtor exCtx [7] exNode =
        .ok (.pi (.sort (.succ .zero)) (.pi (.app (.const exAux []) (.bvar 0))
          (.app (.const exTree []) (.bvar 1)))) ∧
      restoreNested exCtx.params exRc [9] (.pi (.sort (.succ .zero))
        (.pi (.app (.const exAux []) (.bvar 0)) (.app (.const exTree []) (.bvar 1)))) = .ok exNode := sorry

/-- Without `check_no_nested_aux` (#14616): a constructor that itself names `_nested.List_1` is
left alone by elimination and rewritten by restoration. -/
theorem nestedAux_breaks :
    eliminateCtor exCtx [7] (.pi (.sort (.succ .zero)) (.pi (.app (.const exAux []) (.bvar 0))
        (.app (.const exTree []) (.bvar 1)))) =
      .ok (.pi (.sort (.succ .zero)) (.pi (.app (.const exAux []) (.bvar 0))
        (.app (.const exTree []) (.bvar 1)))) ∧
    restoreNested exCtx.params exRc [9] (.pi (.sort (.succ .zero))
        (.pi (.app (.const exAux []) (.bvar 0)) (.app (.const exTree []) (.bvar 1)))) = .ok exNode := sorry
end Formalization.Kernel.InductiveNested
