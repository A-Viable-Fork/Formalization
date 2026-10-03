/-
Blueprint floor IND-NESTED: nested-inductive elimination is undone exactly by restoration, on
constructor types (src/kernel/inductive.cpp at 470d5ce: `elim_nested_inductive_fn`,
`elim_nested_inductive_result::restore_nested`, `check_no_nested_aux`; receipts K062, K063).

The kernel checks a nested declaration (`Tree α` with a field `List (Tree α)`) by translating it to
a mutual one: each nested occurrence `I Ds is` becomes `Iaux As is`, where `Iaux` is a fresh
`_nested.*` copy of `I` specialised to `Ds`, and `As` are the declaration's parameters. The mutual
declaration is checked, then every constant it produced is rewritten back (`restore_nested`) and
added without being checked again, apart from the defensive re-checks of #14621. What the kernel
trusts is that the declaration it adds is the declaration it checked, read back. Both 2026
soundness bugs at this site broke that:

* #14616 (K063): a declaration could name `_nested.*` constants itself. `mk_unique_name` checks
  only the environment, so a user-written `_nested.List_1` is restored to whatever the elimination
  assigned that name: the declaration is checked as one thing and added as another.
* #14576 (K002, K062): the parameters `Ds` of a nested occurrence do not appear in the auxiliary
  declaration at all, so nothing type-checked them. Fixed by type-checking `Ds` after restoration
  (#14577) and by the uniformity check (Blueprint/Kernel/InductiveUniform.lean, #14582).

Floor IND-NESTED-1 (`restore_replace_ctor`, sorry): for a constructor type `c` that has no free
variables (`check_no_metavar_no_fvar`) and no `_nested` name (`check_no_nested_aux`), with the
final table of auxiliary types, restoring the eliminated type gives back `c` exactly. The second
hypothesis is #14616's check: the example `restore_breaks_without_check_no_nested_aux` below
shows the identity failing without it. The first is #14607's.

Not stated, and why: the #14576 half is a typing claim (`Ds` is well typed, and an auxiliary type
is a faithful copy of `I Ds`). It needs a typing judgment for inductive declarations: this
repository has none, and lean4lean's (`VInductDecl.WF`, `VEnv.addInduct`) is `sorry` at 8223d22.
The round trip for recursor types and rules (restore's recursor-name and auxiliary-constructor
branches) is the next floor down; it needs a mirror of recursor construction (`mk_rec_infos`,
`mk_rec_rules`).

Modelling choices. The elimination loop is abstracted by its final state (`NestedCtx`): the
environment's inductive types with their parameter counts, the names of all types in the
auxiliary declaration, the parameter free variables and the table `m_nested_aux`. Where the C++
would extend the table (a key not yet present), the mirror throws: the floor is about the table
the loop ends with. The auxiliary environment is abstracted by the two lookups restoration makes
in it (`aux2nested`, `auxCtor`), with the property the kernel's naming gives them: every name they
answer for is under `_nested`. For `auxCtor` this rests on `check_name`: an auxiliary constructor
is named by `replace_prefix(J, auxJ)`, which leaves a constructor name outside `J`'s namespace
unchanged, and adding the auxiliary declaration then fails, since that name is already declared
(environment.cpp, `check_name`). Read, not receipted.

Crux record (CONTRACT.md). Hard step: the parameter round trip. The key is stored over `m_params`
(`replace_params`), consumed over the constructor's own parameters `As`, and restored over fresh
`As'`; three `abstract`/`instantiate_rev` passes must compose to a renaming. Disposition: open
(sorry). Planned route: a renaming lemma for `abstractFV`/`instantiateRevFV` on terms whose free
variables lie in the abstracted list, then induction on `replaceM` with the invariant that every
node restoration rewrites is a node elimination produced.
-/
import Blueprint.Kernel.InductiveExpr

namespace Blueprint.Kernel.InductiveNested

open Formalization.Kernel.Level (Level)
open Blueprint.Kernel.InductiveExpr
open Blueprint.Kernel.InductiveExpr.Expr

/-- The reserved prefix `_nested`. -/
def nestedPrefix : Name := ["_nested"]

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

/-! ## Elimination -/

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
    match ctx.table.find? (fun p => p.1 == key) with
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

/-! ## Restoration -/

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

/-! ## The floor -/

/-- Floor IND-NESTED-1: on constructor types, restoration inverts elimination.
Estimated 600 to 1000 lines. Obstacles: (1) locally nameless bookkeeping: `openBinders` then
`closeBinders` is the identity on a closed telescope, and `abstractFV`/`instantiateRevFV`
compose to renamings on terms whose free variables are in the abstracted list (about 300 lines,
none of it in the repository yet; lean4lean's `VExpr` lemmas are de Bruijn only, without free
variables); (2) a simulation between the two `replaceM` traversals: every node restoration
rewrites carries an auxiliary name, hence was produced by elimination, by `hres` and the naming
hypotheses; (3) `mkAppN`/`getAppFn`/`getAppArgs` inversion. No semantics needed. -/
theorem restore_eliminateCtor (ctx : NestedCtx) (rc : RestoreCtx) (As As' : List Nat)
    (c c' : Expr)
    (hP : ctx.params.Nodup) (hAs : As.Nodup) (hAs' : As'.Nodup)
    (hdisj : ∀ x ∈ As, x ∉ ctx.params)
    (hlen' : As'.length = ctx.params.length)
    (hclosed : anyFVar (fun _ => true) c = false)
    (hres : anyName (fun n => nestedPrefix.isPrefixOf n) c = false)
    (hinv : ∀ key n, (key, n) ∈ ctx.table → rc.aux2nested n = some key)
    (haux : ∀ n key, rc.aux2nested n = some key → nestedPrefix.isPrefixOf n = true)
    (hctor : ∀ n r, rc.auxCtor n = some r → nestedPrefix.isPrefixOf n = true)
    (hrec : ∀ n r, rc.recMap n = some r → nestedPrefix.isPrefixOf n = true)
    (h : eliminateCtor ctx As c = .ok c') :
    restoreNested ctx.params rc As' c' = .ok c :=
  sorry

/-! ## Non-degeneracy, and the hypothesis #14616 supplies -/

section Examples

private def Tree : Name := ["Tree"]
private def List' : Name := ["List"]
private def aux : Name := ["_nested", "List_1"]
private def type1 : Expr := .sort (.succ .zero)

/-- `Tree.node : (α : Type) → List (Tree α) → Tree α`. -/
private def node : Expr :=
  .pi type1 (.pi (.app (.const List' [.zero]) (.app (.const Tree []) (.bvar 0)))
    (.app (.const Tree []) (.bvar 1)))

/-- Parameter free variable `100`; the table holds `List (Tree p) ↦ _nested.List_1`. -/
private def ctx : NestedCtx where
  envNParams n := if n = List' then some 1 else none
  newTypes := [Tree, aux]
  params := [100]
  table := [(.app (.const List' [.zero]) (.app (.const Tree []) (.fvar 100)), aux)]
  lvls := []

private def rc : RestoreCtx where
  aux2nested n := if n = aux then
    some (.app (.const List' [.zero]) (.app (.const Tree []) (.fvar 100))) else none
  auxCtor _ := none
  recMap _ := none

private def roundTrip (c : Expr) : Bool :=
  match eliminateCtor ctx [7] c with
  | .ok c' => match restoreNested ctx.params rc [9] c' with
    | .ok c'' => c'' == c
    | .error _ => false
  | .error _ => false

/-- Elimination rewrites the field to `_nested.List_1 α`. -/
example : (match eliminateCtor ctx [7] node with
    | .ok c' =>
      c' == .pi type1 (.pi (.app (.const aux []) (.bvar 0)) (.app (.const Tree []) (.bvar 1)))
    | .error _ => false) = true := by
  decide

/-- The hypotheses are satisfiable: `Tree.node` round-trips. -/
example : roundTrip node = true := by decide

/-- Without `check_no_nested_aux` (#14616): a constructor that itself names `_nested.List_1`,
here as a field of type `_nested.List_1 α`, is left alone by elimination but rewritten by
restoration, so the declaration added is not the declaration checked. -/
example : roundTrip (.pi type1 (.pi (.app (.const aux []) (.bvar 0))
    (.app (.const Tree []) (.bvar 1)))) = false := by decide

end Examples

end Blueprint.Kernel.InductiveNested
