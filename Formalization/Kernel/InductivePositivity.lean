/-
The declaration-time checks of inductive.cpp that remained unmirrored: `check_inductive_types`
(254-317), `is_valid_ind_app` (381-401, 403-410), `is_ind_occ` and `has_ind_occ` (412-422),
`is_rec_argument` (424-433), `check_positivity` (435-454) and `check_constructors` (456-500),
at 470d5ce, with `whnf`, `infer`, `is_def_eq` and `tc().check` as oracles. `ensure_sort` and
`ensure_type` (type_checker.cpp 62-71, 374-376; type_checker.h 164-166) are mirrored over the
`whnf` and `infer` oracles; the field-universe gate is TB-K-INDELIM's `fieldLevelOk` and the
mutual-universe test is TB-K-LEVELNORM's `isEquivalentK`.

What is mirrored, case for case:

* `check_inductive_types`: for each type, `check_name` of the type and its recursor,
  `check_no_metavar_no_fvar`, `tc().check`, then the telescope loop with `whnf` before the loop
  and after every step: the first `nparams` binders of the first type create the parameters
  (`mk_local_decl_for`), those of a later type are compared with them by `is_def_eq` and
  replaced by them; further binders are indices; the parameter count must be `nparams`; the end
  goes through `ensure_sort`; the first type fixes the result level, a later one must be
  `is_equivalent` to it (`checkType`, `typeLoop`, `restTypes`, `checkInductiveTypes`).
* `check_constructors`: per type and constructor, the duplicate test, `check_name`,
  `check_no_metavar_no_fvar`, `tc().check`, then the syntactic binder loop (no `whnf`): the
  first `nparams` domains `is_def_eq` to the parameter types, the parameter substituted; each
  further domain through `ensure_type`, the field-universe gate, `check_positivity` unless the
  declaration is unsafe, then a fresh local; the end must pass `is_valid_ind_app(t, idx)`
  (`ctorLoop`, `checkCtor`, `ctorsLoop`, `checkConstructors`).
* `check_positivity`: `whnf`; no occurrence: accept; a Pi: reject an occurrence in the domain,
  else recurse into the body opened with a fresh local; otherwise accept exactly a valid
  application of some type of the block (`checkPos`).
* `is_valid_ind_app(t, i)`: the head is the constant of type `i` at the declaration's levels
  (expression equality), the argument count is `nparams + nindices[i]`, the first `nparams`
  arguments are the parameter free variables, and no index mentions a type of the block (the
  lean4#2125 test); `is_valid_ind_app(t)` answers the first such `i` (`validIndAppAt`,
  `validIndApp`).
* `is_rec_argument`: `whnf`, open every Pi with a fresh local, `whnf` again, and answer
  `is_valid_ind_app` of the end (`isRecArg`).

Interface (`Oracles`). `whnf`, `infer` and `is_def_eq` in a local context, `tc().check` of a
closed type, `check_name`, `consume_type_annotations` (applied to every local's type, as
`mk_local_decl_for` does), the name generator (`fresh`, a function of the local context) and the
fuel of `is_geq`. All unconstrained; a theorem that needs a property of one says so. `none` from
`whnf` or `infer` is a thrown exception. `Oracles.ofWhnf` puts TB-K-WHNF's mirror in the `whnf`
slot, and the non-degeneracy examples run on it.

Modelling choices.
* Terms are Expr.lean's (no metavariables, no binder names; `check_no_metavar_no_fvar` is the
  `has_fvar` test). Instantiation is TB-K-DEBRUIJN's `instantiate`, as in Whnf.lean.
* The local context is threaded functionally: each loop sees the parameters and the locals of
  its own telescope, not the dead locals of earlier telescopes that `m_lctx` keeps. No term
  reachable from a later step mentions a dead local, so the oracles see the same terms.
* Every loop is indexed by fuel (`0` aborts, as a throw). The C++ loops are bounded by the
  telescope length except where `whnf` can grow it; `checkPos_mono` shows fuel only matters by
  running out.
* A thrown error carries its class (`Err`), which the differential test compares with the
  kernel's message. `Err` has no derived instances.
* `expr ==` is never used in a definition: `is_valid_ind_app`'s comparisons are written out
  (`isConstAt`, `isFVarId`), since the derived `DecidableEq` of `Expr` fails comparator's
  definition match.

What is proved.
* (a) Strict positivity. `checkPos_iff`: `check_positivity` accepts a field type exactly when it
  is `StrictlyPositive`, the textbook definition (no occurrence; or a Pi whose domain has none
  and whose body is strictly positive; or a valid application of a block type) with "converts
  to" read as "`whnf` gives", over the declarative occurrence relation `OccAt` and the
  declarative `ValidIndAppAt`. `checkPos_stable_iff`: when `whnf` changes nothing, acceptance
  is `PositivePositions`: every occurrence of a block type sits on a path made of Pi codomains
  then application functions, ending at the head of a valid application; no occurrence is in a
  Pi domain, in an argument, under a lambda or a `let`. `checkPos_whnf_matters`: with TB-K-WHNF's
  mirror, a field whose occurrence is erased by delta and beta is accepted.
* `is_rec_argument` answers the unique block type whose valid application ends the `whnf`
  telescope (`isRecArg_iff`, `validIndAppAt_unique`).
* (b) Constructor shape. `checkCtor_sound`: an accepted constructor's type is a telescope
  whose first `nparams` binders are the block's parameters, each domain `is_def_eq` to the
  parameter's type (`ParamsTele`), whose remaining binders are fields in the inductive's
  universe under every assignment (or the inductive is a predicate) and strictly positive
  (`FieldsTele`), and whose end, opened with those free variables, is `I params indices` for the
  constructor's own type `I`, with no block type in the indices (`ValidIndAppAt`). The no-free-
  variable check is what makes "exactly the parameters" true: without it a constructor with no
  binders at all passes (`noFVarCheck_refuted`).
* (c) Mutual block. `checkInductiveTypes_sound`: the first type's leading `nparams` binders
  (after `whnf`) create the parameters (`ParamsMade`); every later type's are `is_def_eq` to
  them (`ParamsMatch`); every type then has an index telescope ending in a sort (`Indices`)
  whose level equals the first type's under every assignment (`isEquivalentK_sound`).
* Non-degeneracy. `(T → Nat) → T` is rejected as non-positive, by the mirror and by the whole
  constructor check (`negCtor_rejected`); a positivity check that ignores Pi domains accepts it
  (`ignoreDomains_refuted`); one that skips `whnf` rejects a field that `whnf` makes
  occurrence-free and reports a hidden negative occurrence as invalid rather than non-positive
  (`noWhnf_refuted`); a wrong parameter, a wrong result, an index mentioning the block, and
  mutual types in different universes are each rejected (`wrongParam_rejected`,
  `wrongResult_rejected`, `indexOcc_rejected`, `mutualSorts_rejected`), and `max u 0` against
  `u` is accepted (`mutualEquiv_accepted`).

Crux record (CONTRACT.md). Hard step: (a), that the checks performed on `whnf`-normalized,
freshly opened bodies decide a property of positions in the original term. Disposition: proved
for the reduction-free case (`checkPos_stable_iff`) through invariance of occurrence paths and
of `ValidIndAppAt` under substitutions that send bound variables to bound or non-parameter
free variables (`occAt_subst`, `validAt_subst`); with reduction, the claim is the textbook
definition modulo `whnf` (`checkPos_iff`), which is as far as a syntactic statement goes. That
an accepted declaration has a model is not stated: it needs a typing judgment for inductive
declarations (TB-K-INDUCTIVE).
-/
import Formalization.Kernel.Expr
import Formalization.Kernel.DeBruijn
import Formalization.Kernel.InductiveElim
import Formalization.Kernel.LevelNormalize
import Formalization.Kernel.Whnf

namespace Formalization.Kernel.InductivePositivity

open Formalization.Kernel.Level (Level eval)
open Formalization.Kernel.Expr (Expr Name)
open Formalization.Kernel.Expr.Expr (getAppFn getAppArgs mkAppN anyConst anyFVar getAppFn_mkAppN
  getAppArgs_mkAppN mkAppN_getApp mkAppN_append)
open Formalization.Kernel.DeBruijn (instantiate subst up rename scons hasFVar instantiate_zero)
open Formalization.Kernel.InductiveElim (fieldLevelOk fieldLevelOk_sound)
open Formalization.Kernel.LevelNormalize (isort isort_spec isEquivalentK isEquivalentK_sound)

/-! ## The checker's state and oracles -/

/-- A local declaration made by `mk_local_decl_for`: identifier and type. -/
structure Local where
  id : Nat
  type : Expr

/-- The local context, newest declaration first. -/
abbrev Ctx := List Local

/-- What `add_inductive_fn` asks of the type checker and the environment. -/
structure Oracles where
  /-- `tc().whnf(t)`; `none` throws. -/
  whnf : Ctx → Expr → Option Expr
  /-- `tc().infer(t)` (infer-only mode); `none` throws. -/
  infer : Ctx → Expr → Option Expr
  /-- `tc().is_def_eq(t1, t2)`. -/
  isDefEq : Ctx → Expr → Expr → Bool
  /-- `tc().check(t, m_lparams)` of a closed type succeeds. -/
  check : Expr → Bool
  /-- `m_env.check_name(n)` succeeds. -/
  nameOk : Name → Bool
  /-- `consume_type_annotations`, applied to a local's type. -/
  annot : Expr → Expr
  /-- The identifier `m_ngen` draws for the next local. -/
  fresh : Ctx → Nat
  /-- The fuel of the `is_geq` mirror (LevelGeq.lean). -/
  geqFuel : Nat

/-- The classes of `kernel_exception` these checks throw. -/
inductive Err where
  | name | fvar | typeCheck | paramMismatch | nparams | notSort | universe
  | dupCtor | ctorParam | fieldUniverse | nonPositive | nonValid | badReturn | abort

/-- A constructor: name and type. -/
structure Ctor where
  name : Name
  type : Expr

/-- An `inductive_type`: name, type, constructors. -/
structure IndType where
  name : Name
  type : Expr
  ctors : List Ctor

/-- An `inductive_decl`: universe parameters, parameter count, types, safety. -/
structure Decl where
  lparams : List Nat
  nparams : Nat
  types : List IndType
  isUnsafe : Bool

/-- What `check_inductive_types` leaves in `add_inductive_fn`'s fields: the names of
`m_ind_cnsts`, `m_levels`, `m_params` (with their types), `m_nindices`, `m_result_level`. -/
structure Block where
  names : List Name
  levels : List Level
  params : List Local
  nindices : List Nat
  result : Level

/-! ## `is_valid_ind_app`, `has_ind_occ` -/

/-- `has_ind_occ(t)`: some constant of `t` is named like a type of the block. -/
def hasIndOcc (B : Block) (t : Expr) : Bool := anyConst (fun n => B.names.contains n) t

/-- `e` is the free variable `x`. -/
def isFVarId (x : Nat) : Expr → Bool
  | .fvar y => y == x
  | _ => false

/-- `m_params[i] == args[i]` for every parameter. -/
def paramsOk : List Local → List Expr → Bool
  | [], _ => true
  | p :: ps, a :: as => isFVarId p.id a && paramsOk ps as
  | _ :: _, [] => false

/-- `e == mk_constant(n, ls)`. -/
def isConstAt (n : Name) (ls : List Level) : Expr → Bool
  | .const m ms => m == n && ms == ls
  | _ => false

/-- `is_valid_ind_app(t, i)`. -/
def validIndAppAt (B : Block) (t : Expr) (i : Nat) : Bool :=
  match B.names[i]?, B.nindices[i]? with
  | some n, some ni =>
    isConstAt n B.levels (getAppFn t) && (getAppArgs t).length == B.params.length + ni &&
      paramsOk B.params (getAppArgs t) &&
      ((getAppArgs t).drop B.params.length).all (fun a => !hasIndOcc B a)
  | _, _ => false

/-- The first `j` in `[i, i + k)` with `p j`. -/
def findIdx (p : Nat → Bool) : Nat → Nat → Option Nat
  | _, 0 => none
  | i, k + 1 => if p i then some i else findIdx p (i + 1) k

/-- `is_valid_ind_app(t)`: the first type of the block of which `t` is a valid application. -/
def validIndApp (B : Block) (t : Expr) : Option Nat := findIdx (validIndAppAt B t) 0 B.names.length

/-- `is_pi`. -/
def isPi : Expr → Bool
  | .pi _ _ => true
  | _ => false

/-- `mk_local_decl_for(t)` on a Pi with domain `d`. -/
def mkLocal (O : Oracles) (Γ : Ctx) (d : Expr) : Local := ⟨O.fresh Γ, O.annot d⟩

/-! ## `check_positivity`, `is_rec_argument` -/

/-- `check_positivity(t, cnstr_name, arg_idx)`. -/
def checkPos (O : Oracles) (B : Block) : Nat → Ctx → Expr → Except Err Unit
  | 0, _, _ => .error .abort
  | n + 1, Γ, t =>
    match O.whnf Γ t with
    | none => .error .abort
    | some t =>
      if hasIndOcc B t = false then .ok ()
      else match t with
        | .pi d b =>
          if hasIndOcc B d then .error .nonPositive
          else checkPos O B n (mkLocal O Γ d :: Γ) (instantiate b 0 [.fvar (O.fresh Γ)])
        | t => match validIndApp B t with
          | some _ => .ok ()
          | none => .error .nonValid

/-- `is_rec_argument(t)`: `none` throws, `some r` answers `r`. -/
def isRecArg (O : Oracles) (B : Block) : Nat → Ctx → Expr → Option (Option Nat)
  | 0, _, _ => none
  | n + 1, Γ, t =>
    match O.whnf Γ t with
    | none => none
    | some (.pi d b) => isRecArg O B n (mkLocal O Γ d :: Γ) (instantiate b 0 [.fvar (O.fresh Γ)])
    | some t => some (validIndApp B t)

/-! ## `ensure_sort`, `ensure_type` -/

/-- `ensure_sort(e)`: the level of `e` if it is a sort, else of its `whnf` if that is. -/
def ensureSort (O : Oracles) (Γ : Ctx) (e : Expr) : Option Level :=
  match e with
  | .sort l => some l
  | _ => match O.whnf Γ e with
    | some (.sort l) => some l
    | _ => none

/-- `ensure_type(e)`: `ensure_sort(infer(e))`. -/
def ensureType (O : Oracles) (Γ : Ctx) (e : Expr) : Option Level :=
  match O.infer Γ e with
  | some T => ensureSort O Γ T
  | none => none

/-! ## `check_inductive_types` -/

/-- Continue with the `whnf` of `t`, or throw. -/
def withWhnf {α : Type} (O : Oracles) (Γ : Ctx) (t : Expr) (k : Expr → Except Err α) : Except Err α :=
  match O.whnf Γ t with
  | none => .error .abort
  | some w => k w

/-- The `while (is_pi(type))` loop of `check_inductive_types` for one type, on a `whnf`-ed
`t`: parameters `ps` (created when `first`), local context, parameter count `i`, index count
`k`. Answers the parameters, the counts, the context and the end. -/
def typeLoop (O : Oracles) (np : Nat) (first : Bool) :
    Nat → List Local → Ctx → Nat → Nat → Expr → Except Err (List Local × Nat × Nat × Ctx × Expr)
  | 0, _, _, _, _, _ => .error .abort
  | n + 1, ps, Γ, i, k, t =>
    match t with
    | .pi d b =>
      if i < np then
        if first then
          withWhnf O (mkLocal O Γ d :: Γ) (instantiate b 0 [.fvar (O.fresh Γ)]) fun w =>
            typeLoop O np first n (ps ++ [mkLocal O Γ d]) (mkLocal O Γ d :: Γ) (i + 1) k w
        else match ps[i]? with
          | some p =>
            if O.isDefEq Γ d p.type then
              withWhnf O Γ (instantiate b 0 [.fvar p.id]) fun w =>
                typeLoop O np first n ps Γ (i + 1) k w
            else .error .paramMismatch
          | none => .error .abort
      else
        withWhnf O (mkLocal O Γ d :: Γ) (instantiate b 0 [.fvar (O.fresh Γ)]) fun w =>
          typeLoop O np first n ps (mkLocal O Γ d :: Γ) i (k + 1) w
    | t => .ok (ps, i, k, Γ, t)

/-- One iteration of `check_inductive_types`' outer loop: the parameters (all of them for a later
type), the result level fixed by the first type; answers the parameters, the index count and
the type's own level. -/
def checkType (O : Oracles) (np fuel : Nat) (first : Bool) (ps : List Local) (rl : Level)
    (T : IndType) : Except Err (List Local × Nat × Level) :=
  if O.nameOk T.name = false then .error .name
  else if O.nameOk (T.name ++ ["rec"]) = false then .error .name
  else if hasFVar T.type then .error .fvar
  else if O.check T.type = false then .error .typeCheck
  else
    let Γ0 : Ctx := if first then [] else ps.reverse
    withWhnf O Γ0 T.type fun w =>
      match typeLoop O np first fuel ps Γ0 0 0 w with
      | .error e => .error e
      | .ok (ps', i, k, Γ, t) =>
        if i == np then
          match ensureSort O Γ t with
          | none => .error .notSort
          | some l =>
            if first then .ok (ps', k, l)
            else if isEquivalentK l rl then .ok (ps', k, l)
            else .error .universe
        else .error .nparams

/-- The later types: their index counts. -/
def restTypes (O : Oracles) (np fuel : Nat) (ps : List Local) (rl : Level) :
    List IndType → Except Err (List Nat)
  | [] => .ok []
  | T :: Ts =>
    match checkType O np fuel false ps rl T with
    | .error e => .error e
    | .ok (_, k, _) =>
      match restTypes O np fuel ps rl Ts with
      | .error e => .error e
      | .ok ks => .ok (k :: ks)

/-- `check_inductive_types()`, answering the fields it initializes. An empty block is rejected
before (`elim_nested_inductive_fn`); here it aborts. -/
def checkInductiveTypes (O : Oracles) (fuel : Nat) (d : Decl) : Except Err Block :=
  match d.types with
  | [] => .error .abort
  | T :: Ts =>
    match checkType O d.nparams fuel true [] .zero T with
    | .error e => .error e
    | .ok (ps, k, l) =>
      match restTypes O d.nparams fuel ps l Ts with
      | .error e => .error e
      | .ok ks =>
        .ok { names := d.types.map (·.name), levels := d.lparams.map .param, params := ps,
              nindices := k :: ks, result := l }

/-! ## `check_constructors` -/

/-- The `while (is_pi(t))` loop of `check_constructors`, from binder `i`; answers the end. -/
def ctorLoop (O : Oracles) (B : Block) (uns : Bool) : Nat → Ctx → Nat → Expr → Except Err Expr
  | 0, _, _, _ => .error .abort
  | n + 1, Γ, i, t =>
    match t with
    | .pi d b =>
      if i < B.params.length then
        match B.params[i]? with
        | some p =>
          if O.isDefEq Γ d p.type then ctorLoop O B uns n Γ (i + 1) (instantiate b 0 [.fvar p.id])
          else .error .ctorParam
        | none => .error .abort
      else
        match ensureType O Γ d with
        | none => .error .notSort
        | some l =>
          if fieldLevelOk isort O.geqFuel B.result l = false then .error .fieldUniverse
          else
            let pos : Except Err Unit := if uns then .ok () else checkPos O B n Γ d
            match pos with
            | .error e => .error e
            | .ok () =>
              ctorLoop O B uns n (mkLocal O Γ d :: Γ) (i + 1) (instantiate b 0 [.fvar (O.fresh Γ)])
    | t => .ok t

/-- One constructor of type `idx`, given the names already seen for that type. -/
def checkCtor (O : Oracles) (B : Block) (uns : Bool) (fuel idx : Nat) (found : List Name)
    (c : Ctor) : Except Err Unit :=
  if found.contains c.name then .error .dupCtor
  else if O.nameOk c.name = false then .error .name
  else if hasFVar c.type then .error .fvar
  else if O.check c.type = false then .error .typeCheck
  else
    match ctorLoop O B uns fuel B.params.reverse 0 c.type with
    | .error e => .error e
    | .ok t => if validIndAppAt B t idx then .ok () else .error .badReturn

/-- The constructors of type `idx`. -/
def ctorsLoop (O : Oracles) (B : Block) (uns : Bool) (fuel idx : Nat) :
    List Name → List Ctor → Except Err Unit
  | _, [] => .ok ()
  | found, c :: cs =>
    match checkCtor O B uns fuel idx found c with
    | .error e => .error e
    | .ok () => ctorsLoop O B uns fuel idx (c.name :: found) cs

/-- `check_constructors()`, from type `idx`. -/
def checkConstructors (O : Oracles) (B : Block) (uns : Bool) (fuel : Nat) :
    Nat → List IndType → Except Err Unit
  | _, [] => .ok ()
  | idx, T :: Ts =>
    match ctorsLoop O B uns fuel idx [] T.ctors with
    | .error e => .error e
    | .ok () => checkConstructors O B uns fuel (idx + 1) Ts

/-- The checks of `add_inductive_fn::operator()` mirrored here, in order: `check_inductive_types`,
then (after `declare_inductive_types`) `check_constructors`. -/
def checkDecl (O : Oracles) (fuel : Nat) (d : Decl) : Except Err Block :=
  match checkInductiveTypes O fuel d with
  | .error e => .error e
  | .ok B =>
    match checkConstructors O B d.isUnsafe fuel 0 d.types with
    | .error e => .error e
    | .ok () => .ok B

end Formalization.Kernel.InductivePositivity
