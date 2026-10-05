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
  telescope (`isRecArg_sound`, `validIndAppAt_unique`).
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

/-- `buffer[i]`, absent past the end. Written out: the core `l[i]?` lemmas reach `omega` or
`LawfulGetElem` (tests/KernelExposure.lean). -/
def lget {α : Type} : List α → Nat → Option α
  | [], _ => none
  | a :: _, 0 => some a
  | _ :: l, i + 1 => lget l i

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
  match lget B.names i, lget B.nindices i with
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
        else match lget ps i with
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
        match lget B.params i with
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

/-! ## The specification, written apart from the code

Positions in a term are paths of steps into its children. `OccAt B t p`: a constant named like a
type of the block sits at path `p` of `t`. A valid application of type `i` is the type's
constant at the declaration's levels applied to the parameters' free variables and then to
`nindices[i]` indices that mention no type of the block. -/

/-- A step into a child: a Pi's domain or codomain, an application's function or argument, a
lambda's domain or body, a `let`'s type, value or body, under metadata, under a projection. -/
inductive Dir where
  | dom | cod | fn | arg | lamT | lamB | letT | letV | letB | md | pj

/-- A type of the block occurs in `t` at path `p`. -/
inductive OccAt (B : Block) : Expr → List Dir → Prop where
  | const {n : Name} {ls : List Level} : n ∈ B.names → OccAt B (.const n ls) []
  | dom {A b : Expr} {p : List Dir} : OccAt B A p → OccAt B (.pi A b) (.dom :: p)
  | cod {A b : Expr} {p : List Dir} : OccAt B b p → OccAt B (.pi A b) (.cod :: p)
  | fn {f a : Expr} {p : List Dir} : OccAt B f p → OccAt B (.app f a) (.fn :: p)
  | arg {f a : Expr} {p : List Dir} : OccAt B a p → OccAt B (.app f a) (.arg :: p)
  | lamT {t b : Expr} {p : List Dir} : OccAt B t p → OccAt B (.lam t b) (.lamT :: p)
  | lamB {t b : Expr} {p : List Dir} : OccAt B b p → OccAt B (.lam t b) (.lamB :: p)
  | letT {t v b : Expr} {p : List Dir} : OccAt B t p → OccAt B (.letE t v b) (.letT :: p)
  | letV {t v b : Expr} {p : List Dir} : OccAt B v p → OccAt B (.letE t v b) (.letV :: p)
  | letB {t v b : Expr} {p : List Dir} : OccAt B b p → OccAt B (.letE t v b) (.letB :: p)
  | md {e : Expr} {p : List Dir} : OccAt B e p → OccAt B (.mdata e) (.md :: p)
  | pj {s : Name} {i : Nat} {e : Expr} {p : List Dir} : OccAt B e p → OccAt B (.proj s i e) (.pj :: p)

/-- Some type of the block occurs in `t`. -/
def Occurs (B : Block) (t : Expr) : Prop := ∃ p, OccAt B t p

/-- `t` is a valid application of the block's type `i`: its constant at the declaration's levels,
applied to the parameters and to `nindices[i]` indices free of the block's types. -/
def ValidIndAppAt (B : Block) (t : Expr) (i : Nat) : Prop :=
  ∃ n ni idx, lget B.names i = some n ∧ lget B.nindices i = some ni ∧ idx.length = ni ∧
    t = mkAppN (.const n B.levels) (B.params.map (fun p => Expr.fvar p.id) ++ idx) ∧
    ∀ a ∈ idx, ¬ Occurs B a

/-- Strict positivity, the textbook definition with conversion read as the `whnf` oracle: the
block's types occur strictly positively in `t` when, after `whnf`, they do not occur at all; or
`t` is a Pi whose domain has no occurrence and whose body, opened with a fresh variable of the
domain's type, is strictly positive; or `t` is a valid application of a type of the block. -/
inductive StrictlyPositive (O : Oracles) (B : Block) : Ctx → Expr → Prop where
  | noOcc {Γ : Ctx} {t r : Expr} : O.whnf Γ t = some r → ¬ Occurs B r → StrictlyPositive O B Γ t
  | pi {Γ : Ctx} {t A b : Expr} : O.whnf Γ t = some (.pi A b) → ¬ Occurs B A →
      StrictlyPositive O B (⟨O.fresh Γ, O.annot A⟩ :: Γ) (instantiate b 0 [.fvar (O.fresh Γ)]) →
      StrictlyPositive O B Γ t
  | ind {Γ : Ctx} {t r : Expr} {i : Nat} : O.whnf Γ t = some r → ValidIndAppAt B r i →
      StrictlyPositive O B Γ t

/-! ## The occurrence test and the valid-application test decide the specification -/

theorem occurs_const {n : Name} {ls : List Level} : Occurs B (.const n ls) ↔ n ∈ B.names :=
  ⟨fun ⟨_, h⟩ => by cases h; assumption, fun h => ⟨[], .const h⟩⟩

theorem occurs_app {f a : Expr} : Occurs B (.app f a) ↔ Occurs B f ∨ Occurs B a :=
  ⟨fun ⟨_, h⟩ => by cases h with
    | fn h => exact Or.inl ⟨_, h⟩
    | arg h => exact Or.inr ⟨_, h⟩,
   fun h => h.elim (fun ⟨_, h⟩ => ⟨_, .fn h⟩) (fun ⟨_, h⟩ => ⟨_, .arg h⟩)⟩

theorem occurs_pi {A b : Expr} : Occurs B (.pi A b) ↔ Occurs B A ∨ Occurs B b :=
  ⟨fun ⟨_, h⟩ => by cases h with
    | dom h => exact Or.inl ⟨_, h⟩
    | cod h => exact Or.inr ⟨_, h⟩,
   fun h => h.elim (fun ⟨_, h⟩ => ⟨_, .dom h⟩) (fun ⟨_, h⟩ => ⟨_, .cod h⟩)⟩

theorem occurs_lam {t b : Expr} : Occurs B (.lam t b) ↔ Occurs B t ∨ Occurs B b :=
  ⟨fun ⟨_, h⟩ => by cases h with
    | lamT h => exact Or.inl ⟨_, h⟩
    | lamB h => exact Or.inr ⟨_, h⟩,
   fun h => h.elim (fun ⟨_, h⟩ => ⟨_, .lamT h⟩) (fun ⟨_, h⟩ => ⟨_, .lamB h⟩)⟩

theorem occurs_letE {t v b : Expr} : Occurs B (.letE t v b) ↔ (Occurs B t ∨ Occurs B v) ∨ Occurs B b :=
  ⟨fun ⟨_, h⟩ => by cases h with
    | letT h => exact Or.inl (Or.inl ⟨_, h⟩)
    | letV h => exact Or.inl (Or.inr ⟨_, h⟩)
    | letB h => exact Or.inr ⟨_, h⟩,
   fun h => h.elim (fun h => h.elim (fun ⟨_, h⟩ => ⟨_, .letT h⟩) (fun ⟨_, h⟩ => ⟨_, .letV h⟩))
     (fun ⟨_, h⟩ => ⟨_, .letB h⟩)⟩

theorem occurs_mdata {e : Expr} : Occurs B (.mdata e) ↔ Occurs B e :=
  ⟨fun ⟨_, h⟩ => by cases h with | md h => exact ⟨_, h⟩, fun ⟨_, h⟩ => ⟨_, .md h⟩⟩

theorem occurs_proj {s : Name} {i : Nat} {e : Expr} : Occurs B (.proj s i e) ↔ Occurs B e :=
  ⟨fun ⟨_, h⟩ => by cases h with | pj h => exact ⟨_, h⟩, fun ⟨_, h⟩ => ⟨_, .pj h⟩⟩

theorem not_occurs_atom {e : Expr} (h : ∀ p, ¬ OccAt B e p) : ¬ Occurs B e := fun ⟨p, hp⟩ => h p hp

/-- `has_ind_occ` is exactly the occurrence relation. -/
theorem hasIndOcc_iff (B : Block) : ∀ t : Expr, hasIndOcc B t = true ↔ Occurs B t
  | .const n ls => by
      rw [occurs_const]; exact List.contains_iff_mem
  | .app f a => by
      rw [occurs_app, ← hasIndOcc_iff B f, ← hasIndOcc_iff B a]
      simp only [hasIndOcc, anyConst, Bool.or_eq_true]
  | .pi A b => by
      rw [occurs_pi, ← hasIndOcc_iff B A, ← hasIndOcc_iff B b]
      simp only [hasIndOcc, anyConst, Bool.or_eq_true]
  | .lam A b => by
      rw [occurs_lam, ← hasIndOcc_iff B A, ← hasIndOcc_iff B b]
      simp only [hasIndOcc, anyConst, Bool.or_eq_true]
  | .letE t v b => by
      rw [occurs_letE, ← hasIndOcc_iff B t, ← hasIndOcc_iff B v, ← hasIndOcc_iff B b]
      simp only [hasIndOcc, anyConst, Bool.or_eq_true]
  | .mdata e => by
      rw [occurs_mdata, ← hasIndOcc_iff B e]; rfl
  | .proj s i e => by
      rw [occurs_proj, ← hasIndOcc_iff B e]; rfl
  | .bvar _ => ⟨fun h => by simp [hasIndOcc, anyConst] at h, fun ⟨_, h⟩ => by cases h⟩
  | .fvar _ => ⟨fun h => by simp [hasIndOcc, anyConst] at h, fun ⟨_, h⟩ => by cases h⟩
  | .sort _ => ⟨fun h => by simp [hasIndOcc, anyConst] at h, fun ⟨_, h⟩ => by cases h⟩
  | .lit _ => ⟨fun h => by simp [hasIndOcc, anyConst] at h, fun ⟨_, h⟩ => by cases h⟩

theorem hasIndOcc_false_iff (B : Block) (t : Expr) : hasIndOcc B t = false ↔ ¬ Occurs B t := by
  rw [← hasIndOcc_iff]; cases hasIndOcc B t <;> simp

theorem isFVarId_iff {x : Nat} : ∀ {e : Expr}, isFVarId x e = true ↔ e = .fvar x
  | .fvar y => by simp [isFVarId]
  | .bvar _ | .sort _ | .const _ _ | .app _ _ | .lam _ _ | .pi _ _ | .letE _ _ _ | .lit _
  | .mdata _ | .proj _ _ _ => by simp [isFVarId]

theorem isConstAt_iff {n : Name} {ls : List Level} : ∀ {e : Expr}, isConstAt n ls e = true ↔ e = .const n ls
  | .const m ms => by simp [isConstAt]
  | .bvar _ | .fvar _ | .sort _ | .app _ _ | .lam _ _ | .pi _ _ | .letE _ _ _ | .lit _
  | .mdata _ | .proj _ _ _ => by simp [isConstAt]

/-- The argument list starts with the parameters' free variables. -/
theorem paramsOk_iff : ∀ (ps : List Local) (as : List Expr),
    paramsOk ps as = true ↔ ∃ rest, as = ps.map (fun p => Expr.fvar p.id) ++ rest
  | [], as => ⟨fun _ => ⟨as, rfl⟩, fun _ => rfl⟩
  | _ :: _, [] => ⟨fun h => by simp [paramsOk] at h, fun ⟨_, h⟩ => by simp at h⟩
  | p :: ps, a :: as => by
      simp only [paramsOk, Bool.and_eq_true, isFVarId_iff, paramsOk_iff ps as, List.map_cons,
        List.cons_append, List.cons.injEq]
      constructor
      · rintro ⟨h1, rest, h2⟩; exact ⟨rest, h1, h2⟩
      · rintro ⟨rest, h1, h2⟩; exact ⟨h1, rest, h2⟩

theorem getAppFn_mkAppN_const (n : Name) (ls : List Level) (as : List Expr) :
    getAppFn (mkAppN (.const n ls) as) = .const n ls := getAppFn_mkAppN _ _

theorem getAppArgs_mkAppN_const (n : Name) (ls : List Level) (as : List Expr) :
    getAppArgs (mkAppN (.const n ls) as) = as := by
  rw [getAppArgs_mkAppN]; rfl

/-- `is_valid_ind_app(t, i)` decides `ValidIndAppAt`. -/
theorem validIndAppAt_iff (B : Block) (t : Expr) (i : Nat) :
    validIndAppAt B t i = true ↔ ValidIndAppAt B t i := by
  unfold validIndAppAt ValidIndAppAt
  constructor
  · intro h
    split at h
    · next n ni hn hni =>
      simp only [Bool.and_eq_true, beq_iff_eq, isConstAt_iff, List.all_eq_true, Bool.not_eq_true',
        hasIndOcc_false_iff] at h
      obtain ⟨⟨⟨hf, hl⟩, hp⟩, hi⟩ := h
      obtain ⟨rest, hr⟩ := (paramsOk_iff _ _).1 hp
      have hdrop : (getAppArgs t).drop B.params.length = rest := by
        rw [hr, ← DeBruijn.len_map (fun p => Expr.fvar p.id) B.params, DeBruijn.drop_left]
      refine ⟨n, ni, rest, hn, hni, ?_, ?_, fun a ha => hi a (hdrop ▸ ha)⟩
      · rw [hr, DeBruijn.len_append, DeBruijn.len_map] at hl
        exact Nat.add_left_cancel hl
      · rw [← mkAppN_getApp t, hf, hr]
    · exact absurd h (by simp)
  · rintro ⟨n, ni, idx, hn, hni, hlen, rfl, hidx⟩
    rw [hn, hni]
    simp only [getAppFn_mkAppN_const, getAppArgs_mkAppN_const, Bool.and_eq_true, beq_iff_eq,
      List.all_eq_true, Bool.not_eq_true', hasIndOcc_false_iff]
    refine ⟨⟨⟨isConstAt_iff.2 rfl, ?_⟩, (paramsOk_iff _ _).2 ⟨idx, rfl⟩⟩, ?_⟩
    · rw [DeBruijn.len_append, DeBruijn.len_map, hlen]
    · intro a ha
      rw [← DeBruijn.len_map (fun p => Expr.fvar p.id) B.params, DeBruijn.drop_left] at ha
      exact hidx a ha

theorem findIdx_sound {p : Nat → Bool} : ∀ {i k j : Nat}, findIdx p i k = some j → p j = true
  | _, 0, _, h => by simp [findIdx] at h
  | i, k + 1, j, h => by
      unfold findIdx at h
      split at h
      · next hp => cases h; exact hp
      · exact findIdx_sound h

theorem findIdx_complete {p : Nat → Bool} {j : Nat} (hj : p j = true) :
    ∀ {i k : Nat}, i ≤ j → j < i + k → ∃ r, findIdx p i k = some r
  | _, 0, hi, hk => absurd (Nat.lt_of_lt_of_le hk (Nat.le_of_eq (Nat.add_zero _))) (Nat.not_lt_of_le hi)
  | i, k + 1, hi, hk => by
      unfold findIdx
      split
      · exact ⟨i, rfl⟩
      · next hp =>
        rcases Nat.eq_or_lt_of_le hi with h | h
        · subst h; exact absurd hj hp
        · exact findIdx_complete hj h (by rw [Nat.add_right_comm, Nat.add_assoc]; exact hk)

theorem lt_of_lget {α : Type} : ∀ {l : List α} {i : Nat} {a : α}, lget l i = some a → i < l.length
  | [], _, _, h => nomatch h
  | _ :: _, 0, _, _ => Nat.succ_pos _
  | _ :: l, _ + 1, _, h => Nat.succ_lt_succ (lt_of_lget (l := l) h)

theorem mem_of_lget {α : Type} : ∀ {l : List α} {i : Nat} {a : α}, lget l i = some a → a ∈ l
  | [], _, _, h => nomatch h
  | _ :: _, 0, _, h => by cases h; exact List.mem_cons_self
  | _ :: l, i + 1, _, h => List.mem_cons_of_mem _ (mem_of_lget (l := l) h)

/-- `is_valid_ind_app(t)` finds a type exactly when `t` is a valid application of one. -/
theorem validIndApp_some_iff (B : Block) (t : Expr) :
    (∃ i, validIndApp B t = some i) ↔ ∃ i, ValidIndAppAt B t i := by
  constructor
  · rintro ⟨i, h⟩; exact ⟨i, (validIndAppAt_iff B t i).1 (findIdx_sound h)⟩
  · rintro ⟨i, h⟩
    obtain ⟨n, _, _, hn, _⟩ := id h
    exact findIdx_complete ((validIndAppAt_iff B t i).2 h) (Nat.zero_le _)
      (by rw [Nat.zero_add]; exact lt_of_lget hn)

theorem validIndApp_sound {B : Block} {t : Expr} {i : Nat} (h : validIndApp B t = some i) :
    ValidIndAppAt B t i := (validIndAppAt_iff B t i).1 (findIdx_sound h)

theorem mkAppN_const_ne_pi (n : Name) (ls : List Level) (as : List Expr) (A b : Expr) :
    mkAppN (.const n ls) as ≠ .pi A b := fun h => by
  have := getAppFn_mkAppN_const n ls as
  rw [h] at this; cases this

theorem valid_occurs {B : Block} {t : Expr} {i : Nat} (h : ValidIndAppAt B t i) : Occurs B t := by
  obtain ⟨n, _, idx, hn, _, _, rfl, _⟩ := h
  have hmem : n ∈ B.names := mem_of_lget hn
  suffices ∀ (f : Expr) (as : List Expr), Occurs B f → Occurs B (mkAppN f as) from
    this _ _ (occurs_const.2 hmem)
  intro f as
  induction as generalizing f with
  | nil => exact id
  | cons a as ih => exact fun hf => ih _ (occurs_app.2 (Or.inl hf))


/-! ## (a) `check_positivity` decides strict positivity -/

theorem ite_t {α : Type} {c : Prop} [Decidable c] {a b : α} (h : c) : (if c then a else b) = a := by
  simp [h]

theorem ite_f {α : Type} {c : Prop} [Decidable c] {a b : α} (h : ¬ c) : (if c then a else b) = b := by
  simp [h]

theorem checkPos_mono (O : Oracles) (B : Block) :
    ∀ {n m : Nat} {Γ : Ctx} {t : Expr}, n ≤ m → checkPos O B n Γ t = .ok () → checkPos O B m Γ t = .ok ()
  | 0, _, _, _, _, h => by simp [checkPos] at h
  | _ + 1, 0, _, _, hnm, _ => absurd hnm (Nat.not_succ_le_zero _)
  | n + 1, m + 1, Γ, t, hnm, h => by
      unfold checkPos at h ⊢
      cases hr : O.whnf Γ t with
      | none => rw [hr] at h; cases h
      | some r =>
        rw [hr] at h
        simp only at h ⊢
        by_cases hn : hasIndOcc B r = false
        · rw [ite_t hn]
        · rw [ite_f hn] at h ⊢
          cases r with
          | pi d b =>
            simp only at h ⊢
            by_cases hd : hasIndOcc B d = true
            · rw [ite_t hd] at h; cases h
            · rw [ite_f hd] at h ⊢; exact checkPos_mono O B (Nat.le_of_succ_le_succ hnm) h
          | _ => exact h

/-- `check_positivity` accepts exactly the strictly positive field types. -/
theorem checkPos_iff (O : Oracles) (B : Block) (Γ : Ctx) (t : Expr) :
    (∃ n, checkPos O B n Γ t = .ok ()) ↔ StrictlyPositive O B Γ t := by
  constructor
  · rintro ⟨n, h⟩
    induction n generalizing Γ t with
    | zero => simp [checkPos] at h
    | succ n ih =>
      unfold checkPos at h
      cases hr : O.whnf Γ t with
      | none => rw [hr] at h; cases h
      | some r =>
        rw [hr] at h
        simp only at h
        by_cases hn : hasIndOcc B r = false
        · exact .noOcc hr ((hasIndOcc_false_iff B r).1 hn)
        · rw [ite_f hn] at h
          have hval : ∀ (r : Expr), (∀ d b, r ≠ .pi d b) → O.whnf Γ t = some r →
              (match validIndApp B r with
                | some _ => (Except.ok () : Except Err Unit)
                | none => .error .nonValid) = .ok () → StrictlyPositive O B Γ t := by
            intro r _ hr h
            cases hv : validIndApp B r with
            | none => rw [hv] at h; cases h
            | some i => exact .ind hr (validIndApp_sound hv)
          cases r with
          | pi d b =>
            simp only at h
            by_cases hd : hasIndOcc B d = true
            · rw [ite_t hd] at h; cases h
            · rw [ite_f hd] at h
              exact .pi hr ((hasIndOcc_false_iff B d).1 (Bool.eq_false_iff.2 hd)) (ih _ _ h)
          | _ => exact hval _ (fun _ _ h => Expr.noConfusion h) hr h
  · intro h
    induction h with
    | noOcc hr hn =>
      exact ⟨1, by
        unfold checkPos; rw [hr]; simp only
        rw [ite_t ((hasIndOcc_false_iff B _).2 hn)]⟩
    | @pi Γ t A b hr hA _ ih =>
      obtain ⟨n, hn⟩ := ih
      refine ⟨n + 1, ?_⟩
      unfold checkPos; rw [hr]; simp only
      by_cases h0 : hasIndOcc B (.pi A b) = false
      · rw [ite_t h0]
      · rw [ite_f h0]
        rw [ite_f (by rw [(hasIndOcc_false_iff B A).2 hA]; exact Bool.false_ne_true)]
        exact hn
    | @ind Γ t r i hr hv =>
      refine ⟨1, ?_⟩
      unfold checkPos; rw [hr]; simp only
      by_cases h0 : hasIndOcc B r = false
      · rw [ite_t h0]
      · rw [ite_f h0]
        obtain ⟨j, hj⟩ := (validIndApp_some_iff B r).2 ⟨i, hv⟩
        obtain ⟨n, ni, idx, _, _, _, he, _⟩ := id hv
        subst he
        generalize hm : mkAppN (.const n B.levels) (B.params.map (fun p => Expr.fvar p.id) ++ idx) = m
        rw [hm] at hj
        cases m with
        | pi d b => exact absurd hm (mkAppN_const_ne_pi _ _ _ _ _)
        | _ => (try dsimp only); rw [hj]

/-! ## (a) Without reduction: strict positivity is a property of positions

`checkPos_stable_iff`: when `whnf` returns its argument, `check_positivity` accepts exactly the
terms in which every occurrence of a block type lies on a path of Pi codomains followed by
application functions, at the head of a valid application. The C++ inspects freshly opened
bodies; the statement is about the original term. The bridge is that opening a body with a
fresh free variable moves no occurrence and changes no parameter test (`occAt_subst`,
`validIndAppAt_subst`). -/

/-- Paths that stay in Pi codomains and then in application functions. -/
def PositivePath (k m : Nat) : List Dir := List.replicate k .cod ++ List.replicate m .fn

/-- The `k`-th Pi codomain of `t`. -/
def codAt : Nat → Expr → Option Expr
  | 0, e => some e
  | k + 1, .pi _ b => codAt k b
  | _ + 1, _ => none

/-- Every occurrence of a block type in `t` is the head of a valid application reached through
Pi codomains only. -/
def PositivePositions (B : Block) (t : Expr) : Prop :=
  ∀ p, OccAt B t p → ∃ k m e i, p = PositivePath k m ∧ codAt k t = some e ∧ ValidIndAppAt B e i

/-- The number of leading Pi binders. -/
def piDepth : Expr → Nat
  | .pi _ b => piDepth b + 1
  | _ => 0

/-- A substitution sending every bound variable to a bound variable or to a free variable that is
not a parameter: what opening a body with a fresh local is. -/
def GoodSubst (B : Block) (σ : Nat → Expr) : Prop :=
  ∀ i, (∃ j, σ i = .bvar j) ∨ (∃ y, σ i = .fvar y ∧ ∀ p ∈ B.params, y ≠ p.id)

theorem goodSubst_up {B : Block} {σ : Nat → Expr} (h : GoodSubst B σ) : GoodSubst B (up σ)
  | 0 => Or.inl ⟨0, rfl⟩
  | i + 1 => by
      rcases h i with ⟨j, hj⟩ | ⟨y, hy, hp⟩
      · exact Or.inl ⟨j + 1, by simp only [up, hj]; rfl⟩
      · exact Or.inr ⟨y, by simp only [up, hy]; rfl, hp⟩

theorem goodSubst_upN {B : Block} {σ : Nat → Expr} (h : GoodSubst B σ) : ∀ k, GoodSubst B (DeBruijn.upN k σ)
  | 0 => h
  | k + 1 => goodSubst_up (goodSubst_upN h k)

theorem goodSubst_inst {B : Block} {x : Nat} (hx : ∀ p ∈ B.params, x ≠ p.id) :
    GoodSubst B (scons [.fvar x] .bvar)
  | 0 => Or.inr ⟨x, rfl, hx⟩
  | i + 1 => Or.inl ⟨i, rfl⟩

theorem occAt_subst {B : Block} : ∀ (e : Expr) {σ : Nat → Expr}, GoodSubst B σ →
    ∀ p, OccAt B (subst σ e) p ↔ OccAt B e p
  | .bvar i, σ, hσ, p => by
      simp only [subst]
      rcases hσ i with ⟨j, hj⟩ | ⟨y, hy, _⟩
      · rw [hj]; exact ⟨fun h => (nomatch h), fun h => (nomatch h)⟩
      · rw [hy]; exact ⟨fun h => (nomatch h), fun h => (nomatch h)⟩
  | .fvar _, _, _, _ | .sort _, _, _, _ | .const _ _, _, _, _ | .lit _, _, _, _ => Iff.rfl
  | .app f a, σ, hσ, p => by
      simp only [subst]
      constructor
      · intro h; cases h with
        | fn h => exact .fn ((occAt_subst f hσ _).1 h)
        | arg h => exact .arg ((occAt_subst a hσ _).1 h)
      · intro h; cases h with
        | fn h => exact .fn ((occAt_subst f hσ _).2 h)
        | arg h => exact .arg ((occAt_subst a hσ _).2 h)
  | .pi A b, σ, hσ, p => by
      simp only [subst]
      constructor
      · intro h; cases h with
        | dom h => exact .dom ((occAt_subst A hσ _).1 h)
        | cod h => exact .cod ((occAt_subst b (goodSubst_up hσ) _).1 h)
      · intro h; cases h with
        | dom h => exact .dom ((occAt_subst A hσ _).2 h)
        | cod h => exact .cod ((occAt_subst b (goodSubst_up hσ) _).2 h)
  | .lam A b, σ, hσ, p => by
      simp only [subst]
      constructor
      · intro h; cases h with
        | lamT h => exact .lamT ((occAt_subst A hσ _).1 h)
        | lamB h => exact .lamB ((occAt_subst b (goodSubst_up hσ) _).1 h)
      · intro h; cases h with
        | lamT h => exact .lamT ((occAt_subst A hσ _).2 h)
        | lamB h => exact .lamB ((occAt_subst b (goodSubst_up hσ) _).2 h)
  | .letE t v b, σ, hσ, p => by
      simp only [subst]
      constructor
      · intro h; cases h with
        | letT h => exact .letT ((occAt_subst t hσ _).1 h)
        | letV h => exact .letV ((occAt_subst v hσ _).1 h)
        | letB h => exact .letB ((occAt_subst b (goodSubst_up hσ) _).1 h)
      · intro h; cases h with
        | letT h => exact .letT ((occAt_subst t hσ _).2 h)
        | letV h => exact .letV ((occAt_subst v hσ _).2 h)
        | letB h => exact .letB ((occAt_subst b (goodSubst_up hσ) _).2 h)
  | .mdata e, σ, hσ, p => by
      simp only [subst]
      constructor
      · intro h; cases h with | md h => exact .md ((occAt_subst e hσ _).1 h)
      · intro h; cases h with | md h => exact .md ((occAt_subst e hσ _).2 h)
  | .proj s i e, σ, hσ, p => by
      simp only [subst]
      constructor
      · intro h; cases h with | pj h => exact .pj ((occAt_subst e hσ _).1 h)
      · intro h; cases h with | pj h => exact .pj ((occAt_subst e hσ _).2 h)

theorem hasIndOcc_subst {B : Block} {σ : Nat → Expr} (hσ : GoodSubst B σ) (e : Expr) :
    hasIndOcc B (subst σ e) = hasIndOcc B e := by
  apply Bool.eq_iff_iff.2
  rw [hasIndOcc_iff, hasIndOcc_iff]
  exact ⟨fun ⟨p, h⟩ => ⟨p, (occAt_subst e hσ p).1 h⟩, fun ⟨p, h⟩ => ⟨p, (occAt_subst e hσ p).2 h⟩⟩

theorem getApp_subst {B : Block} : ∀ (e : Expr) {σ : Nat → Expr}, GoodSubst B σ →
    getAppFn (subst σ e) = subst σ (getAppFn e) ∧ getAppArgs (subst σ e) = (getAppArgs e).map (subst σ)
  | .app f a, σ, hσ => by
      obtain ⟨h1, h2⟩ := getApp_subst f hσ
      simp only [subst, getAppFn, getAppArgs, h1, h2, List.map_append, List.map_cons, List.map_nil,
        true_and]
  | .bvar i, σ, hσ => by
      rcases hσ i with ⟨j, hj⟩ | ⟨y, hy, _⟩
      · simp [subst, getAppFn, getAppArgs, hj]
      · simp [subst, getAppFn, getAppArgs, hy]
  | .fvar _, _, _ | .sort _, _, _ | .const _ _, _, _ | .lit _, _, _ | .lam _ _, _, _
  | .pi _ _, _, _ | .letE _ _ _, _, _ | .mdata _, _, _ | .proj _ _ _, _, _ => ⟨rfl, rfl⟩

theorem isConstAt_subst {B : Block} {σ : Nat → Expr} (hσ : GoodSubst B σ) (n : Name) (ls : List Level) :
    ∀ e : Expr, isConstAt n ls (subst σ e) = isConstAt n ls e
  | .bvar i => by
      simp only [subst]
      rcases hσ i with ⟨j, hj⟩ | ⟨y, hy, _⟩
      · rw [hj]; rfl
      · rw [hy]; rfl
  | .fvar _ | .sort _ | .const _ _ | .lit _ | .app _ _ | .lam _ _ | .pi _ _ | .letE _ _ _
  | .mdata _ | .proj _ _ _ => rfl

theorem isFVarId_subst {B : Block} {σ : Nat → Expr} (hσ : GoodSubst B σ) {x : Nat}
    (hx : ∃ p ∈ B.params, p.id = x) : ∀ e : Expr, isFVarId x (subst σ e) = isFVarId x e
  | .bvar i => by
      simp only [subst]
      rcases hσ i with ⟨j, hj⟩ | ⟨y, hy, hp⟩
      · rw [hj]; rfl
      · rw [hy]
        obtain ⟨p, hp', rfl⟩ := hx
        simp only [isFVarId, beq_eq_false_iff_ne.2 (hp p hp')]
  | .fvar _ | .sort _ | .const _ _ | .lit _ | .app _ _ | .lam _ _ | .pi _ _ | .letE _ _ _
  | .mdata _ | .proj _ _ _ => rfl

theorem paramsOk_subst {B : Block} {σ : Nat → Expr} (hσ : GoodSubst B σ) :
    ∀ (ps : List Local), (∀ p ∈ ps, p ∈ B.params) → ∀ (as : List Expr),
      paramsOk ps (as.map (subst σ)) = paramsOk ps as
  | [], _, _ => rfl
  | _ :: _, _, [] => rfl
  | p :: ps, hps, a :: as => by
      simp only [List.map_cons, paramsOk]
      rw [isFVarId_subst hσ ⟨p, hps p (List.mem_cons_self), rfl⟩,
        paramsOk_subst hσ ps (fun q hq => hps q (List.mem_cons_of_mem _ hq)) as]

theorem drop_map' {α β : Type} (f : α → β) : ∀ (n : Nat) (l : List α), (l.map f).drop n = (l.drop n).map f
  | 0, _ => rfl
  | _ + 1, [] => rfl
  | n + 1, _ :: l => drop_map' f n l

theorem len_map' {α β : Type} (f : α → β) (l : List α) : (l.map f).length = l.length := DeBruijn.len_map f l

/-- Opening with a good substitution changes no `is_valid_ind_app` answer. -/
theorem validIndAppAt_subst {B : Block} {σ : Nat → Expr} (hσ : GoodSubst B σ) (e : Expr) (i : Nat) :
    validIndAppAt B (subst σ e) i = validIndAppAt B e i := by
  obtain ⟨h1, h2⟩ := getApp_subst e hσ
  unfold validIndAppAt
  rw [h1, h2]
  split
  · rw [isConstAt_subst hσ, len_map', paramsOk_subst hσ B.params (fun _ h => h), drop_map',
      List.all_map]
    congr 1
    apply congrArg
    funext a
    simp only [Function.comp_apply, hasIndOcc_subst hσ]
  · rfl

theorem validAt_subst {B : Block} {σ : Nat → Expr} (hσ : GoodSubst B σ) (e : Expr) (i : Nat) :
    ValidIndAppAt B (subst σ e) i ↔ ValidIndAppAt B e i := by
  rw [← validIndAppAt_iff, ← validIndAppAt_iff, validIndAppAt_subst hσ]

theorem codAt_subst {B : Block} : ∀ (k : Nat) (e : Expr) {σ : Nat → Expr}, GoodSubst B σ →
    codAt k (subst σ e) = (codAt k e).map (subst (DeBruijn.upN k σ))
  | 0, _, _, _ => rfl
  | k + 1, .pi A b, σ, hσ => by
      simp only [subst, codAt]
      rw [codAt_subst k b (goodSubst_up hσ), DeBruijn.upN_up]
  | _ + 1, .bvar i, σ, hσ => by
      simp only [subst]
      rcases hσ i with ⟨j, hj⟩ | ⟨y, hy, _⟩
      · rw [hj]; rfl
      · rw [hy]; rfl
  | _ + 1, .fvar _, _, _ | _ + 1, .sort _, _, _ | _ + 1, .const _ _, _, _ | _ + 1, .lit _, _, _
  | _ + 1, .app _ _, _, _ | _ + 1, .lam _ _, _, _ | _ + 1, .letE _ _ _, _, _
  | _ + 1, .mdata _, _, _ | _ + 1, .proj _ _ _, _, _ => rfl

theorem positivePositions_subst {B : Block} {σ : Nat → Expr} (hσ : GoodSubst B σ) (e : Expr) :
    PositivePositions B (subst σ e) ↔ PositivePositions B e := by
  constructor
  · intro h p hp
    obtain ⟨k, m, e', i, hpk, hk, hv⟩ := h p ((occAt_subst e hσ p).2 hp)
    rw [codAt_subst k e hσ] at hk
    cases hc : codAt k e with
    | none => rw [hc] at hk; cases hk
    | some r =>
      rw [hc] at hk; cases hk
      exact ⟨k, m, r, i, hpk, hc, (validAt_subst (goodSubst_upN hσ k) r i).1 hv⟩
  · intro h p hp
    obtain ⟨k, m, r, i, hpk, hk, hv⟩ := h p ((occAt_subst e hσ p).1 hp)
    exact ⟨k, m, _, i, hpk, by rw [codAt_subst k e hσ, hk]; rfl,
      (validAt_subst (goodSubst_upN hσ k) r i).2 hv⟩

theorem piDepth_subst {B : Block} : ∀ (e : Expr) {σ : Nat → Expr}, GoodSubst B σ →
    piDepth (subst σ e) = piDepth e
  | .pi A b, σ, hσ => by simp only [subst, piDepth, piDepth_subst b (goodSubst_up hσ)]
  | .bvar i, σ, hσ => by
      simp only [subst]
      rcases hσ i with ⟨j, hj⟩ | ⟨y, hy, _⟩
      · rw [hj]; rfl
      · rw [hy]; rfl
  | .fvar _, _, _ | .sort _, _, _ | .const _ _, _, _ | .lit _, _, _ | .app _ _, _, _
  | .lam _ _, _, _ | .letE _ _ _, _, _ | .mdata _, _, _ | .proj _ _ _, _, _ => rfl

theorem replicate_snoc {α : Type} (x : α) (l : List α) :
    ∀ n, List.replicate n x ++ x :: l = List.replicate (n + 1) x ++ l
  | 0 => rfl
  | n + 1 => by
      simp only [List.replicate_succ, List.cons_append]
      rw [replicate_snoc x l n]; rfl

/-- In an application whose arguments mention no block type, every occurrence is in the head. -/
theorem occAt_mkAppN {B : Block} : ∀ (args : List Expr) (f : Expr) (p : List Dir),
    (∀ a ∈ args, ¬ Occurs B a) → OccAt B (mkAppN f args) p →
      ∃ q, p = List.replicate args.length .fn ++ q ∧ OccAt B f q
  | [], f, p, _, h => ⟨p, rfl, h⟩
  | a :: as, f, p, ha, h => by
      obtain ⟨q, hq, hf⟩ := occAt_mkAppN as (.app f a) p (fun b hb => ha b (List.mem_cons_of_mem _ hb)) h
      cases hf with
      | fn hf => exact ⟨_, by rw [hq, replicate_snoc]; rfl, hf⟩
      | arg hf => exact absurd ⟨_, hf⟩ (ha a List.mem_cons_self)

theorem fvar_not_occurs {B : Block} (x : Nat) : ¬ Occurs B (.fvar x) := fun ⟨_, h⟩ => by cases h

theorem valid_occAt {B : Block} {t : Expr} {i : Nat} (hv : ValidIndAppAt B t i) {p : List Dir}
    (hp : OccAt B t p) : ∃ m, p = List.replicate m .fn := by
  obtain ⟨n, ni, idx, _, _, _, rfl, hidx⟩ := hv
  have hargs : ∀ a ∈ B.params.map (fun p => Expr.fvar p.id) ++ idx, ¬ Occurs B a := by
    intro a ha
    rcases List.mem_append.1 ha with ha | ha
    · obtain ⟨q, _, rfl⟩ := List.mem_map.1 ha
      exact fvar_not_occurs _
    · exact hidx a ha
  obtain ⟨q, hq, hc⟩ := occAt_mkAppN _ _ p hargs hp
  cases hc
  exact ⟨_, by rw [hq, List.append_nil]⟩

theorem positivePositions_of_noOcc {B : Block} {t : Expr} (h : ¬ Occurs B t) : PositivePositions B t :=
  fun p hp => absurd ⟨p, hp⟩ h

theorem dom_not_positive (q : List Dir) : ∀ k m, Dir.dom :: q ≠ PositivePath k m
  | 0, 0, h => by cases h
  | 0, _ + 1, h => by cases h
  | _ + 1, _, h => by cases h

theorem positivePositions_pi {B : Block} {A b : Expr} (hA : ¬ Occurs B A) :
    PositivePositions B (.pi A b) ↔ PositivePositions B b := by
  constructor
  · intro h p hp
    obtain ⟨k, m, e, i, hpk, hk, hv⟩ := h _ (.cod hp)
    cases k with
    | zero =>
      cases m with
      | zero => cases hpk
      | succ m => cases hpk
    | succ k =>
      simp only [PositivePath, List.replicate_succ, List.cons_append, List.cons.injEq] at hpk
      exact ⟨k, m, e, i, hpk.2, hk, hv⟩
  · intro h p hp
    cases hp with
    | dom hp => exact absurd ⟨_, hp⟩ hA
    | cod hp =>
      obtain ⟨k, m, e, i, hpk, hk, hv⟩ := h _ hp
      exact ⟨k + 1, m, e, i, by rw [hpk]; rfl, hk, hv⟩

theorem codAt_nonPi {e : Expr} (he : isPi e = false) : ∀ k, (k ≠ 0) → codAt k e = none
  | 0, h => absurd rfl h
  | _ + 1, _ => by cases e <;> first | rfl | simp [isPi] at he

theorem positivePositions_nonPi {B : Block} {t : Expr} (ht : isPi t = false) (ho : Occurs B t) :
    PositivePositions B t ↔ ∃ i, ValidIndAppAt B t i := by
  constructor
  · intro h
    obtain ⟨p, hp⟩ := ho
    obtain ⟨k, m, e, i, _, hk, hv⟩ := h p hp
    cases k with
    | zero => cases hk; exact ⟨i, hv⟩
    | succ k => rw [codAt_nonPi ht (k + 1) (Nat.succ_ne_zero k)] at hk; cases hk
  · rintro ⟨i, hv⟩ p hp
    obtain ⟨m, rfl⟩ := valid_occAt hv hp
    exact ⟨0, m, t, i, rfl, rfl, hv⟩

theorem bool_true_of_ne_false {b : Bool} (h : ¬ b = false) : b = true := by
  cases b
  · exact absurd rfl h
  · rfl

theorem checkPos_stable_fuel (O : Oracles) (B : Block) (hW : ∀ Γ e, O.whnf Γ e = some e)
    (hF : ∀ Γ, ∀ p ∈ B.params, O.fresh Γ ≠ p.id) :
    ∀ (n : Nat) (Γ : Ctx) (t : Expr), piDepth t < n →
      (checkPos O B n Γ t = .ok () ↔ PositivePositions B t)
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, Γ, t, hd => by
      unfold checkPos
      rw [hW]
      simp only
      by_cases hn : hasIndOcc B t = false
      · rw [ite_t hn]
        exact ⟨fun _ => positivePositions_of_noOcc ((hasIndOcc_false_iff B t).1 hn), fun _ => rfl⟩
      · rw [ite_f hn]
        have ho : Occurs B t := (hasIndOcc_iff B t).1 (bool_true_of_ne_false hn)
        cases t with
        | pi A b =>
          simp only
          by_cases hA : hasIndOcc B A = true
          · rw [ite_t hA]
            refine ⟨fun h => (nomatch h), fun h => ?_⟩
            obtain ⟨q, hq⟩ := (hasIndOcc_iff B A).1 hA
            obtain ⟨k, m, _, _, hpk, _⟩ := h _ (.dom hq)
            exact absurd hpk (dom_not_positive q k m)
          · rw [ite_f hA]
            have hA' : ¬ Occurs B A := (hasIndOcc_false_iff B A).1 (Bool.eq_false_iff.2 hA)
            have hσ := goodSubst_inst (B := B) (hF Γ)
            rw [positivePositions_pi hA', checkPos_stable_fuel O B hW hF n _ _
              (by rw [instantiate_zero, piDepth_subst b hσ]; exact Nat.lt_of_succ_lt_succ hd),
              instantiate_zero, positivePositions_subst hσ]
        | _ =>
          (try dsimp only)
          refine Iff.trans ?_ (positivePositions_nonPi rfl ho).symm
          rw [← validIndApp_some_iff]
          cases hv : validIndApp B _ with
          | none => exact ⟨fun h => (nomatch h), fun ⟨_, h⟩ => (nomatch h)⟩
          | some i => exact ⟨fun _ => ⟨i, rfl⟩, fun _ => rfl⟩

/-- Without reduction, `check_positivity` accepts exactly the terms whose every occurrence of a
block type is in strictly positive position: reached through Pi codomains only, at the head of a
valid application. The fresh variables must not be parameters. -/
theorem checkPos_stable_iff (O : Oracles) (B : Block) (hW : ∀ Γ e, O.whnf Γ e = some e)
    (hF : ∀ Γ, ∀ p ∈ B.params, O.fresh Γ ≠ p.id) (Γ : Ctx) (t : Expr) :
    (∃ n, checkPos O B n Γ t = .ok ()) ↔ PositivePositions B t := by
  constructor
  · rintro ⟨n, h⟩
    have h' := checkPos_mono O B (Nat.le_max_left n (piDepth t + 1)) h
    exact (checkPos_stable_fuel O B hW hF _ Γ t
      (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_max_right _ _))).1 h'
  · intro h
    exact ⟨_, (checkPos_stable_fuel O B hW hF (piDepth t + 1) Γ t (Nat.lt_succ_self _)).2 h⟩

/-! ## `is_rec_argument` -/

/-- `t` reaches `e` by `whnf` and opening Pis with fresh locals, and `e` is not a Pi. -/
inductive WhnfEnd (O : Oracles) : Ctx → Expr → Ctx → Expr → Prop where
  | pi {Γ Γ' : Ctx} {t A b e : Expr} : O.whnf Γ t = some (.pi A b) →
      WhnfEnd O (⟨O.fresh Γ, O.annot A⟩ :: Γ) (instantiate b 0 [.fvar (O.fresh Γ)]) Γ' e →
      WhnfEnd O Γ t Γ' e
  | stop {Γ : Ctx} {t e : Expr} : O.whnf Γ t = some e → isPi e = false → WhnfEnd O Γ t Γ e

theorem nodup_lget_inj {α : Type} : ∀ {l : List α} {i j : Nat} {a : α}, l.Nodup →
    lget l i = some a → lget l j = some a → i = j
  | [], _, _, _, _, h, _ => nomatch h
  | _ :: _, 0, 0, _, _, _, _ => rfl
  | x :: l, 0, j + 1, a, hn, hi, hj => by
      cases hi
      exact absurd (mem_of_lget (l := l) hj) (List.nodup_cons.1 hn).1
  | x :: l, i + 1, 0, a, hn, hi, hj => by
      cases hj
      exact absurd (mem_of_lget (l := l) hi) (List.nodup_cons.1 hn).1
  | _ :: l, i + 1, j + 1, a, hn, hi, hj => by
      rw [nodup_lget_inj (l := l) (List.nodup_cons.1 hn).2 hi hj]

/-- With distinct type names, a term is a valid application of at most one type. -/
theorem validIndAppAt_unique {B : Block} (hn : B.names.Nodup) {t : Expr} {i j : Nat}
    (hi : ValidIndAppAt B t i) (hj : ValidIndAppAt B t j) : i = j := by
  obtain ⟨n, _, _, hni, _, _, rfl, _⟩ := hi
  obtain ⟨n', _, _, hnj, _, _, he, _⟩ := hj
  have := congrArg getAppFn he
  rw [getAppFn_mkAppN_const, getAppFn_mkAppN_const] at this
  cases this
  exact nodup_lget_inj hn hni hnj

/-- `is_rec_argument` opens the `whnf` telescope and answers the type of which its end is a valid
application, or none if there is none. -/
theorem isRecArg_sound (O : Oracles) (B : Block) :
    ∀ {n : Nat} {Γ : Ctx} {t : Expr} {r : Option Nat}, isRecArg O B n Γ t = some r →
      ∃ Γ' e, WhnfEnd O Γ t Γ' e ∧ (∀ i, r = some i → ValidIndAppAt B e i) ∧
        (r = none → ∀ i, ¬ ValidIndAppAt B e i)
  | 0, _, _, _, h => by simp [isRecArg] at h
  | n + 1, Γ, t, r, h => by
      unfold isRecArg at h
      cases hw : O.whnf Γ t with
      | none => rw [hw] at h; cases h
      | some e =>
        rw [hw] at h
        cases e with
        | pi A b =>
          obtain ⟨Γ', e', he, h1, h2⟩ := isRecArg_sound O B h
          exact ⟨Γ', e', .pi hw he, h1, h2⟩
        | _ =>
          simp only [Option.some.injEq] at h
          subst h
          refine ⟨Γ, _, .stop hw rfl, fun i hi => validIndApp_sound hi, fun hn i hv => ?_⟩
          obtain ⟨j, hj⟩ := (validIndApp_some_iff B _).2 ⟨i, hv⟩
          rw [hn] at hj; cases hj

/-! ## Free variables under opening -/

theorem anyFVar_rename (q : Nat → Bool) : ∀ (e : Expr) (ρ : Nat → Nat), anyFVar q (rename ρ e) = anyFVar q e
  | .bvar _, _ | .fvar _, _ | .sort _, _ | .const _ _, _ | .lit _, _ => rfl
  | .app f a, ρ => by simp only [rename, anyFVar, anyFVar_rename q f, anyFVar_rename q a]
  | .lam t b, ρ | .pi t b, ρ => by simp only [rename, anyFVar, anyFVar_rename q t, anyFVar_rename q b]
  | .letE t v b, ρ => by
      simp only [rename, anyFVar, anyFVar_rename q t, anyFVar_rename q v, anyFVar_rename q b]
  | .mdata e, ρ | .proj _ _ e, ρ => by simp only [rename, anyFVar, anyFVar_rename q e]

/-- Every substituted term has no free variable but possibly `x`. -/
def OnlyFVar (x : Nat) (σ : Nat → Expr) : Prop := ∀ (q : Nat → Bool) i, anyFVar q (σ i) = true → q x = true

theorem onlyFVar_up {x : Nat} {σ : Nat → Expr} (h : OnlyFVar x σ) : OnlyFVar x (up σ)
  | _, 0, hq => by simp [up, anyFVar] at hq
  | q, i + 1, hq => by
      simp only [up, anyFVar_rename] at hq
      exact h q i hq

theorem anyFVar_subst {x : Nat} (q : Nat → Bool) : ∀ (e : Expr) {σ : Nat → Expr}, OnlyFVar x σ →
    anyFVar q (subst σ e) = true → anyFVar q e = true ∨ q x = true
  | .bvar i, σ, hσ, h => Or.inr (hσ q i h)
  | .fvar _, _, _, h | .sort _, _, _, h | .const _ _, _, _, h | .lit _, _, _, h => Or.inl h
  | .app f a, σ, hσ, h => by
      simp only [subst, anyFVar, Bool.or_eq_true] at h ⊢
      rcases h with h | h
      · exact (anyFVar_subst q f hσ h).imp Or.inl id
      · exact (anyFVar_subst q a hσ h).imp Or.inr id
  | .lam t b, σ, hσ, h | .pi t b, σ, hσ, h => by
      simp only [subst, anyFVar, Bool.or_eq_true] at h ⊢
      rcases h with h | h
      · exact (anyFVar_subst q t hσ h).imp Or.inl id
      · exact (anyFVar_subst q b (onlyFVar_up hσ) h).imp Or.inr id
  | .letE t v b, σ, hσ, h => by
      simp only [subst, anyFVar, Bool.or_eq_true] at h ⊢
      rcases h with (h | h) | h
      · exact (anyFVar_subst q t hσ h).imp (fun h => Or.inl (Or.inl h)) id
      · exact (anyFVar_subst q v hσ h).imp (fun h => Or.inl (Or.inr h)) id
      · exact (anyFVar_subst q b (onlyFVar_up hσ) h).imp Or.inr id
  | .mdata e, σ, hσ, h | .proj _ _ e, σ, hσ, h => by
      simp only [subst, anyFVar] at h ⊢
      exact anyFVar_subst q e hσ h

theorem anyFVar_instantiate {x : Nat} (q : Nat → Bool) (b : Expr)
    (h : anyFVar q (instantiate b 0 [.fvar x]) = true) : anyFVar q b = true ∨ q x = true := by
  rw [instantiate_zero] at h
  refine anyFVar_subst q b (fun q' i hi => ?_) h
  cases i with
  | zero => simpa [scons, anyFVar] using hi
  | succ i => simp [scons, anyFVar] at hi

theorem anyFVar_of_mem_args (q : Nat → Bool) : ∀ (t : Expr) {a : Expr}, a ∈ getAppArgs t →
    anyFVar q a = true → anyFVar q t = true
  | .app f x, a, ha, h => by
      simp only [getAppArgs, List.mem_append, List.mem_singleton] at ha
      simp only [anyFVar, Bool.or_eq_true]
      rcases ha with ha | rfl
      · exact Or.inl (anyFVar_of_mem_args q f ha h)
      · exact Or.inr h
  | .bvar _, _, ha, _ | .fvar _, _, ha, _ | .sort _, _, ha, _ | .const _ _, _, ha, _
  | .lit _, _, ha, _ | .lam _ _, _, ha, _ | .pi _ _, _, ha, _ | .letE _ _ _, _, ha, _
  | .mdata _, _, ha, _ | .proj _ _ _, _, ha, _ => by simp [getAppArgs] at ha

theorem anyFVar_of_hasFVar_false (q : Nat → Bool) :
    ∀ e : Expr, anyFVar (fun _ => true) e = false → anyFVar q e = false
  | .bvar _, _ | .sort _, _ | .const _ _, _ | .lit _, _ => rfl
  | .fvar _, h => by simp [anyFVar] at h
  | .app f a, h | .lam f a, h | .pi f a, h => by
      simp only [anyFVar, Bool.or_eq_false_iff] at h ⊢
      exact ⟨anyFVar_of_hasFVar_false q f h.1, anyFVar_of_hasFVar_false q a h.2⟩
  | .letE t v b, h => by
      simp only [anyFVar, Bool.or_eq_false_iff] at h ⊢
      exact ⟨⟨anyFVar_of_hasFVar_false q t h.1.1, anyFVar_of_hasFVar_false q v h.1.2⟩,
        anyFVar_of_hasFVar_false q b h.2⟩
  | .mdata e, h | .proj _ _ e, h => by
      simp only [anyFVar] at h ⊢
      exact anyFVar_of_hasFVar_false q e h

theorem drop_eq_lget_cons {α : Type} : ∀ {l : List α} {i : Nat} {a : α}, lget l i = some a →
    l.drop i = a :: l.drop (i + 1)
  | [], _, _, h => nomatch h
  | _ :: _, 0, _, h => by cases h; rfl
  | _ :: l, i + 1, _, h => drop_eq_lget_cons (l := l) h

theorem lget_of_lt {α : Type} : ∀ {l : List α} {i : Nat}, i < l.length → ∃ a, lget l i = some a
  | [], _, h => absurd h (Nat.not_lt_zero _)
  | a :: _, 0, _ => ⟨a, rfl⟩
  | _ :: l, _ + 1, h => lget_of_lt (l := l) (Nat.lt_of_succ_lt_succ h)

theorem drop_length' {α : Type} : ∀ (l : List α), l.drop l.length = []
  | [] => rfl
  | _ :: l => drop_length' l

theorem drop_of_le' {α : Type} : ∀ (l : List α) (i : Nat), l.length ≤ i → l.drop i = []
  | [], _, _ => by simp
  | _ :: _, 0, h => absurd h (Nat.not_succ_le_zero _)
  | _ :: l, i + 1, h => drop_of_le' l i (Nat.le_of_succ_le_succ h)

/-! ## (b) Constructor shape -/

/-- The leading binders of `t` are the parameters `ps` in order: each domain is definitionally
equal to the parameter's type, and the parameter's free variable replaces the bound variable.
`t'` is what remains. -/
inductive ParamsTele (O : Oracles) (Γ : Ctx) : List Local → Expr → Expr → Prop where
  | nil {t : Expr} : ParamsTele O Γ [] t t
  | cons {p : Local} {ps : List Local} {d b t' : Expr} : O.isDefEq Γ d p.type = true →
      ParamsTele O Γ ps (instantiate b 0 [.fvar p.id]) t' → ParamsTele O Γ (p :: ps) (.pi d b) t'

/-- The remaining binders of `t` are fields: each a type whose universe is at most the
inductive's under every assignment (or the inductive is a predicate under every assignment),
strictly positive unless the declaration is unsafe, opened with a fresh local. `r` is the end. -/
inductive FieldsTele (O : Oracles) (B : Block) (uns : Bool) : Ctx → Expr → Expr → Prop where
  | nil {Γ : Ctx} {t : Expr} : isPi t = false → FieldsTele O B uns Γ t t
  | cons {Γ : Ctx} {d b r : Expr} {l : Level} : ensureType O Γ d = some l →
      ((∀ σ, eval σ l ≤ eval σ B.result) ∨ ∀ σ, eval σ B.result = 0) →
      (uns = false → StrictlyPositive O B Γ d) →
      FieldsTele O B uns (⟨O.fresh Γ, O.annot d⟩ :: Γ) (instantiate b 0 [.fvar (O.fresh Γ)]) r →
      FieldsTele O B uns Γ (.pi d b) r

theorem ctorLoop_fields (O : Oracles) (B : Block) (uns : Bool) :
    ∀ {n : Nat} {Γ : Ctx} {i : Nat} {t r : Expr}, B.params.length ≤ i →
      ctorLoop O B uns n Γ i t = .ok r → FieldsTele O B uns Γ t r
  | 0, _, _, _, _, _, h => by simp [ctorLoop] at h
  | n + 1, Γ, i, t, r, hi, h => by
      unfold ctorLoop at h
      cases t with
      | pi d b =>
        simp only [ite_f (Nat.not_lt_of_le hi)] at h
        cases hT : ensureType O Γ d with
        | none => rw [hT] at h; cases h
        | some l =>
          rw [hT] at h
          simp only at h
          by_cases hl : fieldLevelOk isort O.geqFuel B.result l = false
          · rw [ite_t hl] at h; cases h
          · rw [ite_f hl] at h
            have hl' : fieldLevelOk isort O.geqFuel B.result l = true := bool_true_of_ne_false hl
            have hlev := fieldLevelOk_sound isort_spec hl'
            cases uns with
            | true =>
              exact .cons hT hlev (fun h => nomatch h)
                (ctorLoop_fields O B true (Nat.le_succ_of_le hi) h)
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte] at h
              cases hp : checkPos O B n Γ d with
              | error e => rw [hp] at h; cases h
              | ok u =>
                rw [hp] at h
                exact .cons hT hlev (fun _ => (checkPos_iff O B Γ d).1 ⟨n, hp⟩)
                  (ctorLoop_fields O B false (Nat.le_succ_of_le hi) h)
      | _ => cases h; exact .nil rfl

/-- The parameter phase: from binder `i`, no free variable of the remaining parameters in `t`. -/
theorem ctorLoop_params (O : Oracles) (B : Block) (uns : Bool) (idx : Nat)
    (hnd : (B.params.map (·.id)).Nodup) :
    ∀ {n : Nat} {i : Nat} {t r : Expr}, i ≤ B.params.length →
      (∀ p ∈ B.params.drop i, anyFVar (· == p.id) t = false) →
      ctorLoop O B uns n B.params.reverse i t = .ok r → validIndAppAt B r idx = true →
      ∃ t', ParamsTele O B.params.reverse (B.params.drop i) t t' ∧
        FieldsTele O B uns B.params.reverse t' r
  | 0, _, _, _, _, _, h, _ => by simp [ctorLoop] at h
  | n + 1, i, t, r, hi, hfv, h, hv => by
      rcases Nat.eq_or_lt_of_le hi with he | hlt
      · subst he
        rw [drop_length']
        exact ⟨t, .nil, ctorLoop_fields O B uns (Nat.le_refl _) h⟩
      · obtain ⟨p, hp⟩ := lget_of_lt hlt
        have hdrop := drop_eq_lget_cons hp
        unfold ctorLoop at h
        cases t with
        | pi d b =>
          simp only [ite_t hlt, hp] at h
          by_cases hd : O.isDefEq B.params.reverse d p.type = true
          · rw [ite_t hd] at h
            have hfv' : ∀ q ∈ B.params.drop (i + 1),
                anyFVar (· == q.id) (instantiate b 0 [.fvar p.id]) = false := by
              intro q hq
              apply Bool.eq_false_iff.2
              intro hc
              rcases anyFVar_instantiate _ b hc with hc | hc
              · have := hfv q (by rw [hdrop]; exact List.mem_cons_of_mem _ hq)
                simp only [anyFVar, Bool.or_eq_false_iff] at this
                rw [this.2] at hc; cases hc
              · have hpq : p.id = q.id := by simpa using hc
                have hnd' : ((B.params.drop i).map (·.id)).Nodup := by
                  rw [← drop_map']; exact List.Nodup.sublist (List.drop_sublist _ _) hnd
                rw [hdrop, List.map_cons] at hnd'
                exact (List.nodup_cons.1 hnd').1 (hpq ▸ List.mem_map_of_mem hq)
            obtain ⟨t', ht', hf⟩ := ctorLoop_params O B uns idx hnd (Nat.succ_le_of_lt hlt) hfv' h hv
            exact ⟨t', by rw [hdrop]; exact .cons hd ht', hf⟩
          · rw [ite_f hd] at h; cases h
        | _ =>
          cases h
          exfalso
          rw [validIndAppAt] at hv
          split at hv
          · simp only [Bool.and_eq_true] at hv
            obtain ⟨rest, hr⟩ := (paramsOk_iff _ _).1 hv.1.2
            have hmem : Expr.fvar p.id ∈ List.map (fun p : Local => Expr.fvar p.id) B.params ++ rest :=
              List.mem_append_left _
                (List.mem_map_of_mem (f := fun p : Local => Expr.fvar p.id) (mem_of_lget hp))
            rw [← hr] at hmem
            have := anyFVar_of_mem_args (· == p.id) _ hmem (by simp [anyFVar])
            have h0 := hfv p (by rw [hdrop]; exact List.mem_cons_self)
            rw [this] at h0; cases h0
          · cases hv

/-- (b) An accepted constructor of type `idx` takes exactly the block's parameters first, each
binder's domain `is_def_eq` to the parameter's type; its other binders are fields in the right
universe and strictly positive; and its end, opened with the parameters and fresh locals, is
`I params indices` for the type `I` it belongs to, with no block type in the indices. -/
theorem checkCtor_sound (O : Oracles) (B : Block) (uns : Bool) (fuel idx : Nat) (found : List Name)
    (c : Ctor) (hnd : (B.params.map (·.id)).Nodup) (h : checkCtor O B uns fuel idx found c = .ok ()) :
    found.contains c.name = false ∧ O.nameOk c.name = true ∧ hasFVar c.type = false ∧
      O.check c.type = true ∧
      ∃ t r, ParamsTele O B.params.reverse B.params c.type t ∧
        FieldsTele O B uns B.params.reverse t r ∧ ValidIndAppAt B r idx := by
  unfold checkCtor at h
  by_cases h1 : found.contains c.name = true
  · rw [ite_t h1] at h; cases h
  rw [ite_f h1] at h
  by_cases h2 : O.nameOk c.name = false
  · rw [ite_t h2] at h; cases h
  rw [ite_f h2] at h
  by_cases h3 : hasFVar c.type = true
  · rw [ite_t h3] at h; cases h
  rw [ite_f h3] at h
  by_cases h4 : O.check c.type = false
  · rw [ite_t h4] at h; cases h
  rw [ite_f h4] at h
  refine ⟨Bool.eq_false_iff.2 h1, bool_true_of_ne_false h2, Bool.eq_false_iff.2 h3,
    bool_true_of_ne_false h4, ?_⟩
  cases hl : ctorLoop O B uns fuel B.params.reverse 0 c.type with
  | error e => rw [hl] at h; cases h
  | ok r =>
    rw [hl] at h
    simp only at h
    by_cases hv : validIndAppAt B r idx = true
    · have hfv : ∀ p ∈ B.params.drop 0, anyFVar (· == p.id) c.type = false :=
        fun p _ => anyFVar_of_hasFVar_false _ _ (Bool.eq_false_iff.2 h3)
      obtain ⟨t', ht', hf⟩ := ctorLoop_params O B uns idx hnd (Nat.zero_le _) hfv hl hv
      exact ⟨t', r, ht', hf, (validIndAppAt_iff B r idx).1 hv⟩
    · rw [ite_f hv] at h; cases h

/-! ## (c) The mutual block: shared parameters, one result universe -/

/-- The first type's leading binders, each after `whnf`, create the parameters: a fresh local of
the domain's type replaces the bound variable. Ends in context `Γ'` with the rest `t'`. -/
inductive ParamsMade (O : Oracles) : Ctx → List Local → Expr → Ctx → Expr → Prop where
  | nil {Γ : Ctx} {t : Expr} : ParamsMade O Γ [] t Γ t
  | cons {Γ Γ' : Ctx} {ps : List Local} {d b w t' : Expr} :
      O.whnf (⟨O.fresh Γ, O.annot d⟩ :: Γ) (instantiate b 0 [.fvar (O.fresh Γ)]) = some w →
      ParamsMade O (⟨O.fresh Γ, O.annot d⟩ :: Γ) ps w Γ' t' →
      ParamsMade O Γ (⟨O.fresh Γ, O.annot d⟩ :: ps) (.pi d b) Γ' t'

/-- A later type's leading binders, each after `whnf`, are the parameters `ps`: each domain
`is_def_eq` to the parameter's type, the parameter replacing the bound variable. -/
inductive ParamsMatch (O : Oracles) (Γ : Ctx) : List Local → Expr → Expr → Prop where
  | nil {t : Expr} : ParamsMatch O Γ [] t t
  | cons {p : Local} {ps : List Local} {d b w t' : Expr} : O.isDefEq Γ d p.type = true →
      O.whnf Γ (instantiate b 0 [.fvar p.id]) = some w → ParamsMatch O Γ ps w t' →
      ParamsMatch O Γ (p :: ps) (.pi d b) t'

/-- The rest is a telescope of `k` indices, each after `whnf`, ending in a sort at level `l`. -/
inductive Indices (O : Oracles) : Ctx → Expr → Nat → Level → Prop where
  | sort {Γ : Ctx} {t : Expr} {l : Level} : isPi t = false → ensureSort O Γ t = some l → Indices O Γ t 0 l
  | pi {Γ : Ctx} {d b w : Expr} {k : Nat} {l : Level} :
      O.whnf (⟨O.fresh Γ, O.annot d⟩ :: Γ) (instantiate b 0 [.fvar (O.fresh Γ)]) = some w →
      Indices O (⟨O.fresh Γ, O.annot d⟩ :: Γ) w k l → Indices O Γ (.pi d b) (k + 1) l

theorem typeLoop_indices (O : Oracles) (np : Nat) (first : Bool) :
    ∀ {n : Nat} {ps : List Local} {Γ : Ctx} {i k : Nat} {t : Expr} {ps' : List Local} {i' k' : Nat}
      {Γ' : Ctx} {t' : Expr} {l : Level}, np ≤ i →
      typeLoop O np first n ps Γ i k t = .ok (ps', i', k', Γ', t') → ensureSort O Γ' t' = some l →
      ps' = ps ∧ i' = i ∧ ∃ j, k' = k + j ∧ Indices O Γ t j l
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, h, _ => by simp [typeLoop] at h
  | n + 1, ps, Γ, i, k, t, ps', i', k', Γ', t', l, hi, h, hl => by
      unfold typeLoop at h
      cases t with
      | pi d b =>
        simp only [ite_f (Nat.not_lt_of_le hi)] at h
        unfold withWhnf at h
        cases hw : O.whnf (mkLocal O Γ d :: Γ) (instantiate b 0 [.fvar (O.fresh Γ)]) with
        | none => rw [hw] at h; cases h
        | some w =>
          rw [hw] at h
          obtain ⟨h1, h2, j, h3, h4⟩ := typeLoop_indices O np first hi h hl
          refine ⟨h1, h2, j + 1, by rw [h3, Nat.add_assoc, Nat.add_comm 1 j], .pi hw h4⟩
      | _ =>
        simp only [Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h
        exact ⟨rfl, rfl, 0, rfl, .sort rfl hl⟩

theorem typeLoop_made (O : Oracles) (np : Nat) :
    ∀ {n : Nat} {ps : List Local} {Γ : Ctx} {i : Nat} {t : Expr} {ps' : List Local} {i' k' : Nat}
      {Γ' : Ctx} {t' : Expr} {l : Level}, i ≤ np →
      typeLoop O np true n ps Γ i 0 t = .ok (ps', i', k', Γ', t') → i' = np →
      ensureSort O Γ' t' = some l →
      ∃ qs Γ1 t1, ps' = ps ++ qs ∧ qs.length + i = np ∧ ParamsMade O Γ qs t Γ1 t1 ∧
        Indices O Γ1 t1 k' l
  | 0, _, _, _, _, _, _, _, _, _, _, _, h, _, _ => by simp [typeLoop] at h
  | n + 1, ps, Γ, i, t, ps', i', k', Γ', t', l, hi, h, hnp, hl => by
      rcases Nat.eq_or_lt_of_le hi with he | hlt
      · subst he
        obtain ⟨h1, _, j, h3, h4⟩ := typeLoop_indices O i true (Nat.le_refl _) h hl
        refine ⟨[], Γ, t, by rw [h1, List.append_nil], Nat.zero_add _, .nil, ?_⟩
        rw [h3, Nat.zero_add]; exact h4
      · unfold typeLoop at h
        cases t with
        | pi d b =>
          simp only [ite_t hlt, ↓reduceIte] at h
          unfold withWhnf at h
          cases hw : O.whnf (mkLocal O Γ d :: Γ) (instantiate b 0 [.fvar (O.fresh Γ)]) with
          | none => rw [hw] at h; cases h
          | some w =>
            rw [hw] at h
            obtain ⟨qs, Γ1, t1, h1, h2, h3, h4⟩ := typeLoop_made O np (Nat.succ_le_of_lt hlt) h hnp hl
            refine ⟨mkLocal O Γ d :: qs, Γ1, t1, by rw [h1, List.append_assoc]; rfl, ?_, .cons hw h3, h4⟩
            rw [← h2, List.length_cons, Nat.add_assoc, Nat.add_comm 1 i]
        | _ =>
          simp only [Except.ok.injEq, Prod.mk.injEq] at h
          obtain ⟨_, rfl, _⟩ := h
          exact absurd hnp (Nat.ne_of_lt hlt)

theorem typeLoop_match (O : Oracles) (np : Nat) (ps : List Local) (hlen : ps.length = np) :
    ∀ {n : Nat} {Γ : Ctx} {i : Nat} {t : Expr} {ps' : List Local} {i' k' : Nat}
      {Γ' : Ctx} {t' : Expr} {l : Level}, i ≤ np →
      typeLoop O np false n ps Γ i 0 t = .ok (ps', i', k', Γ', t') → i' = np →
      ensureSort O Γ' t' = some l →
      ps' = ps ∧ ∃ t1, ParamsMatch O Γ (ps.drop i) t t1 ∧ Indices O Γ t1 k' l
  | 0, _, _, _, _, _, _, _, _, _, _, h, _, _ => by simp [typeLoop] at h
  | n + 1, Γ, i, t, ps', i', k', Γ', t', l, hi, h, hnp, hl => by
      rcases Nat.eq_or_lt_of_le hi with he | hlt
      · subst he
        obtain ⟨h1, _, j, h3, h4⟩ := typeLoop_indices O i false (Nat.le_refl _) h hl
        refine ⟨h1, t, by rw [← hlen, drop_length']; exact .nil, ?_⟩
        rw [h3, Nat.zero_add]; exact h4
      · obtain ⟨p, hp⟩ := lget_of_lt (hlen ▸ hlt)
        unfold typeLoop at h
        cases t with
        | pi d b =>
          simp only [ite_t hlt, Bool.false_eq_true, ↓reduceIte, hp] at h
          by_cases hd : O.isDefEq Γ d p.type = true
          · rw [ite_t hd] at h
            unfold withWhnf at h
            cases hw : O.whnf Γ (instantiate b 0 [.fvar p.id]) with
            | none => rw [hw] at h; cases h
            | some w =>
              rw [hw] at h
              obtain ⟨h1, t1, h2, h3⟩ := typeLoop_match O np ps hlen (Nat.succ_le_of_lt hlt) h hnp hl
              exact ⟨h1, t1, by rw [drop_eq_lget_cons hp]; exact .cons hd hw h2, h3⟩
          · rw [ite_f hd] at h; cases h
        | _ =>
          simp only [Except.ok.injEq, Prod.mk.injEq] at h
          obtain ⟨_, rfl, _⟩ := h
          exact absurd hnp (Nat.ne_of_lt hlt)

theorem checkType_first (O : Oracles) (np fuel : Nat) (rl : Level) (T : IndType)
    {ps' : List Local} {k : Nat} {l : Level}
    (h : checkType O np fuel true [] rl T = .ok (ps', k, l)) :
    O.check T.type = true ∧ ∃ w Γ1 t1, O.whnf [] T.type = some w ∧ ps'.length = np ∧
      ParamsMade O [] ps' w Γ1 t1 ∧ Indices O Γ1 t1 k l := by
  unfold checkType at h
  by_cases h1 : O.nameOk T.name = false
  · rw [ite_t h1] at h; cases h
  rw [ite_f h1] at h
  by_cases h2 : O.nameOk (T.name ++ ["rec"]) = false
  · rw [ite_t h2] at h; cases h
  rw [ite_f h2] at h
  by_cases h3 : hasFVar T.type = true
  · rw [ite_t h3] at h; cases h
  rw [ite_f h3] at h
  by_cases h4 : O.check T.type = false
  · rw [ite_t h4] at h; cases h
  rw [ite_f h4] at h
  refine ⟨bool_true_of_ne_false h4, ?_⟩
  simp only [↓reduceIte, withWhnf] at h
  cases hw : O.whnf [] T.type with
  | none => rw [hw] at h; cases h
  | some w =>
    rw [hw] at h
    simp only at h
    cases ht : typeLoop O np true fuel [] [] 0 0 w with
    | error e => rw [ht] at h; cases h
    | ok r =>
      obtain ⟨ps1, i, k1, Γ, t⟩ := r
      rw [ht] at h
      simp only at h
      by_cases hi : (i == np) = true
      · rw [ite_t hi] at h
        cases hs : ensureSort O Γ t with
        | none => rw [hs] at h; cases h
        | some l1 =>
          rw [hs] at h
          simp only [Except.ok.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          obtain ⟨qs, Γ1, t1, h1, h2, h3, h4⟩ :=
            typeLoop_made O np (Nat.zero_le _) ht (beq_iff_eq.1 hi) hs
          rw [List.nil_append] at h1
          subst h1
          exact ⟨w, Γ1, t1, rfl, by rw [← h2, Nat.add_zero], h3, h4⟩
      · rw [ite_f hi] at h; cases h

theorem checkType_rest (O : Oracles) (np fuel : Nat) (ps : List Local) (hlen : ps.length = np)
    (rl : Level) (T : IndType) {ps' : List Local} {k : Nat} {l : Level}
    (h : checkType O np fuel false ps rl T = .ok (ps', k, l)) :
    O.check T.type = true ∧ ∃ w t1, O.whnf ps.reverse T.type = some w ∧
      ParamsMatch O ps.reverse ps w t1 ∧ Indices O ps.reverse t1 k l ∧ isEquivalentK l rl = true := by
  unfold checkType at h
  by_cases h1 : O.nameOk T.name = false
  · rw [ite_t h1] at h; cases h
  rw [ite_f h1] at h
  by_cases h2 : O.nameOk (T.name ++ ["rec"]) = false
  · rw [ite_t h2] at h; cases h
  rw [ite_f h2] at h
  by_cases h3 : hasFVar T.type = true
  · rw [ite_t h3] at h; cases h
  rw [ite_f h3] at h
  by_cases h4 : O.check T.type = false
  · rw [ite_t h4] at h; cases h
  rw [ite_f h4] at h
  refine ⟨bool_true_of_ne_false h4, ?_⟩
  simp only [Bool.false_eq_true, ↓reduceIte, withWhnf] at h
  cases hw : O.whnf ps.reverse T.type with
  | none => rw [hw] at h; cases h
  | some w =>
    rw [hw] at h
    simp only at h
    cases ht : typeLoop O np false fuel ps ps.reverse 0 0 w with
    | error e => rw [ht] at h; cases h
    | ok r =>
      obtain ⟨ps1, i, k1, Γ, t⟩ := r
      rw [ht] at h
      simp only at h
      by_cases hi : (i == np) = true
      · rw [ite_t hi] at h
        cases hs : ensureSort O Γ t with
        | none => rw [hs] at h; cases h
        | some l1 =>
          rw [hs] at h
          simp only at h
          by_cases he : isEquivalentK l1 rl = true
          · rw [ite_t he] at h
            simp only [Except.ok.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl, rfl⟩ := h
            obtain ⟨_, t1, h2, h3⟩ := typeLoop_match O np ps hlen (Nat.zero_le _) ht (beq_iff_eq.1 hi) hs
            exact ⟨w, t1, rfl, h2, h3, he⟩
          · rw [ite_f he] at h; cases h
      · rw [ite_f hi] at h; cases h

/-- What `check_inductive_types` establishes for a type after the first, with index count `k`:
it type-checks, its leading binders after `whnf` are the block's parameters up to `is_def_eq`,
and its index telescope ends in a sort whose level equals the block's under every assignment. -/
def LaterTypeOK (O : Oracles) (ps : List Local) (rl : Level) (T : IndType) (k : Nat) : Prop :=
  O.check T.type = true ∧ ∃ w t1 l, O.whnf ps.reverse T.type = some w ∧
    ParamsMatch O ps.reverse ps w t1 ∧ Indices O ps.reverse t1 k l ∧
    ∀ σ, eval σ l = eval σ rl

/-- Two lists related pointwise. -/
inductive Pairwise2 {α β : Type} (R : α → β → Prop) : List α → List β → Prop where
  | nil : Pairwise2 R [] []
  | cons {a : α} {b : β} {as : List α} {bs : List β} : R a b → Pairwise2 R as bs →
      Pairwise2 R (a :: as) (b :: bs)

theorem restTypes_sound (O : Oracles) (np fuel : Nat) (ps : List Local) (rl : Level)
    (hlen : ps.length = np) :
    ∀ {Ts : List IndType} {ks : List Nat}, restTypes O np fuel ps rl Ts = .ok ks →
      Pairwise2 (LaterTypeOK O ps rl) Ts ks
  | [], ks, h => by simp only [restTypes, Except.ok.injEq] at h; subst h; exact .nil
  | T :: Ts, ks, h => by
      unfold restTypes at h
      cases h1 : checkType O np fuel false ps rl T with
      | error e => rw [h1] at h; cases h
      | ok r =>
        obtain ⟨ps', k, l⟩ := r
        rw [h1] at h
        simp only at h
        cases h2 : restTypes O np fuel ps rl Ts with
        | error e => rw [h2] at h; cases h
        | ok ks' =>
          rw [h2] at h
          simp only [Except.ok.injEq] at h
          subst h
          obtain ⟨hc, w, t1, hw, hm, hi, he⟩ := checkType_rest O np fuel ps hlen rl T h1
          exact .cons ⟨hc, w, t1, l, hw, hm, hi, isEquivalentK_sound he⟩
            (restTypes_sound O np fuel ps rl hlen h2)

/-- (c) An accepted block: the first type's leading `nparams` binders, after `whnf`, create the
parameters, and its indices end in the sort that fixes the result level; every later type's
leading binders are those parameters up to `is_def_eq`, and its sort has the same level under
every universe assignment. -/
theorem checkInductiveTypes_sound (O : Oracles) (fuel : Nat) (d : Decl) {B : Block}
    (h : checkInductiveTypes O fuel d = .ok B) :
    B.names = d.types.map (·.name) ∧ B.levels = d.lparams.map .param ∧
      B.params.length = d.nparams ∧
      ∃ T Ts k ks, d.types = T :: Ts ∧ B.nindices = k :: ks ∧ O.check T.type = true ∧
        (∃ w Γ1 t1, O.whnf [] T.type = some w ∧ ParamsMade O [] B.params w Γ1 t1 ∧
          Indices O Γ1 t1 k B.result) ∧
        Pairwise2 (LaterTypeOK O B.params B.result) Ts ks := by
  unfold checkInductiveTypes at h
  split at h
  · cases h
  · next T Ts hd =>
    cases h1 : checkType O d.nparams fuel true [] .zero T with
    | error e => rw [h1] at h; cases h
    | ok r =>
      obtain ⟨ps, k, l⟩ := r
      rw [h1] at h
      simp only at h
      cases h2 : restTypes O d.nparams fuel ps l Ts with
      | error e => rw [h2] at h; cases h
      | ok ks =>
        rw [h2] at h
        simp only [Except.ok.injEq] at h
        subst h
        obtain ⟨hc, w, Γ1, t1, hw, hlen, hm, hi⟩ := checkType_first O d.nparams fuel .zero T h1
        refine ⟨rfl, rfl, hlen, T, Ts, k, ks, hd, rfl, hc, ⟨w, Γ1, t1, hw, hm, hi⟩, ?_⟩
        exact restTypes_sound O d.nparams fuel ps l hlen h2

/-! ## Non-degeneracy

Concrete blocks, checked by evaluation. `Err.code` and `outcome` are written out so that the
statements compare numbers: `outcome` is `100` for acceptance, the error's code otherwise. -/

/-- A number for each error class. -/
def Err.code : Err → Nat
  | .name => 0 | .fvar => 1 | .typeCheck => 2 | .paramMismatch => 3 | .nparams => 4
  | .notSort => 5 | .universe => 6 | .dupCtor => 7 | .ctorParam => 8 | .fieldUniverse => 9
  | .nonPositive => 10 | .nonValid => 11 | .badReturn => 12 | .abort => 13

/-- `100` on acceptance, the error's code otherwise. -/
def outcome {α : Type} : Except Err α → Nat
  | .ok _ => 100
  | .error e => e.code

/-- Wrong mirror: a positivity check that never looks at a Pi's domain. -/
def checkPosNoDom (O : Oracles) (B : Block) : Nat → Ctx → Expr → Except Err Unit
  | 0, _, _ => .error .abort
  | n + 1, Γ, t =>
    match O.whnf Γ t with
    | none => .error .abort
    | some t =>
      if hasIndOcc B t = false then .ok ()
      else match t with
        | .pi d b => checkPosNoDom O B n (mkLocal O Γ d :: Γ) (instantiate b 0 [.fvar (O.fresh Γ)])
        | t => match validIndApp B t with
          | some _ => .ok ()
          | none => .error .nonValid

/-- Wrong mirror: a positivity check that does not `whnf` first. -/
def checkPosNoWhnf (O : Oracles) (B : Block) : Nat → Ctx → Expr → Except Err Unit
  | 0, _, _ => .error .abort
  | n + 1, Γ, t =>
    if hasIndOcc B t = false then .ok ()
    else match t with
      | .pi d b =>
        if hasIndOcc B d then .error .nonPositive
        else checkPosNoWhnf O B n (mkLocal O Γ d :: Γ) (instantiate b 0 [.fvar (O.fresh Γ)])
      | t => match validIndApp B t with
        | some _ => .ok ()
        | none => .error .nonValid

/-- Wrong mirror: `checkCtor` without the free-variable check. -/
def checkCtorNoFVar (O : Oracles) (B : Block) (uns : Bool) (fuel idx : Nat) (c : Ctor) :
    Except Err Unit :=
  match ctorLoop O B uns fuel B.params.reverse 0 c.type with
  | .error e => .error e
  | .ok t => if validIndAppAt B t idx then .ok () else .error .badReturn

def exT : Name := ["T"]
def exU : Name := ["U"]
def tE : Expr := .const exT []
def natE : Expr := .const ["Nat"] []
def type0 : Expr := .sort (.succ .zero)

/-- Oracles with no reduction: `whnf` is the identity, every field is a `Type`, `is_def_eq` is
syntactic equality. -/
def exO : Oracles where
  whnf _ e := some e
  infer _ _ := some type0
  isDefEq _ a b := Whnf.eqE a b
  check _ := true
  nameOk _ := true
  annot e := e
  fresh Γ := Γ.length + 100
  geqFuel := 4

/-- `T : Type`, no parameters, no indices. -/
def blkT : Block := ⟨[exT], [], [], [0], .succ .zero⟩

/-- `T : Type → Type` with one parameter `α` (free variable 0). -/
def blkP : Block := ⟨[exT], [], [⟨0, type0⟩], [0], .succ .zero⟩

/-- `T : Type → Type` with one index. -/
def blkI : Block := ⟨[exT], [], [], [1], .succ .zero⟩

/-- `K := fun _ : Type => Nat` and `Neg := fun X : Type => X → Nat`, as definitions. -/
def exFind (n : Name) : Option Whnf.ConstInfo :=
  if n = ["K"] then some ⟨[], .defn (.lam type0 natE) (.regular 1)⟩
  else if n = ["Neg"] then some ⟨[], .defn (.lam type0 (.pi (.bvar 0) natE)) (.regular 1)⟩
  else none

/-- TB-K-WHNF's mirror with the two definitions. -/
def exCfg : Whnf.Cfg where
  find := exFind
  E := ⟨fun _ => none, fun _ => false, fun _ => none, fun _ => 0, fun _ => 0, fun _ => false⟩
  quotInit := false
  letVal _ := none
  infer _ := type0
  isDefEq _ _ := false
  isProp _ := false
  k := 63
  G := Whnf.exGmp
  wb := 8
  M := 0

/-- The oracles with TB-K-WHNF's mirror (fuel 16) in the `whnf` slot. -/
def Oracles.ofWhnf (C : Whnf.Cfg) (fuel : Nat) (O : Oracles) : Oracles :=
  { O with whnf := fun _ e => Whnf.whnf C fuel e }

def exW : Oracles := Oracles.ofWhnf exCfg 16 exO

unseal Formalization.Kernel.LevelGeq.isGeq Formalization.Kernel.LevelGeq.normalize Formalization.Kernel.LevelGeq.normLt in
/-- `(T → Nat) → T`: the field `T → Nat` has `T` in a Pi domain. `check_positivity` rejects it
as non-positive, and so does the whole constructor check; `(Nat → T) → T` passes. -/
theorem negCtor_rejected :
    outcome (checkPos exO blkT 5 [] (.pi tE natE)) = Err.nonPositive.code ∧
    outcome (checkCtor exO blkT false 5 0 [] ⟨["T", "mk"], .pi (.pi tE natE) tE⟩) =
      Err.nonPositive.code ∧
    outcome (checkCtor exO blkT false 5 0 [] ⟨["T", "mk"], .pi (.pi natE tE) tE⟩) = 100 := by
  decide

/-- A positivity check that ignores Pi domains accepts the field `T → Nat`. -/
theorem ignoreDomains_refuted :
    outcome (checkPosNoDom exO blkT 5 [] (.pi tE natE)) = 100 := by
  decide

/-- `whnf` matters: with TB-K-WHNF's mirror, `K T` (which unfolds to `Nat`) is accepted and
`Neg T` (which unfolds to `T → Nat`) is rejected as non-positive; without reduction both are
rejected as invalid occurrences. -/
theorem checkPos_whnf_matters :
    outcome (checkPos exW blkT 5 [] (.app (.const ["K"] []) tE)) = 100 ∧
    outcome (checkPos exW blkT 5 [] (.app (.const ["Neg"] []) tE)) = Err.nonPositive.code ∧
    outcome (checkPos exO blkT 5 [] (.app (.const ["K"] []) tE)) = Err.nonValid.code := by
  decide

/-- A positivity check that skips `whnf` rejects `K T` and misreports `Neg T`. -/
theorem noWhnf_refuted :
    outcome (checkPosNoWhnf exW blkT 5 [] (.app (.const ["K"] []) tE)) = Err.nonValid.code ∧
    outcome (checkPosNoWhnf exW blkT 5 [] (.app (.const ["Neg"] []) tE)) = Err.nonValid.code := by
  decide

unseal Formalization.Kernel.LevelGeq.isGeq Formalization.Kernel.LevelGeq.normalize Formalization.Kernel.LevelGeq.normLt in
/-- With parameter `α : Type`: `(α : Type) → T α` passes; `(α : Prop) → T α` fails the
parameter check; `T Nat` after the parameter and `Nat` are invalid results. -/
theorem wrongParam_rejected :
    outcome (checkCtor exO blkP false 5 0 [] ⟨["T", "mk"], .pi type0 (.app tE (.bvar 0))⟩) = 100 ∧
    outcome (checkCtor exO blkP false 5 0 [] ⟨["T", "mk"], .pi (.sort .zero) (.app tE (.bvar 0))⟩) =
      Err.ctorParam.code := by
  decide

unseal Formalization.Kernel.LevelGeq.isGeq Formalization.Kernel.LevelGeq.normalize Formalization.Kernel.LevelGeq.normLt in
theorem wrongResult_rejected :
    outcome (checkCtor exO blkP false 5 0 [] ⟨["T", "mk"], .pi type0 (.app tE natE)⟩) =
      Err.badReturn.code ∧
    outcome (checkCtor exO blkP false 5 0 [] ⟨["T", "mk"], .pi type0 natE⟩) = Err.badReturn.code := by
  decide

unseal Formalization.Kernel.LevelGeq.isGeq Formalization.Kernel.LevelGeq.normalize Formalization.Kernel.LevelGeq.normLt in
/-- lean4#2125: an index may not mention the block. `T Nat` passes, `T (T Nat)` does not. -/
theorem indexOcc_rejected :
    outcome (checkCtor exO blkI false 5 0 [] ⟨["T", "mk"], .app tE natE⟩) = 100 ∧
    outcome (checkCtor exO blkI false 5 0 [] ⟨["T", "mk"], .app tE (.app tE natE)⟩) =
      Err.badReturn.code := by
  decide

unseal Formalization.Kernel.LevelGeq.isGeq Formalization.Kernel.LevelGeq.normalize Formalization.Kernel.LevelGeq.normLt in
/-- The free-variable check makes "exactly the parameters" true: the constructor type `T α`,
with the parameter's free variable and no binder, is rejected; without the check it passes. -/
theorem noFVarCheck_refuted :
    outcome (checkCtor exO blkP false 5 0 [] ⟨["T", "mk"], .app tE (.fvar 0)⟩) = Err.fvar.code ∧
    outcome (checkCtorNoFVar exO blkP false 5 0 ⟨["T", "mk"], .app tE (.fvar 0)⟩) = 100 := by
  decide

unseal Formalization.Kernel.LevelGeq.isGeq Formalization.Kernel.LevelGeq.normalize Formalization.Kernel.LevelGeq.normLt in
/-- Mutual types in `Type` and `Prop` are rejected; `Sort (max u 0)` and `Sort u` are accepted,
being equal under every assignment. -/
theorem mutualSorts_rejected :
    outcome (checkInductiveTypes exO 5 ⟨[], 0, [⟨exT, type0, []⟩, ⟨exU, .sort .zero, []⟩], false⟩) =
      Err.universe.code := by
  decide

unseal Formalization.Kernel.LevelGeq.isGeq Formalization.Kernel.LevelGeq.normalize Formalization.Kernel.LevelGeq.normLt in
theorem mutualEquiv_accepted :
    outcome (checkInductiveTypes exO 5
      ⟨[0], 0, [⟨exT, .sort (.max (.param 0) .zero), []⟩, ⟨exU, .sort (.param 0), []⟩], false⟩) = 100 := by
  decide

end Formalization.Kernel.InductivePositivity
