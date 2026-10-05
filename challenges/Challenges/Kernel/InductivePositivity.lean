/-
Challenge for Formalization/Kernel/InductivePositivity.lean (draft node for the declaration-time
checks of inductive.cpp at 470d5ce: `check_inductive_types`, `check_constructors`,
`check_positivity`, `is_valid_ind_app`, `is_rec_argument`).

Written from the solution's source and kept identical to it in every definition: the state and
oracles (`Local`, `Ctx`, `Oracles`, `Err`, `Ctor`, `IndType`, `Decl`, `Block`), the mirror
(`lget`, `hasIndOcc`, `isFVarId`, `paramsOk`, `isConstAt`, `validIndAppAt`, `findIdx`,
`validIndApp`, `isPi`, `mkLocal`, `checkPos`, `isRecArg`, `ensureSort`, `ensureType`, `withWhnf`,
`typeLoop`, `checkType`, `restTypes`, `checkInductiveTypes`, `ctorLoop`, `checkCtor`, `ctorsLoop`,
`checkConstructors`, `checkDecl`), the specification (`Dir`, `OccAt`, `Occurs`, `ValidIndAppAt`,
`StrictlyPositive`, `PositivePath`, `codAt`, `PositivePositions`, `GoodSubst`, `WhnfEnd`,
`ParamsTele`, `FieldsTele`, `ParamsMade`, `ParamsMatch`, `Indices`, `LaterTypeOK`, `Pairwise2`),
and the wrong mirrors and concrete blocks of the examples. Every definition is compared in full by
comparator, none is a hole, and none derives an instance. The statements are the solution's, with
`sorry` proofs; the solution's auxiliary lemmas are not restated.

The claims: `check_positivity` accepts exactly the strictly positive field types (textbook
definition, conversion read as `whnf`), and without reduction exactly the types whose every
occurrence of the block is in strictly positive position; `is_rec_argument` answers the unique
type whose valid application ends the `whnf` telescope; an accepted constructor takes exactly
the parameters first and returns a valid application of its own type; an accepted mutual block
shares parameters up to `is_def_eq` and one result level under every assignment; the
non-degeneracy examples.
-/
import Challenges.Kernel.Whnf
import Challenges.Kernel.DeBruijn
import Challenges.Kernel.InductiveElim
import Challenges.Kernel.LevelNormalize

namespace Formalization.Kernel.InductivePositivity

open Formalization.Kernel.Level (Level eval)

open Formalization.Kernel.Expr (Expr Name)

open Formalization.Kernel.Expr.Expr (getAppFn getAppArgs mkAppN anyConst anyFVar)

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

/-- `has_ind_occ` is exactly the occurrence relation. -/
theorem hasIndOcc_iff (B : Block) : ∀ t : Expr, hasIndOcc B t = true ↔ Occurs B t :=
  sorry

/-- `is_valid_ind_app(t, i)` decides `ValidIndAppAt`. -/
theorem validIndAppAt_iff (B : Block) (t : Expr) (i : Nat) :
    validIndAppAt B t i = true ↔ ValidIndAppAt B t i :=
  sorry

/-- `is_valid_ind_app(t)` finds a type exactly when `t` is a valid application of one. -/
theorem validIndApp_some_iff (B : Block) (t : Expr) :
    (∃ i, validIndApp B t = some i) ↔ ∃ i, ValidIndAppAt B t i :=
  sorry

/-! ## (a) `check_positivity` decides strict positivity -/

theorem checkPos_mono (O : Oracles) (B : Block) :
    ∀ {n m : Nat} {Γ : Ctx} {t : Expr}, n ≤ m → checkPos O B n Γ t = .ok () → checkPos O B m Γ t = .ok () :=
  sorry

/-- `check_positivity` accepts exactly the strictly positive field types. -/
theorem checkPos_iff (O : Oracles) (B : Block) (Γ : Ctx) (t : Expr) :
    (∃ n, checkPos O B n Γ t = .ok ()) ↔ StrictlyPositive O B Γ t :=
  sorry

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

theorem occAt_subst {B : Block} : ∀ (e : Expr) {σ : Nat → Expr}, GoodSubst B σ →
    ∀ p, OccAt B (subst σ e) p ↔ OccAt B e p :=
  sorry

theorem validAt_subst {B : Block} {σ : Nat → Expr} (hσ : GoodSubst B σ) (e : Expr) (i : Nat) :
    ValidIndAppAt B (subst σ e) i ↔ ValidIndAppAt B e i :=
  sorry

/-- Without reduction, `check_positivity` accepts exactly the terms whose every occurrence of a
block type is in strictly positive position: reached through Pi codomains only, at the head of a
valid application. The fresh variables must not be parameters. -/
theorem checkPos_stable_iff (O : Oracles) (B : Block) (hW : ∀ Γ e, O.whnf Γ e = some e)
    (hF : ∀ Γ, ∀ p ∈ B.params, O.fresh Γ ≠ p.id) (Γ : Ctx) (t : Expr) :
    (∃ n, checkPos O B n Γ t = .ok ()) ↔ PositivePositions B t :=
  sorry

/-! ## `is_rec_argument` -/

/-- `t` reaches `e` by `whnf` and opening Pis with fresh locals, and `e` is not a Pi. -/
inductive WhnfEnd (O : Oracles) : Ctx → Expr → Ctx → Expr → Prop where
  | pi {Γ Γ' : Ctx} {t A b e : Expr} : O.whnf Γ t = some (.pi A b) →
      WhnfEnd O (⟨O.fresh Γ, O.annot A⟩ :: Γ) (instantiate b 0 [.fvar (O.fresh Γ)]) Γ' e →
      WhnfEnd O Γ t Γ' e
  | stop {Γ : Ctx} {t e : Expr} : O.whnf Γ t = some e → isPi e = false → WhnfEnd O Γ t Γ e

/-- With distinct type names, a term is a valid application of at most one type. -/
theorem validIndAppAt_unique {B : Block} (hn : B.names.Nodup) {t : Expr} {i j : Nat}
    (hi : ValidIndAppAt B t i) (hj : ValidIndAppAt B t j) : i = j :=
  sorry

/-- `is_rec_argument` opens the `whnf` telescope and answers the type of which its end is a valid
application, or none if there is none. -/
theorem isRecArg_sound (O : Oracles) (B : Block) :
    ∀ {n : Nat} {Γ : Ctx} {t : Expr} {r : Option Nat}, isRecArg O B n Γ t = some r →
      ∃ Γ' e, WhnfEnd O Γ t Γ' e ∧ (∀ i, r = some i → ValidIndAppAt B e i) ∧
        (r = none → ∀ i, ¬ ValidIndAppAt B e i) :=
  sorry

/-! ## Free variables under opening -/

/-- Every substituted term has no free variable but possibly `x`. -/
def OnlyFVar (x : Nat) (σ : Nat → Expr) : Prop := ∀ (q : Nat → Bool) i, anyFVar q (σ i) = true → q x = true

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

/-- (b) An accepted constructor of type `idx` takes exactly the block's parameters first, each
binder's domain `is_def_eq` to the parameter's type; its other binders are fields in the right
universe and strictly positive; and its end, opened with the parameters and fresh locals, is
`I params indices` for the type `I` it belongs to, with no block type in the indices. -/
theorem checkCtor_sound (O : Oracles) (B : Block) (uns : Bool) (fuel idx : Nat) (found : List Name)
    (c : Ctor) (hnd : (B.params.map (·.id)).Nodup) (h : checkCtor O B uns fuel idx found c = .ok ()) :
    found.contains c.name = false ∧ O.nameOk c.name = true ∧ hasFVar c.type = false ∧
      O.check c.type = true ∧
      ∃ t r, ParamsTele O B.params.reverse B.params c.type t ∧
        FieldsTele O B uns B.params.reverse t r ∧ ValidIndAppAt B r idx :=
  sorry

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
        Pairwise2 (LaterTypeOK O B.params B.result) Ts ks :=
  sorry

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

/-- `(T → Nat) → T`: the field `T → Nat` has `T` in a Pi domain. `check_positivity` rejects it
as non-positive, and so does the whole constructor check; `(Nat → T) → T` passes. -/
theorem negCtor_rejected :
    outcome (checkPos exO blkT 5 [] (.pi tE natE)) = Err.nonPositive.code ∧
    outcome (checkCtor exO blkT false 5 0 [] ⟨["T", "mk"], .pi (.pi tE natE) tE⟩) =
      Err.nonPositive.code ∧
    outcome (checkCtor exO blkT false 5 0 [] ⟨["T", "mk"], .pi (.pi natE tE) tE⟩) = 100 :=
  sorry

/-- A positivity check that ignores Pi domains accepts the field `T → Nat`. -/
theorem ignoreDomains_refuted :
    outcome (checkPosNoDom exO blkT 5 [] (.pi tE natE)) = 100 :=
  sorry

/-- `whnf` matters: with TB-K-WHNF's mirror, `K T` (which unfolds to `Nat`) is accepted and
`Neg T` (which unfolds to `T → Nat`) is rejected as non-positive; without reduction both are
rejected as invalid occurrences. -/
theorem checkPos_whnf_matters :
    outcome (checkPos exW blkT 5 [] (.app (.const ["K"] []) tE)) = 100 ∧
    outcome (checkPos exW blkT 5 [] (.app (.const ["Neg"] []) tE)) = Err.nonPositive.code ∧
    outcome (checkPos exO blkT 5 [] (.app (.const ["K"] []) tE)) = Err.nonValid.code :=
  sorry

/-- A positivity check that skips `whnf` rejects `K T` and misreports `Neg T`. -/
theorem noWhnf_refuted :
    outcome (checkPosNoWhnf exW blkT 5 [] (.app (.const ["K"] []) tE)) = Err.nonValid.code ∧
    outcome (checkPosNoWhnf exW blkT 5 [] (.app (.const ["Neg"] []) tE)) = Err.nonValid.code :=
  sorry

/-- With parameter `α : Type`: `(α : Type) → T α` passes; `(α : Prop) → T α` fails the
parameter check; `T Nat` after the parameter and `Nat` are invalid results. -/
theorem wrongParam_rejected :
    outcome (checkCtor exO blkP false 5 0 [] ⟨["T", "mk"], .pi type0 (.app tE (.bvar 0))⟩) = 100 ∧
    outcome (checkCtor exO blkP false 5 0 [] ⟨["T", "mk"], .pi (.sort .zero) (.app tE (.bvar 0))⟩) =
      Err.ctorParam.code :=
  sorry

theorem wrongResult_rejected :
    outcome (checkCtor exO blkP false 5 0 [] ⟨["T", "mk"], .pi type0 (.app tE natE)⟩) =
      Err.badReturn.code ∧
    outcome (checkCtor exO blkP false 5 0 [] ⟨["T", "mk"], .pi type0 natE⟩) = Err.badReturn.code :=
  sorry

/-- lean4#2125: an index may not mention the block. `T Nat` passes, `T (T Nat)` does not. -/
theorem indexOcc_rejected :
    outcome (checkCtor exO blkI false 5 0 [] ⟨["T", "mk"], .app tE natE⟩) = 100 ∧
    outcome (checkCtor exO blkI false 5 0 [] ⟨["T", "mk"], .app tE (.app tE natE)⟩) =
      Err.badReturn.code :=
  sorry

/-- The free-variable check makes "exactly the parameters" true: the constructor type `T α`,
with the parameter's free variable and no binder, is rejected; without the check it passes. -/
theorem noFVarCheck_refuted :
    outcome (checkCtor exO blkP false 5 0 [] ⟨["T", "mk"], .app tE (.fvar 0)⟩) = Err.fvar.code ∧
    outcome (checkCtorNoFVar exO blkP false 5 0 ⟨["T", "mk"], .app tE (.fvar 0)⟩) = 100 :=
  sorry

/-- Mutual types in `Type` and `Prop` are rejected; `Sort (max u 0)` and `Sort u` are accepted,
being equal under every assignment. -/
theorem mutualSorts_rejected :
    outcome (checkInductiveTypes exO 5 ⟨[], 0, [⟨exT, type0, []⟩, ⟨exU, .sort .zero, []⟩], false⟩) =
      Err.universe.code :=
  sorry

theorem mutualEquiv_accepted :
    outcome (checkInductiveTypes exO 5
      ⟨[0], 0, [⟨exT, .sort (.max (.param 0) .zero), []⟩, ⟨exU, .sort (.param 0), []⟩], false⟩) = 100 :=
  sorry

end Formalization.Kernel.InductivePositivity
