/-
The typing rules of `infer_type_core` (src/kernel/type_checker.cpp at 470d5ce, lines 62-83 and
93-372), on the term mirror of Formalization/Kernel/Expr.lean, with the de Bruijn operations of
Formalization/Kernel/DeBruijn.lean and the universe instantiation of LevelInst.lean.

What is mirrored. The dispatch of `infer_type_core` (its loose-bound-variable guard included) and
each rule: `infer_fvar`, `infer_constant` (the level-count check, the safety and `check_level`
checks, `instantiate_type_lparams`), `infer_lambda`, `infer_pi` (with `mk_imax`), `infer_app` in
both of its paths, `infer_let`, `infer_proj` (structure, field index, parameters, earlier fields
through `mk_proj`, the Prop restrictions), `infer_lit`, the `MData` and `Sort` cases,
`ensure_sort_core`, `ensure_pi_core`, `is_prop`, and `local_ctx::mk_binding` as `mk_pi` uses it.
`whnf` and `is_def_eq` are oracles (`Checker.whnf`, `Checker.isDefEq`); so are the environment,
the checker's safety mode and level parameters, and the Nat literal size guard.

The kernel is mirrored twice. `Derive` is a big-step relation with one rule per code path: a
term has type `T` in a mode iff a derivation exists; a thrown exception, a panic and
non-termination all mean no derivation. `inferF` is an executable mirror with fuel, used by
tests/InferDiff.lean against the compiled kernel; `inferF_sound` proves every answer it gives is
derivable, so the test exercises the relation the theorems are about.

What is proved.
(a) Each rule returns exactly its documented type: the `_iff` characterizations, with
    `derive_det` (the relation is a function). `fvar_iff`, `lit_iff`, `sort_iff`, `const_iff`
    (`instantiate_type_lparams` at the given levels), `mdata_iff`. Pi: `pi_one_iff` gives
    `Sort (mk_imax l₁ l₂)` for one binder, `pi_sort` the right fold of `mk_imax` for any
    telescope. App: `app_check_iff` (checking) and `app_only_type` (infer-only) give the codomain
    instantiated with the argument. Lambda: `lam_one_iff`, the Pi over the same domain of the
    opened body's type with the fresh variable abstracted (`mkBinding_one_pi`). Let:
    `let_one_iff` and `let_type`, a `let` around the abstracted body type when it uses the
    variable, the body type with the value substituted when it does not; either way its zeta step
    is the body type instantiated with the value. Proj: `proj_inv`, the domain left after the
    parameters (`paramsLoop`) and the projections of the earlier dependent fields (`fields`) are
    substituted. `isProp_iff`.
(b) In checking mode (`infer_only = false`) each rule performs its checks, read off the same
    lemmas: the argument's type is `is_def_eq` to the domain (`app_check_iff`), lambda and let
    binder types have sorts as types and the let value's type is `is_def_eq` to the declared type
    (`lam_one_iff`, `let_one_iff`), constants pass the level count, safety and `check_level`
    (`const_iff`), sorts pass `check_level` (`sort_iff`).
(c) `infer_only = true` skips exactly those checks and nothing else: `derive_only` and
    `check_infer_only` (whatever checking mode derives, infer-only mode derives, with the same
    type, by `derive_det` the only one), and per rule the converse given the skipped checks
    (`app_check_of_only`, `const_check_of_only`, `sort_check_of_only`; for lambda and let the
    `_iff` lemmas show the check as the only difference). Two checks are not skipped: the level
    count of a constant and the domain sorts of a Pi (needed for the level) are made in both
    modes. The infer-only application path is a different algorithm (one pass over the spine,
    never inferring the arguments, instantiating in batches); its agreement is `appOnly_snoc`.
(d) Closed in, closed out: `derive_closed`, given a closed context, closed constant types and a
    `whnf` that keeps terms closed.

Non-degeneracy, on a concrete checker (`exC`): `imax` against `max` (`pi_imax_example`), argument
order (`app_order_example`), a skipped argument check (`skip_arg_check_example`), the level count
in infer-only mode (`const_count_example`), a dependent projection (`proj_example`).

Modelling. Fresh free variables are `Checker.fresh Γ`, a function of the local context; the
kernel draws them from one name generator per checker (TB-K-FVARCACHE), so its names depend on
the history. Every name the rules create is abstracted again by `mk_binding` before a type is
returned, so the returned types do not mention them when they are fresh; the differential test
compares returned types. Free-variable identifiers are `Nat`, the local context is a list
searched from the newest declaration. Binder names and binder information are dropped (the term
mirror has none). Literals are Nat literals; string literals are not modelled (`lit_type` of a
string literal is `String`). The inference cache (`m_infer_type`) is not mirrored: TB-K-FVARCACHE
proves the cached answers equal the uncached ones under its hypotheses. `instantiate_lparams` is
mirrored without its `has_param_univ` shortcuts. `get_local_decl` in `mk_binding` on an unknown
name is unreachable (the rules declare every name they abstract) and is mirrored as no binder.
`to_proj_idx`'s 32-bit bound is the premise `idx < 2^32`. Metavariables are omitted.

No theorem here reaches `omega`, `Nat.gcd`, `Lean.Syntax` or `LawfulGetElem`
(tests/KernelExposure.lean).

Crux record (CONTRACT.md). Hard step: the infer-only application path agrees with the checking
path although it never infers the arguments and instantiates the codomain in batches, `whnf`-ing
only when the pending type is not syntactically a Pi. Disposition: proved (`appOnly_snoc`,
`derive_only`), with no hypothesis on `whnf` or `is_def_eq`: the two paths hand `whnf` the same
terms, because instantiation commutes with peeling a Pi (`instRev_pi`) and batch instantiation is
successive one-argument instantiation (`instantiate_up`). Second: the loose-variable bookkeeping of
the telescopes. Disposition: proved for closedness (`derive_closed`) through DeBruijn's range
lemmas. That `mk_pi` gives back the original binder types is proved for one binder
(`lam_one_iff`); for a telescope it is DeBruijn's `abstract_instantiateRev`, which needs distinct
fresh names (TB-K-FVARCACHE), and is not restated here.
-/
import Formalization.Kernel.DeBruijn
import Formalization.Kernel.LevelInst

namespace Formalization.Kernel.Infer

open Formalization.Kernel.Level (Level normalizesToZero)
open Formalization.Kernel.Expr (Expr Name)
open Formalization.Kernel.Expr.Expr (mkAppN getAppFn getAppArgs)
open Formalization.Kernel.DeBruijn (range instantiate instantiateRev abstract lower hasLooseBVar
  instantiateRev_eq instantiate_zero instantiateRev_eq_instantiate instSubst instSubst_zero subst_congr
  subst_bvar subst_subst subst_rename reverse_append' len_append drop_left range_binder range_let
  range_instantiate_closed range_instantiateRev_closed range_instantiate range_abstract
  lower_eq_instantiate mem_nth max_le_of len_map
  cheapBeta nth fvars subst scons up rename)
open Formalization.Kernel.LevelGeq (mkImax mkMax2)
open Formalization.Kernel.LevelInst (instantiateK)

/-! ## The checker's state and oracles -/

/-- A local declaration (`local_decl`): identifier, type, and value for a `let` variable. -/
structure Decl where
  id : Nat
  type : Expr
  value : Option Expr

/-- The local context, newest declaration first. -/
abbrev LCtx := List Decl

/-- `local_ctx::find_local_decl`. -/
def find : LCtx → Nat → Option Decl
  | [], _ => none
  | d :: Γ, x => if d.id == x then some d else find Γ x

/-- What `infer_proj` reads from an `inductive_val`. -/
structure IndInfo where
  nparams : Nat
  nindices : Nat
  ctors : List Name

/-- What inference reads from a `constant_info`. `isPartial` is "a definition whose safety is
`partial`"; `ind` is present for an inductive type. -/
structure ConstInfo where
  lparams : List Nat
  type : Expr
  isUnsafe : Bool
  isPartial : Bool
  ind : Option IndInfo

/-- `definition_safety`, the checker's mode. -/
inductive Safety where
  | unsafeOk
  | safe
  | partialOk

/-- The checker: environment, configuration, and the oracles. -/
structure Checker where
  /-- `env().get`; `none` throws. -/
  env : Name → Option ConstInfo
  /-- `m_definition_safety`. -/
  safety : Safety
  /-- `m_lparams`: `none` for `check_ignore_undefined_universes` (what `Kernel.check` calls). -/
  lparams : Option (List Nat)
  /-- `check_nat_size` on a literal (`LEAN_NAT_MAX_SIZE`). -/
  natOK : Nat → Bool
  /-- `whnf`, in the current local context. -/
  whnf : LCtx → Expr → Expr
  /-- `is_def_eq`, in the current local context, with the `m_eager_reduce` flag. -/
  isDefEq : LCtx → Bool → Expr → Expr → Bool
  /-- The fresh identifier `mk_local_decl` draws. -/
  fresh : LCtx → Nat

/-! ## Auxiliary functions -/

/-- `get_undef_param(l, ps)` finds something: a parameter of `l` outside `ps`. -/
def undefParam (ps : List Nat) : Level → Bool
  | .zero => false
  | .succ l => undefParam ps l
  | .max a b | .imax a b => undefParam ps a || undefParam ps b
  | .param n => !ps.contains n

/-- `check_level` passes. -/
def checkLevel (C : Checker) (l : Level) : Bool :=
  match C.lparams with
  | none => true
  | some ps => !undefParam ps l

/-- The two safety tests of `infer_constant` pass. -/
def safetyOK (C : Checker) (info : ConstInfo) : Bool :=
  let unsafeBad := info.isUnsafe && (match C.safety with | .unsafeOk => false | _ => true)
  let partialBad := info.isPartial && (match C.safety with | .safe => true | _ => false)
  !unsafeBad && !partialBad

/-- `instantiate_lparams(e, ps, ls)` (instantiate.cpp 232-246), without the shortcuts. -/
def instLevels (ps : List Nat) (ls : List Level) : Expr → Expr
  | .sort l => .sort (instantiateK ps ls l)
  | .const n us => .const n (us.map (instantiateK ps ls))
  | .app f a => .app (instLevels ps ls f) (instLevels ps ls a)
  | .lam t b => .lam (instLevels ps ls t) (instLevels ps ls b)
  | .pi t b => .pi (instLevels ps ls t) (instLevels ps ls b)
  | .letE t v b => .letE (instLevels ps ls t) (instLevels ps ls v) (instLevels ps ls b)
  | .mdata e => .mdata (instLevels ps ls e)
  | .proj s i e => .proj s i (instLevels ps ls e)
  | e => e

/-- `instantiate_type_lparams(info, ls)` (instantiate.cpp 248-254), after its length check. -/
def instType (info : ConstInfo) (ls : List Level) : Expr :=
  if ls.isEmpty then info.type else instLevels info.lparams ls info.type

/-- `lit_type` of a Nat literal. -/
def natType : Expr := .const ["Nat"] []

/-- `is_eager_reduce`: `eagerReduce _ _`. -/
def isEagerReduce (a : Expr) : Bool :=
  match getAppFn a with
  | .const n _ => n == ["eagerReduce"] && (getAppArgs a).length == 2
  | _ => false

/-- `ensure_sort_core`: the level of `e` if it is a sort, else of its `whnf` if that is. -/
def ensureSort (C : Checker) (Γ : LCtx) (e : Expr) : Option Level :=
  match e with
  | .sort l => some l
  | _ => match C.whnf Γ e with
    | .sort l => some l
    | _ => none

/-- `ensure_pi_core`: domain and body of `e` if it is a Pi, else of its `whnf` if that is. -/
def ensurePi (C : Checker) (Γ : LCtx) (e : Expr) : Option (Expr × Expr) :=
  match e with
  | .pi d b => some (d, b)
  | _ => match C.whnf Γ e with
    | .pi d b => some (d, b)
    | _ => none

/-- The binder loop of `local_ctx::mk_binding` (local_ctx.cpp 94-117), from `fvars[i-1]` down. -/
def mkBindingLoop (isLam rdl : Bool) (Γ : LCtx) (fv : List Nat) : Nat → Expr → Expr
  | 0, r => r
  | i + 1, r =>
    let r' := match find Γ (nth 0 fv i) with
      | some ⟨_, ty, some v⟩ =>
        if !rdl || hasLooseBVar r 0 then .letE (abstract ty (fv.take i)) (abstract v (fv.take i)) r
        else lower r 1 1
      | some ⟨_, ty, none⟩ =>
        if isLam then .lam (abstract ty (fv.take i)) r else .pi (abstract ty (fv.take i)) r
      | none => r
    mkBindingLoop isLam rdl Γ fv i r'

/-- `mk_binding<is_lambda>(fvars, b, remove_dead_let)`; `mk_pi` is `isLam = false`. -/
def mkBinding (isLam rdl : Bool) (Γ : LCtx) (fv : List Nat) (b : Expr) : Expr :=
  mkBindingLoop isLam rdl Γ fv fv.length (abstract b fv)

/-- `args[j], …, args[i-1]`, the buffer `instantiate_rev(f_type, i-j, args.data()+j)` reads. -/
def slice (args : List Expr) (j i : Nat) : List Expr := (args.drop j).take (i - j)

/-- The loop of the infer-only path of `infer_app` (type_checker.cpp 189-202), over the
arguments still to process, with the pending type, `i` and `j`. -/
def appLoop (C : Checker) (Γ : LCtx) (args : List Expr) : List Expr → Expr → Nat → Nat → Option (Expr × Nat)
  | [], fT, _, j => some (fT, j)
  | _ :: rest, fT, i, j =>
    match fT with
    | .pi _ b => appLoop C Γ args rest b (i + 1) j
    | _ =>
      match ensurePi C Γ (instantiateRev fT (slice args j i)) with
      | some (_, b) => appLoop C Γ args rest b (i + 1) i
      | none => none

/-- The infer-only path of `infer_app`, given the type of the head. -/
def appOnlyType (C : Checker) (Γ : LCtx) (args : List Expr) (F : Expr) : Option Expr :=
  match appLoop C Γ args args F 0 0 with
  | some (fT, j) => some (instantiateRev fT (slice args j args.length))
  | none => none

/-- The parameter loop of `infer_proj` (type_checker.cpp 270-275). -/
def paramsLoop (C : Checker) (Γ : LCtx) (args : List Expr) : Nat → Nat → Expr → Option Expr
  | 0, _, r => some r
  | k + 1, i, r =>
    match C.whnf Γ r with
    | .pi _ b => paramsLoop C Γ args k (i + 1) (instantiate b 0 [nth (.bvar 0) args i])
    | _ => none

/-! ## The rules, as a relation -/

/-- The judgments: `infer Γ m e T` is `infer_type_core(e, m) = T` in context `Γ` (`m` is
`infer_only`); `lam`, `pi`, `letE` are the telescope loops of `infer_lambda`, `infer_pi`,
`infer_let` with the free variables opened so far; `fields` is the field loop of `infer_proj`;
`isProp Γ e b` is `is_prop(e) = b`. The last argument of each is the output. -/
inductive Goal where
  | infer (Γ : LCtx) (m : Bool) (e T : Expr)
  | lam (Γ : LCtx) (m : Bool) (fv : List Nat) (e T : Expr)
  | pi (Γ : LCtx) (m : Bool) (fv : List Nat) (us : List Level) (e T : Expr)
  | letE (Γ : LCtx) (m : Bool) (fv : List Nat) (e T : Expr)
  | fields (Γ : LCtx) (pt : Bool) (I : Name) (c : Expr) (i idx : Nat) (r out : Expr)
  | isProp (Γ : LCtx) (e : Expr) (b : Bool)

/-- One rule per code path of `infer_type_core` and the functions it calls. -/
inductive Derive (C : Checker) : Goal → Prop where
  /-- `infer_lit`: a Nat literal within the size guard has type `Nat`. -/
  | lit {Γ m n} : C.natOK n = true → Derive C (.infer Γ m (.lit n) natType)
  /-- `MData`: the type of the wrapped term. -/
  | mdata {Γ m e T} : range e = 0 → Derive C (.infer Γ m e T) → Derive C (.infer Γ m (.mdata e) T)
  /-- `infer_fvar`: the declared type. -/
  | fvar {Γ m x d} : find Γ x = some d → Derive C (.infer Γ m (.fvar x) d.type)
  /-- `Sort`, infer-only: no `check_level`. -/
  | sortOnly {Γ l} : Derive C (.infer Γ true (.sort l) (.sort (.succ l)))
  /-- `Sort`, checking. -/
  | sortCheck {Γ l} : checkLevel C l = true → Derive C (.infer Γ false (.sort l) (.sort (.succ l)))
  /-- `infer_constant`, infer-only: the level count is still checked. -/
  | constOnly {Γ n ls info} : C.env n = some info → info.lparams.length = ls.length →
      Derive C (.infer Γ true (.const n ls) (instType info ls))
  /-- `infer_constant`, checking: level count, safety, `check_level` of every level. -/
  | constCheck {Γ n ls info} : C.env n = some info → info.lparams.length = ls.length →
      safetyOK C info = true → ls.all (checkLevel C) = true →
      Derive C (.infer Γ false (.const n ls) (instType info ls))
  /-- `infer_lambda`: run the telescope loop from no free variables. -/
  | lam {Γ m t b T} : range (.lam t b) = 0 → Derive C (.lam Γ m [] (.lam t b) T) →
      Derive C (.infer Γ m (.lam t b) T)
  /-- One binder of `infer_lambda`, infer-only: open it, no check. -/
  | lamStepOnly {Γ fv t b T} :
      Derive C (.lam (⟨C.fresh Γ, instantiateRev t (fvars fv), none⟩ :: Γ) true (fv ++ [C.fresh Γ]) b T) →
      Derive C (.lam Γ true fv (.lam t b) T)
  /-- One binder of `infer_lambda`, checking: the domain's type is a sort. -/
  | lamStepCheck {Γ fv t b T S l} :
      Derive C (.infer Γ false (instantiateRev t (fvars fv)) S) → ensureSort C Γ S = some l →
      Derive C (.lam (⟨C.fresh Γ, instantiateRev t (fvars fv), none⟩ :: Γ) false (fv ++ [C.fresh Γ]) b T) →
      Derive C (.lam Γ false fv (.lam t b) T)
  /-- End of `infer_lambda`: infer the opened body, `cheap_beta_reduce`, `mk_pi`. -/
  | lamEnd {Γ m fv e R} : (∀ t b, e ≠ .lam t b) →
      Derive C (.infer Γ m (instantiateRev e (fvars fv)) R) →
      Derive C (.lam Γ m fv e (mkBinding false false Γ fv (cheapBeta R)))
  /-- `infer_pi`: run the telescope loop. -/
  | pi {Γ m t b T} : range (.pi t b) = 0 → Derive C (.pi Γ m [] [] (.pi t b) T) →
      Derive C (.infer Γ m (.pi t b) T)
  /-- One binder of `infer_pi`, in both modes: the domain's type is a sort, its level kept. -/
  | piStep {Γ m fv us t b T S l} :
      Derive C (.infer Γ m (instantiateRev t (fvars fv)) S) → ensureSort C Γ S = some l →
      Derive C (.pi (⟨C.fresh Γ, instantiateRev t (fvars fv), none⟩ :: Γ) m (fv ++ [C.fresh Γ]) (us ++ [l]) b T) →
      Derive C (.pi Γ m fv us (.pi t b) T)
  /-- End of `infer_pi`: the codomain's sort, then `mk_imax` from the last domain out. -/
  | piEnd {Γ m fv us e S l} : (∀ t b, e ≠ .pi t b) →
      Derive C (.infer Γ m (instantiateRev e (fvars fv)) S) → ensureSort C Γ S = some l →
      Derive C (.pi Γ m fv us e (.sort (us.foldr mkImax l)))
  /-- `infer_app`, checking: function type a Pi, argument type `is_def_eq` to its domain. -/
  | appCheck {Γ f a F d b A} : range (.app f a) = 0 →
      Derive C (.infer Γ false f F) → ensurePi C Γ F = some (d, b) →
      Derive C (.infer Γ false a A) → C.isDefEq Γ (isEagerReduce a) A d = true →
      Derive C (.infer Γ false (.app f a) (instantiate b 0 [a]))
  /-- `infer_app`, infer-only: infer the head, walk the spine; the arguments are not inferred. -/
  | appOnly {Γ f a F T} : range (.app f a) = 0 →
      Derive C (.infer Γ true (getAppFn (.app f a)) F) →
      appOnlyType C Γ (getAppArgs (.app f a)) F = some T →
      Derive C (.infer Γ true (.app f a) T)
  /-- `infer_let`: run the telescope loop. -/
  | letIn {Γ m t v b T} : range (.letE t v b) = 0 → Derive C (.letE Γ m [] (.letE t v b) T) →
      Derive C (.infer Γ m (.letE t v b) T)
  /-- One `let` of `infer_let`, infer-only: declare it, no check. -/
  | letStepOnly {Γ fv t v b T} :
      Derive C (.letE (⟨C.fresh Γ, instantiateRev t (fvars fv), some (instantiateRev v (fvars fv))⟩ :: Γ)
        true (fv ++ [C.fresh Γ]) b T) →
      Derive C (.letE Γ true fv (.letE t v b) T)
  /-- One `let` of `infer_let`, checking: the type's type is a sort, the value's type
  `is_def_eq` to it. -/
  | letStepCheck {Γ fv t v b T S l V} :
      Derive C (.infer Γ false (instantiateRev t (fvars fv)) S) → ensureSort C Γ S = some l →
      Derive C (.infer Γ false (instantiateRev v (fvars fv)) V) →
      C.isDefEq Γ false V (instantiateRev t (fvars fv)) = true →
      Derive C (.letE (⟨C.fresh Γ, instantiateRev t (fvars fv), some (instantiateRev v (fvars fv))⟩ :: Γ)
        false (fv ++ [C.fresh Γ]) b T) →
      Derive C (.letE Γ false fv (.letE t v b) T)
  /-- End of `infer_let`: infer the opened body, `cheap_beta_reduce`, `mk_pi` dropping dead lets. -/
  | letEnd {Γ m fv e R} : (∀ t v b, e ≠ .letE t v b) →
      Derive C (.infer Γ m (instantiateRev e (fvars fv)) R) →
      Derive C (.letE Γ m fv e (mkBinding false true Γ fv (cheapBeta R)))
  /-- `infer_proj`. -/
  | proj {Γ m s idx c E I ls info ind k kinfo r pt r' dom b} :
      range c = 0 → idx < 4294967296 →
      Derive C (.infer Γ m c E) →
      getAppFn (C.whnf Γ E) = .const I ls → I = s →
      C.env I = some info → info.ind = some ind → ind.ctors = [k] →
      (getAppArgs (C.whnf Γ E)).length = ind.nparams + ind.nindices →
      C.env k = some kinfo → kinfo.lparams.length = ls.length →
      paramsLoop C Γ (getAppArgs (C.whnf Γ E)) ind.nparams 0 (instType kinfo ls) = some r →
      Derive C (.isProp Γ (C.whnf Γ E) pt) →
      Derive C (.fields Γ pt I c 0 idx r r') →
      C.whnf Γ r' = .pi dom b →
      (pt = true → Derive C (.isProp Γ dom true)) →
      Derive C (.infer Γ m (.proj s idx c) dom)
  /-- End of the field loop. -/
  | fieldsDone {Γ pt I c i idx r} : ¬ i < idx → Derive C (.fields Γ pt I c i idx r r)
  /-- A dependent earlier field: substitute its projection; out of a proof, it must be a proof. -/
  | fieldsDep {Γ pt I c i idx r d b out} : i < idx → C.whnf Γ r = .pi d b → range b ≠ 0 →
      (pt = true → Derive C (.isProp Γ d true)) →
      Derive C (.fields Γ pt I c (i + 1) idx (instantiate b 0 [.proj I i c]) out) →
      Derive C (.fields Γ pt I c i idx r out)
  /-- A non-dependent earlier field: take the body. -/
  | fieldsNonDep {Γ pt I c i idx r d b out} : i < idx → C.whnf Γ r = .pi d b → range b = 0 →
      Derive C (.fields Γ pt I c (i + 1) idx b out) →
      Derive C (.fields Γ pt I c i idx r out)
  /-- `is_prop`: infer (infer-only), `ensure_sort`, `normalizes_to_zero`. -/
  | isProp {Γ e S l} : Derive C (.infer Γ true e S) → ensureSort C Γ S = some l →
      Derive C (.isProp Γ e (normalizesToZero l))

/-! ## The executable mirror -/

mutual
/-- `infer_type_core(e, m)` with fuel; `none` is a thrown exception, a panic, or no fuel. -/
def inferF (C : Checker) : Nat → LCtx → Bool → Expr → Option Expr
  | 0, _, _, _ => none
  | n + 1, Γ, m, e =>
    if range e = 0 then
      match e with
      | .lit v => if C.natOK v then some natType else none
      | .mdata e' => inferF C n Γ m e'
      | .fvar x => match find Γ x with
        | some d => some d.type
        | none => none
      | .sort l => if m then some (.sort (.succ l))
        else if checkLevel C l then some (.sort (.succ l)) else none
      | .const k ls => match C.env k with
        | some info =>
          if info.lparams.length = ls.length then
            if m then some (instType info ls)
            else if safetyOK C info && ls.all (checkLevel C) then some (instType info ls) else none
          else none
        | none => none
      | .lam t b => lamF C n Γ m [] (.lam t b)
      | .pi t b => piF C n Γ m [] [] (.pi t b)
      | .letE t v b => letF C n Γ m [] (.letE t v b)
      | .app f a =>
        if m then
          match inferF C n Γ true (getAppFn (.app f a)) with
          | some F => appOnlyType C Γ (getAppArgs (.app f a)) F
          | none => none
        else
          match inferF C n Γ false f with
          | some F => match ensurePi C Γ F with
            | some (d, b) => match inferF C n Γ false a with
              | some A => if C.isDefEq Γ (isEagerReduce a) A d then some (instantiate b 0 [a]) else none
              | none => none
            | none => none
          | none => none
      | .proj s idx c => projF C n Γ m s idx c
      | .bvar _ => none
    else none

/-- The telescope loop of `infer_lambda`. -/
def lamF (C : Checker) : Nat → LCtx → Bool → List Nat → Expr → Option Expr
  | 0, _, _, _, _ => none
  | n + 1, Γ, m, fv, e =>
    match e with
    | .lam t b =>
      let d := instantiateRev t (fvars fv)
      let Γ' := (⟨C.fresh Γ, d, none⟩ : Decl) :: Γ
      if m then lamF C n Γ' true (fv ++ [C.fresh Γ]) b
      else match inferF C n Γ false d with
        | some S => match ensureSort C Γ S with
          | some _ => lamF C n Γ' false (fv ++ [C.fresh Γ]) b
          | none => none
        | none => none
    | _ => match inferF C n Γ m (instantiateRev e (fvars fv)) with
      | some R => some (mkBinding false false Γ fv (cheapBeta R))
      | none => none

/-- The telescope loop of `infer_pi`. -/
def piF (C : Checker) : Nat → LCtx → Bool → List Nat → List Level → Expr → Option Expr
  | 0, _, _, _, _, _ => none
  | n + 1, Γ, m, fv, us, e =>
    match e with
    | .pi t b =>
      let d := instantiateRev t (fvars fv)
      match inferF C n Γ m d with
      | some S => match ensureSort C Γ S with
        | some l => piF C n ((⟨C.fresh Γ, d, none⟩ : Decl) :: Γ) m (fv ++ [C.fresh Γ]) (us ++ [l]) b
        | none => none
      | none => none
    | _ => match inferF C n Γ m (instantiateRev e (fvars fv)) with
      | some S => match ensureSort C Γ S with
        | some l => some (.sort (us.foldr mkImax l))
        | none => none
      | none => none

/-- The telescope loop of `infer_let`. -/
def letF (C : Checker) : Nat → LCtx → Bool → List Nat → Expr → Option Expr
  | 0, _, _, _, _ => none
  | n + 1, Γ, m, fv, e =>
    match e with
    | .letE t v b =>
      let ty := instantiateRev t (fvars fv)
      let val := instantiateRev v (fvars fv)
      let Γ' := (⟨C.fresh Γ, ty, some val⟩ : Decl) :: Γ
      if m then letF C n Γ' true (fv ++ [C.fresh Γ]) b
      else match inferF C n Γ false ty with
        | some S => match ensureSort C Γ S with
          | some _ => match inferF C n Γ false val with
            | some V => if C.isDefEq Γ false V ty then letF C n Γ' false (fv ++ [C.fresh Γ]) b else none
            | none => none
          | none => none
        | none => none
    | _ => match inferF C n Γ m (instantiateRev e (fvars fv)) with
      | some R => some (mkBinding false true Γ fv (cheapBeta R))
      | none => none

/-- `infer_proj`. -/
def projF (C : Checker) : Nat → LCtx → Bool → Name → Nat → Expr → Option Expr
  | 0, _, _, _, _, _ => none
  | n + 1, Γ, m, s, idx, c =>
    if range c = 0 ∧ idx < 4294967296 then
      match inferF C n Γ m c with
      | some E =>
        match getAppFn (C.whnf Γ E) with
        | .const I ls =>
          if I = s then
            match C.env I with
            | some info => match info.ind with
              | some ind => match ind.ctors with
                | [k] =>
                  if (getAppArgs (C.whnf Γ E)).length = ind.nparams + ind.nindices then
                    match C.env k with
                    | some kinfo =>
                      if kinfo.lparams.length = ls.length then
                        match paramsLoop C Γ (getAppArgs (C.whnf Γ E)) ind.nparams 0 (instType kinfo ls) with
                        | some r => match isPropF C n Γ (C.whnf Γ E) with
                          | some pt => match fieldsF C n Γ pt I c 0 idx r with
                            | some r' => match C.whnf Γ r' with
                              | .pi dom _ =>
                                if pt then
                                  match isPropF C n Γ dom with
                                  | some true => some dom
                                  | _ => none
                                else some dom
                              | _ => none
                            | none => none
                          | none => none
                        | none => none
                      else none
                    | none => none
                  else none
                | _ => none
              | none => none
            | none => none
          else none
        | _ => none
      | none => none
    else none

/-- The field loop of `infer_proj`. -/
def fieldsF (C : Checker) : Nat → LCtx → Bool → Name → Expr → Nat → Nat → Expr → Option Expr
  | 0, _, _, _, _, _, _, _ => none
  | n + 1, Γ, pt, I, c, i, idx, r =>
    if i < idx then
      match C.whnf Γ r with
      | .pi d b =>
        if range b = 0 then fieldsF C n Γ pt I c (i + 1) idx b
        else if pt then
          match isPropF C n Γ d with
          | some true => fieldsF C n Γ pt I c (i + 1) idx (instantiate b 0 [.proj I i c])
          | _ => none
        else fieldsF C n Γ pt I c (i + 1) idx (instantiate b 0 [.proj I i c])
      | _ => none
    else some r

/-- `is_prop`. -/
def isPropF (C : Checker) : Nat → LCtx → Expr → Option Bool
  | 0, _, _ => none
  | n + 1, Γ, e =>
    match inferF C n Γ true e with
    | some S => match ensureSort C Γ S with
      | some l => some (normalizesToZero l)
      | none => none
    | none => none
end

/-! ## The executable mirror answers only derivable types -/

/-- Every answer of the executable mirror, at every fuel, is derivable: `inferF` and its loops
are sound for the relation. -/
theorem sound_all (C : Checker) : ∀ n : Nat,
    (∀ Γ m e T, inferF C n Γ m e = some T → Derive C (.infer Γ m e T)) ∧
    (∀ Γ m fv e T, lamF C n Γ m fv e = some T → Derive C (.lam Γ m fv e T)) ∧
    (∀ Γ m fv us e T, piF C n Γ m fv us e = some T → Derive C (.pi Γ m fv us e T)) ∧
    (∀ Γ m fv e T, letF C n Γ m fv e = some T → Derive C (.letE Γ m fv e T)) ∧
    (∀ Γ m s idx c T, projF C n Γ m s idx c = some T → Derive C (.infer Γ m (.proj s idx c) T)) ∧
    (∀ Γ pt I c i idx r T, fieldsF C n Γ pt I c i idx r = some T → Derive C (.fields Γ pt I c i idx r T)) ∧
    (∀ Γ e b, isPropF C n Γ e = some b → Derive C (.isProp Γ e b))
  | 0 => by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;> simp_all [inferF, lamF, piF, letF, projF, fieldsF, isPropF]
  | n + 1 => by
      obtain ⟨hI, hL, hP, hE, hJ, hF, hB⟩ := sound_all C n
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro Γ m e T h
        simp only [inferF] at h
        split at h
        · next hr =>
          cases e with
          | bvar i => simp at h
          | lit v =>
              simp only at h; split at h
              · next hv => cases h; exact .lit hv
              · cases h
          | mdata e' => exact .mdata hr (hI _ _ _ _ h)
          | fvar x =>
              simp only at h; split at h
              · next d hd => cases h; exact .fvar hd
              · cases h
          | sort l =>
              simp only at h
              cases m
              · simp only [Bool.false_eq_true, ite_false] at h
                split at h
                · next hl => cases h; exact .sortCheck hl
                · cases h
              · simp only [ite_true] at h; cases h; exact .sortOnly
          | const k ls =>
              simp only at h; split at h
              · next info hk =>
                split at h
                · next hlen =>
                  cases m
                  · simp only [Bool.false_eq_true, ite_false] at h
                    split at h
                    · next hc =>
                      cases h
                      rw [Bool.and_eq_true] at hc
                      exact .constCheck hk hlen hc.1 hc.2
                    · cases h
                  · simp only [ite_true] at h; cases h; exact .constOnly hk hlen
                · cases h
              · cases h
          | lam t b => exact .lam hr (hL _ _ _ _ _ h)
          | pi t b => exact .pi hr (hP _ _ _ _ _ _ h)
          | letE t v b => exact .letIn hr (hE _ _ _ _ _ h)
          | proj s idx c => exact hJ _ _ _ _ _ _ h
          | app f a =>
              simp only at h
              cases m
              · simp only [Bool.false_eq_true, ite_false] at h
                split at h
                · next F hf =>
                  split at h
                  · next d b hp =>
                    split at h
                    · next A ha =>
                      split at h
                      · next hd => cases h; exact .appCheck hr (hI _ _ _ _ hf) hp (hI _ _ _ _ ha) hd
                      · cases h
                    · cases h
                  · cases h
                · cases h
              · simp only [ite_true] at h
                split at h
                · next F hf => exact .appOnly hr (hI _ _ _ _ hf) h
                · cases h
        · cases h
      · intro Γ m fv e T h
        simp only [lamF] at h
        split at h
        · next t b =>
          cases m
          · simp only [Bool.false_eq_true, ite_false] at h
            split at h
            · next S hS =>
              split at h
              · next l hl => exact .lamStepCheck (hI _ _ _ _ hS) hl (hL _ _ _ _ _ h)
              · cases h
            · cases h
          · simp only [ite_true] at h
            exact .lamStepOnly (hL _ _ _ _ _ h)
        · next hne =>
          split at h
          · next R hR => cases h; exact .lamEnd hne (hI _ _ _ _ hR)
          · cases h
      · intro Γ m fv us e T h
        simp only [piF] at h
        split at h
        · next t b =>
          split at h
          · next S hS =>
            split at h
            · next l hl => exact .piStep (hI _ _ _ _ hS) hl (hP _ _ _ _ _ _ h)
            · cases h
          · cases h
        · next hne =>
          split at h
          · next S hS =>
            split at h
            · next l hl => cases h; exact .piEnd hne (hI _ _ _ _ hS) hl
            · cases h
          · cases h
      · intro Γ m fv e T h
        simp only [letF] at h
        split at h
        · next t v b =>
          cases m
          · simp only [Bool.false_eq_true, ite_false] at h
            split at h
            · next S hS =>
              split at h
              · next l hl =>
                split at h
                · next V hV =>
                  split at h
                  · next hd => exact .letStepCheck (hI _ _ _ _ hS) hl (hI _ _ _ _ hV) hd (hE _ _ _ _ _ h)
                  · cases h
                · cases h
              · cases h
            · cases h
          · simp only [ite_true] at h
            exact .letStepOnly (hE _ _ _ _ _ h)
        · next hne =>
          split at h
          · next R hR => cases h; exact .letEnd hne (hI _ _ _ _ hR)
          · cases h
      · intro Γ m s idx c T h
        simp only [projF] at h
        split at h
        · next hc =>
          split at h
          · next E hE' =>
            split at h
            · next I ls hW =>
              split at h
              · next hIs =>
                split at h
                · next info hinfo =>
                  split at h
                  · next ind hind =>
                    split at h
                    · next k hk =>
                      split at h
                      · next hlen =>
                        split at h
                        · next kinfo hkinfo =>
                          split at h
                          · next hkl =>
                            split at h
                            · next r hr =>
                              split at h
                              · next pt hpt =>
                                split at h
                                · next r' hr' =>
                                  split at h
                                  · next dom b hw =>
                                    split at h
                                    · next hpt' =>
                                      split at h
                                      · next hdp =>
                                        cases h
                                        exact .proj hc.1 hc.2 (hI _ _ _ _ hE') hW hIs hinfo hind hk hlen hkinfo
                                          hkl hr (hB _ _ _ hpt) (hF _ _ _ _ _ _ _ _ hr') hw
                                          (fun _ => hB _ _ _ hdp)
                                      · cases h
                                    · next hpt' =>
                                      cases h
                                      exact .proj hc.1 hc.2 (hI _ _ _ _ hE') hW hIs hinfo hind hk hlen hkinfo
                                        hkl hr (hB _ _ _ hpt) (hF _ _ _ _ _ _ _ _ hr') hw
                                        (fun h' => absurd h' hpt')
                                  · cases h
                                · cases h
                              · cases h
                            · cases h
                          · cases h
                        · cases h
                      · cases h
                    · cases h
                  · cases h
                · cases h
              · cases h
            · cases h
          · cases h
        · cases h
      · intro Γ pt I c i idx r T h
        simp only [fieldsF] at h
        split at h
        · next hi =>
          split at h
          · next d b hw =>
            split at h
            · next hb => exact .fieldsNonDep hi hw hb (hF _ _ _ _ _ _ _ _ h)
            · next hb =>
              split at h
              · next hpt =>
                split at h
                · next hd => exact .fieldsDep hi hw hb (fun _ => hB _ _ _ hd) (hF _ _ _ _ _ _ _ _ h)
                · cases h
              · next hpt =>
                exact .fieldsDep hi hw hb (fun h' => absurd h' hpt) (hF _ _ _ _ _ _ _ _ h)
          · cases h
        · next hi => cases h; exact .fieldsDone hi
      · intro Γ e b h
        simp only [isPropF] at h
        split at h
        · next S hS =>
          split at h
          · next l hl => cases h; exact .isProp (hI _ _ _ _ hS) hl
          · cases h
        · cases h

/-- What the executable mirror answers is derivable. -/
theorem inferF_sound {C : Checker} {n : Nat} {Γ : LCtx} {m : Bool} {e T : Expr}
    (h : inferF C n Γ m e = some T) : Derive C (.infer Γ m e T) :=
  (sound_all C n).1 Γ m e T h

/-! ## Substitution and list facts for the application spine -/

theorem instantiateRev_nil (e : Expr) : instantiateRev e [] = e := by
  rw [instantiateRev_eq]
  refine (subst_congr e (fun i => ?_)).trans (subst_bvar e)
  exact instSubst_zero [] i

/-- Instantiating a Pi instantiates its body under one binder. -/
theorem instRev_pi (t b : Expr) (vs : List Expr) :
    instantiateRev (.pi t b) vs = .pi (instantiateRev t vs) (subst (up (instSubst 0 vs.reverse)) b) := by
  rw [instantiateRev_eq, instantiateRev_eq]; rfl

/-- Instantiating the body of an instantiated Pi with one more argument is instantiating the
original body with all of them: batch instantiation is successive instantiation. -/
theorem instantiate_up (b a : Expr) (vs : List Expr) :
    instantiate (subst (up (instSubst 0 vs.reverse)) b) 0 [a] = instantiateRev b (vs ++ [a]) := by
  rw [instantiate_zero, subst_subst, instantiateRev_eq]
  refine subst_congr b (fun i => ?_)
  cases i with
  | zero => rw [instSubst_zero, reverse_append']; rfl
  | succ i =>
      show subst (scons [a] .bvar) (rename Nat.succ (instSubst 0 vs.reverse i)) = _
      rw [subst_rename, instSubst_zero, instSubst_zero, reverse_append']
      exact subst_bvar _

theorem take_append_le {α : Type} : ∀ (l l' : List α) (n : Nat), n ≤ l.length → (l ++ l').take n = l.take n
  | _, _, 0, _ => rfl
  | [], _, _ + 1, h => absurd h (Nat.not_succ_le_zero _)
  | x :: l, l', n + 1, h => by
      show x :: (l ++ l').take n = x :: l.take n
      rw [take_append_le l l' n (Nat.le_of_succ_le_succ h)]

theorem take_len {α : Type} : ∀ (l : List α), l.take l.length = l
  | [] => rfl
  | x :: l => by show x :: l.take l.length = x :: l; rw [take_len l]

theorem len_drop {α : Type} : ∀ (l : List α) (j : Nat), (l.drop j).length = l.length - j
  | [], j => by rw [List.drop_nil]; exact (Nat.zero_sub j).symm
  | _ :: _, 0 => rfl
  | _ :: l, j + 1 => by
      show (l.drop j).length = l.length + 1 - (j + 1)
      rw [len_drop l j, Nat.add_sub_add_right]

theorem drop_append_le {α : Type} : ∀ (l l' : List α) (j : Nat), j ≤ l.length → (l ++ l').drop j = l.drop j ++ l'
  | _, _, 0, _ => rfl
  | [], _, _ + 1, h => absurd h (Nat.not_succ_le_zero _)
  | _ :: l, l', j + 1, h => drop_append_le l l' j (Nat.le_of_succ_le_succ h)

/-- The buffers read before the last argument do not see it. -/
theorem slice_append {l l' : List Expr} {j i : Nat} (h : i ≤ l.length) : slice (l ++ l') j i = slice l j i := by
  unfold slice
  by_cases hj : j ≤ l.length
  · rw [drop_append_le l l' j hj, take_append_le _ _ _ (by rw [len_drop]; exact Nat.sub_le_sub_right h j)]
  · have hz : i - j = 0 := Nat.sub_eq_zero_of_le (Nat.le_trans h (Nat.le_of_lt (Nat.lt_of_not_le hj)))
    rw [hz]; rfl

theorem slice_last (l : List Expr) (a : Expr) {j : Nat} (h : j ≤ l.length) :
    slice (l ++ [a]) j (l.length + 1) = slice l j l.length ++ [a] := by
  unfold slice
  rw [drop_append_le l [a] j h, Nat.succ_sub h, ← len_drop l j, take_len]
  show _ = l.drop j ++ [a]
  have := take_len (l.drop j ++ [a])
  rw [len_append] at this
  exact this

theorem slice_single (l : List Expr) (a : Expr) : slice (l ++ [a]) l.length (l.length + 1) = [a] := by
  unfold slice
  rw [drop_left, Nat.add_sub_cancel_left]; rfl

/-! ## The infer-only application path agrees with the checking path -/

/-- The last step of the infer-only loop, on the argument appended last. -/
def appStep (C : Checker) (Γ : LCtx) (args : List Expr) (a : Expr) : Option (Expr × Nat) → Option (Expr × Nat)
  | some (fT, j) => appLoop C Γ (args ++ [a]) [a] fT args.length j
  | none => none

theorem appLoop_snoc (C : Checker) (Γ : LCtx) (args : List Expr) (a : Expr) :
    ∀ (rest : List Expr) (fT : Expr) (i j : Nat), i + rest.length = args.length →
      appLoop C Γ (args ++ [a]) (rest ++ [a]) fT i j = appStep C Γ args a (appLoop C Γ args rest fT i j)
  | [], fT, i, j, h => by
      have h' : i = args.length := h
      subst h'; rfl
  | x :: rest, fT, i, j, h => by
      have hi : (i + 1) + rest.length = args.length := by
        rw [Nat.add_assoc, Nat.add_comm 1]; exact h
      have hle : i ≤ args.length := Nat.le_trans (Nat.le_add_right i _) (Nat.le_of_eq h)
      have hs : slice (args ++ [a]) j i = slice args j i := slice_append hle
      rw [List.cons_append]
      cases fT with
      | pi d b => exact appLoop_snoc C Γ args a rest b (i + 1) j hi
      | _ =>
          simp only [appLoop, hs]
          split
          · exact appLoop_snoc C Γ args a rest _ (i + 1) i hi
          · rfl

theorem appLoop_j_le (C : Checker) (Γ : LCtx) (args : List Expr) :
    ∀ (rest : List Expr) (fT : Expr) (i j : Nat) {fT' : Expr} {j' : Nat}, j ≤ i →
      appLoop C Γ args rest fT i j = some (fT', j') → j' ≤ i + rest.length
  | [], fT, i, j, _, _, hj, h => by cases h; exact hj
  | x :: rest, fT, i, j, fT', j', hj, h => by
      have e1 : i + (x :: rest).length = (i + 1) + rest.length := by
        show i + (rest.length + 1) = _; rw [Nat.add_assoc, Nat.add_comm 1]
      rw [e1]
      cases fT with
      | pi d b => exact appLoop_j_le C Γ args rest b (i + 1) j (Nat.le_succ_of_le hj) h
      | _ =>
          simp only [appLoop] at h
          split at h
          · exact appLoop_j_le C Γ args rest _ (i + 1) i (Nat.le_succ i) h
          · cases h

theorem appOnlyType_nil (C : Checker) (Γ : LCtx) (F : Expr) : appOnlyType C Γ [] F = some F := by
  show some (instantiateRev F []) = some F
  rw [instantiateRev_nil]

/-- The crux: if the infer-only path gives `F` for `f args` and `F` is (or reduces to) a Pi with
body `b`, it gives `b[a]` for `f args a`, which is what the checking path returns. -/
theorem appOnly_snoc (C : Checker) (Γ : LCtx) (args : List Expr) (a F0 F d b : Expr)
    (h : appOnlyType C Γ args F0 = some F) (hp : ensurePi C Γ F = some (d, b)) :
    appOnlyType C Γ (args ++ [a]) F0 = some (instantiate b 0 [a]) := by
  unfold appOnlyType at h ⊢
  have hl := appLoop_snoc C Γ args a args F0 0 0 (Nat.zero_add _)
  rw [hl]
  split at h
  · next fT j hloop =>
    cases h
    have hj : j ≤ args.length := by
      have := appLoop_j_le C Γ args args F0 0 0 (Nat.le_refl 0) hloop
      rw [Nat.zero_add] at this; exact this
    rw [hloop]
    have hlen : (args ++ [a]).length = args.length + 1 := len_append args [a]
    cases fT with
    | pi t c =>
        simp only [appStep, appLoop]
        rw [hlen, slice_last args a hj, ← instantiate_up]
        rw [instRev_pi] at hp
        cases hp; rfl
    | _ =>
        simp only [appStep, appLoop, slice_append (Nat.le_refl args.length)]
        rw [hp]
        simp only
        rw [hlen, slice_single, instantiateRev_eq_instantiate]
        rfl
  · cases h

/-- The same judgment with `infer_only` set. -/
def Goal.only : Goal → Goal
  | .infer Γ _ e T => .infer Γ true e T
  | .lam Γ _ fv e T => .lam Γ true fv e T
  | .pi Γ _ fv us e T => .pi Γ true fv us e T
  | .letE Γ _ fv e T => .letE Γ true fv e T
  | g => g

/-- An infer-only type of `f` comes from its head and the infer-only spine walk. -/
theorem spine_only {C : Checker} {Γ : LCtx} {f F : Expr} (h : Derive C (.infer Γ true f F)) :
    ∃ F0, Derive C (.infer Γ true (getAppFn f) F0) ∧ appOnlyType C Γ (getAppArgs f) F0 = some F := by
  cases f with
  | app f a =>
      cases h with
      | appOnly _ hh ht => exact ⟨_, hh, ht⟩
  | _ => exact ⟨F, h, appOnlyType_nil C Γ F⟩

/-- (c) Whatever checking mode derives, infer-only mode derives, with the same type: setting
`infer_only` only removes checks. For the application this is the agreement of the two
algorithms (`appOnly_snoc`); for every other rule the infer-only rule has a subset of the
premises. No hypothesis on `whnf` or `is_def_eq`. -/
theorem derive_only {C : Checker} {g : Goal} (h : Derive C g) : Derive C g.only := by
  induction h with
  | lit hv => exact .lit hv
  | mdata hr _ ih => exact .mdata hr ih
  | fvar hd => exact .fvar hd
  | sortOnly => exact .sortOnly
  | sortCheck _ => exact .sortOnly
  | constOnly hk hl => exact .constOnly hk hl
  | constCheck hk hl _ _ => exact .constOnly hk hl
  | lam hr _ ih => exact .lam hr ih
  | lamStepOnly _ ih => exact .lamStepOnly ih
  | lamStepCheck _ _ _ _ ih => exact .lamStepOnly ih
  | lamEnd hne _ ih => exact .lamEnd hne ih
  | pi hr _ ih => exact .pi hr ih
  | piStep _ hl _ ih1 ih2 => exact .piStep ih1 hl ih2
  | piEnd hne _ hl ih => exact .piEnd hne ih hl
  | @appCheck Γ f a F d b A hr _ hp _ _ ihf _ =>
      obtain ⟨F0, hh, ht⟩ := spine_only ihf
      exact .appOnly hr hh (appOnly_snoc C Γ (getAppArgs f) a F0 F d b ht hp)
  | appOnly hr hh ht _ => exact .appOnly hr hh ht
  | letIn hr _ ih => exact .letIn hr ih
  | letStepOnly _ ih => exact .letStepOnly ih
  | letStepCheck _ _ _ _ _ _ _ ih => exact .letStepOnly ih
  | letEnd hne _ ih => exact .letEnd hne ih
  | proj hc hidx _ hW hIs hinfo hind hk hlen hkinfo hkl hr hpt hf hw hdp ihc _ _ _ =>
      exact .proj hc hidx ihc hW hIs hinfo hind hk hlen hkinfo hkl hr hpt hf hw hdp
  | fieldsDone hi => exact .fieldsDone hi
  | fieldsDep hi hw hb hd hrest _ _ => exact .fieldsDep hi hw hb hd hrest
  | fieldsNonDep hi hw hb hrest _ => exact .fieldsNonDep hi hw hb hrest
  | isProp hS hl _ => exact .isProp hS hl

/-- (c), at the entry point: if `check` (infer_only = false) returns `T`, `infer_type`
(infer_only = true) returns `T`. -/
theorem check_infer_only {C : Checker} {Γ : LCtx} {e T : Expr} (h : Derive C (.infer Γ false e T)) :
    Derive C (.infer Γ true e T) :=
  derive_only h

/-! ## The relation is a function -/

/-- The output of a judgment is determined by its inputs. -/
def Goal.Det (C : Checker) : Goal → Prop
  | .infer Γ m e T => ∀ T', Derive C (.infer Γ m e T') → T = T'
  | .lam Γ m fv e T => ∀ T', Derive C (.lam Γ m fv e T') → T = T'
  | .pi Γ m fv us e T => ∀ T', Derive C (.pi Γ m fv us e T') → T = T'
  | .letE Γ m fv e T => ∀ T', Derive C (.letE Γ m fv e T') → T = T'
  | .fields Γ pt I c i idx r T => ∀ T', Derive C (.fields Γ pt I c i idx r T') → T = T'
  | .isProp Γ e b => ∀ b', Derive C (.isProp Γ e b') → b = b'

theorem some_inj {α : Type} {a b : α} (h : some a = some b) : a = b := Option.some.inj h

/-- Every judgment has at most one output: the kernel's type is a function of the checker, the
context, the mode and the term. -/
theorem derive_det_all {C : Checker} {g : Goal} (h : Derive C g) : g.Det C := by
  induction h with
  | lit _ => intro T' h'; cases h'; rfl
  | mdata _ _ ih => intro T' h'; cases h' with | mdata _ h' => exact ih _ h'
  | fvar hd => intro T' h'; cases h' with | fvar hd' => rw [hd] at hd'; cases hd'; rfl
  | sortOnly => intro T' h'; cases h'; rfl
  | sortCheck _ => intro T' h'; cases h'; rfl
  | constOnly hk _ => intro T' h'; cases h' with | constOnly hk' _ => rw [hk] at hk'; cases hk'; rfl
  | constCheck hk _ _ _ => intro T' h'; cases h' with | constCheck hk' _ _ _ => rw [hk] at hk'; cases hk'; rfl
  | lam _ _ ih => intro T' h'; cases h' with | lam _ h' => exact ih _ h'
  | lamStepOnly _ ih =>
      intro T' h'; cases h' with
      | lamStepOnly h' => exact ih _ h'
      | lamEnd hne _ => exact absurd rfl (hne _ _)
  | lamStepCheck _ _ _ _ ih =>
      intro T' h'; cases h' with
      | lamStepCheck _ _ h' => exact ih _ h'
      | lamEnd hne _ => exact absurd rfl (hne _ _)
  | lamEnd hne _ ih =>
      intro T' h'; cases h' with
      | lamStepOnly _ => exact absurd rfl (hne _ _)
      | lamStepCheck _ _ _ => exact absurd rfl (hne _ _)
      | lamEnd _ h' => rw [ih _ h']
  | pi _ _ ih => intro T' h'; cases h' with | pi _ h' => exact ih _ h'
  | piStep _ hl _ ih1 ih2 =>
      intro T' h'; cases h' with
      | piStep h1 hl' h2 =>
          cases ih1 _ h1; rw [hl] at hl'; cases hl'; exact ih2 _ h2
      | piEnd hne _ _ => exact absurd rfl (hne _ _)
  | piEnd hne _ hl ih =>
      intro T' h'; cases h' with
      | piStep _ _ _ => exact absurd rfl (hne _ _)
      | piEnd _ h1 hl' => cases ih _ h1; rw [hl] at hl'; cases hl'; rfl
  | appCheck _ _ hp _ _ ihf iha =>
      intro T' h'; cases h' with
      | appCheck _ hf' hp' ha' _ =>
          cases ihf _ hf'; rw [hp] at hp'; cases hp'; rfl
  | appOnly _ _ ht ih =>
      intro T' h'; cases h' with
      | appOnly _ hh' ht' => cases ih _ hh'; rw [ht] at ht'; cases ht'; rfl
  | letIn _ _ ih => intro T' h'; cases h' with | letIn _ h' => exact ih _ h'
  | letStepOnly _ ih =>
      intro T' h'; cases h' with
      | letStepOnly h' => exact ih _ h'
      | letEnd hne _ => exact absurd rfl (hne _ _ _)
  | letStepCheck _ _ _ _ _ _ _ ih =>
      intro T' h'; cases h' with
      | letStepCheck _ _ _ _ h' => exact ih _ h'
      | letEnd hne _ => exact absurd rfl (hne _ _ _)
  | letEnd hne _ ih =>
      intro T' h'; cases h' with
      | letStepOnly _ => exact absurd rfl (hne _ _ _)
      | letStepCheck _ _ _ _ _ => exact absurd rfl (hne _ _ _)
      | letEnd _ h' => rw [ih _ h']
  | proj _ _ _ hW _ hinfo hind hk _ hkinfo _ hr _ _ hw _ ihc ihpt ihf _ =>
      intro T' h'; cases h' with
      | proj _ _ hc' hW' _ hinfo' hind' hk' _ hkinfo' _ hr' hpt' hf' hw' _ =>
          cases ihc _ hc'
          rw [hW] at hW'; cases hW'
          rw [hinfo] at hinfo'; cases hinfo'
          rw [hind] at hind'; cases hind'
          rw [hk] at hk'; cases hk'
          rw [hkinfo] at hkinfo'; cases hkinfo'
          rw [hr] at hr'; cases hr'
          cases ihpt _ hpt'
          cases ihf _ hf'
          rw [hw] at hw'; cases hw'; rfl
  | fieldsDone hi =>
      intro T' h'; cases h' with
      | fieldsDone _ => rfl
      | fieldsDep hi' _ _ _ _ => exact absurd hi' hi
      | fieldsNonDep hi' _ _ _ => exact absurd hi' hi
  | fieldsDep hi hw hb _ _ _ ih =>
      intro T' h'; cases h' with
      | fieldsDone hi' => exact absurd hi hi'
      | fieldsDep _ hw' _ _ h' => rw [hw] at hw'; cases hw'; exact ih _ h'
      | fieldsNonDep _ hw' hb' _ => rw [hw] at hw'; cases hw'; exact absurd hb' hb
  | fieldsNonDep hi hw hb _ ih =>
      intro T' h'; cases h' with
      | fieldsDone hi' => exact absurd hi hi'
      | fieldsDep _ hw' hb' _ _ => rw [hw] at hw'; cases hw'; exact absurd hb hb'
      | fieldsNonDep _ hw' _ h' => rw [hw] at hw'; cases hw'; exact ih _ h'
  | isProp _ hl ih =>
      intro b' h'; cases h' with
      | isProp hS' hl' => cases ih _ hS'; rw [hl] at hl'; cases hl'; rfl

/-- The inferred type is unique, in each mode. -/
theorem derive_det {C : Checker} {Γ : LCtx} {m : Bool} {e T T' : Expr}
    (h : Derive C (.infer Γ m e T)) (h' : Derive C (.infer Γ m e T')) : T = T' :=
  derive_det_all h T' h'

/-! ## (d) Closed in, closed out -/

/-- Every declared type and value in the context is closed. -/
def CtxClosed (Γ : LCtx) : Prop := ∀ d ∈ Γ, range d.type = 0 ∧ ∀ v, d.value = some v → range v = 0

/-- Every constant's type is closed (the kernel checks a declaration's type before adding it). -/
def EnvClosed (C : Checker) : Prop := ∀ n info, C.env n = some info → range info.type = 0

/-- `whnf` keeps closed terms closed. -/
def WhnfClosed (C : Checker) : Prop := ∀ Γ e, range e = 0 → range (C.whnf Γ e) = 0

theorem find_mem : ∀ {Γ : LCtx} {x : Nat} {d : Decl}, find Γ x = some d → d ∈ Γ
  | [], _, _, h => nomatch h
  | d' :: Γ, x, d, h => by
      simp only [find] at h
      split at h
      · cases h; exact .head _
      · exact .tail _ (find_mem h)

theorem le_zero {n : Nat} (h : n ≤ 0) : n = 0 := Nat.eq_zero_of_le_zero h

theorem range_app {f a : Expr} (h : range (.app f a) = 0) : range f = 0 ∧ range a = 0 := by
  have h' : max (range f) (range a) = 0 := h
  exact ⟨le_zero (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_of_eq h')),
    le_zero (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_of_eq h'))⟩

theorem range_pi {d b : Expr} (h : range (.pi d b) = 0) : range d = 0 ∧ range b ≤ 1 :=
  have h' := range_binder (Nat.le_of_eq h)
  ⟨le_zero h'.1, h'.2⟩

theorem range_inst1 {b a : Expr} (hb : range b ≤ 1) (ha : range a = 0) : range (instantiate b 0 [a]) = 0 :=
  range_instantiate_closed b [a] (fun v hv => by
    cases hv with
    | head => exact ha
    | tail _ h => exact nomatch h) hb

theorem range_instLevels (ps : List Nat) (ls : List Level) : ∀ e : Expr, range (instLevels ps ls e) = range e := by
  intro e
  induction e with
  | bvar | fvar | sort | const | lit => rfl
  | app f a ihf iha => simp only [instLevels, range, ihf, iha]
  | lam t b iht ihb | pi t b iht ihb => simp only [instLevels, range, iht, ihb]
  | letE t v b iht ihv ihb => simp only [instLevels, range, iht, ihv, ihb]
  | mdata e ih | proj _ _ e ih => simp only [instLevels, range, ih]

theorem range_instType {C : Checker} (hE : EnvClosed C) {n : Name} {info : ConstInfo} (ls : List Level)
    (h : C.env n = some info) : range (instType info ls) = 0 := by
  unfold instType; split
  · exact hE n info h
  · rw [range_instLevels]; exact hE n info h

theorem ensurePi_closed {C : Checker} (hW : WhnfClosed C) {Γ : LCtx} {F d b : Expr} (hF : range F = 0)
    (h : ensurePi C Γ F = some (d, b)) : range d = 0 ∧ range b ≤ 1 := by
  unfold ensurePi at h
  split at h
  · cases h; exact range_pi hF
  · split at h
    · next hw => cases h; exact range_pi (hw ▸ hW Γ F hF)
    · cases h

theorem range_getAppFn : ∀ e : Expr, range (getAppFn e) ≤ range e
  | .app f _ => Nat.le_trans (range_getAppFn f) (Nat.le_max_left _ _)
  | .bvar _ | .fvar _ | .sort _ | .const _ _ | .lam _ _ | .pi _ _ | .letE _ _ _ | .lit _ | .mdata _
  | .proj _ _ _ => Nat.le_refl _

theorem range_getAppArgs : ∀ (e x : Expr), x ∈ getAppArgs e → range x ≤ range e
  | .app f a, x, hx => by
      have hx' : x ∈ getAppArgs f ++ [a] := hx
      rcases List.mem_append.1 hx' with h | h
      · exact Nat.le_trans (range_getAppArgs f x h) (Nat.le_max_left _ _)
      · cases h with
        | head => exact Nat.le_max_right _ _
        | tail _ h => exact nomatch h
  | .bvar _, _, h | .fvar _, _, h | .sort _, _, h | .const _ _, _, h | .lam _ _, _, h | .pi _ _, _, h
  | .letE _ _ _, _, h | .lit _, _, h | .mdata _, _, h | .proj _ _ _, _, h => nomatch h

theorem range_mkAppN : ∀ (f : Expr) (as : List Expr), range f = 0 → (∀ x ∈ as, range x = 0) →
    range (mkAppN f as) = 0
  | _, [], hf, _ => hf
  | f, a :: as, hf, has => by
      refine range_mkAppN (.app f a) as ?_ (fun x hx => has x (.tail _ hx))
      show max (range f) (range a) = 0
      rw [hf, has a (.head _)]; rfl

theorem mem_drop' {α : Type} {x : α} : ∀ {l : List α} {i : Nat}, x ∈ l.drop i → x ∈ l
  | [], _, h => by rw [List.drop_nil] at h; exact h
  | _ :: _, 0, h => h
  | _ :: _, _ + 1, h => .tail _ (mem_drop' h)

theorem mem_take' {α : Type} {x : α} : ∀ {l : List α} {i : Nat}, x ∈ l.take i → x ∈ l
  | [], _, h => by rw [List.take_nil] at h; exact h
  | _ :: _, 0, h => nomatch h
  | _ :: _, _ + 1, h => by
      cases h with
      | head => exact .head _
      | tail _ h => exact .tail _ (mem_take' h)

theorem len_take_le' {α : Type} : ∀ (l : List α) (i : Nat), (l.take i).length ≤ i
  | [], i => by rw [List.take_nil]; exact Nat.zero_le i
  | _ :: _, 0 => Nat.le_refl 0
  | _ :: l, i + 1 => Nat.succ_le_succ (len_take_le' l i)

theorem len_take_of_le {α : Type} : ∀ (l : List α) (i : Nat), i ≤ l.length → (l.take i).length = i
  | _, 0, _ => rfl
  | [], _ + 1, h => absurd h (Nat.not_succ_le_zero _)
  | _ :: l, i + 1, h => congrArg Nat.succ (len_take_of_le l i (Nat.le_of_succ_le_succ h))

/-- `cheap_beta_reduce`'s lambda count: the body it stops at is as closed as the head allows. -/
theorem cheapPeel_range (n : Nat) : ∀ (f : Expr) (c : Nat) {fn : Expr} {i : Nat},
    Formalization.Kernel.DeBruijn.cheapPeel n f c = (fn, i) → range fn + c ≤ range f + i ∧ (c ≤ n → i ≤ n)
  | .lam t b, c, fn, i, h => by
      unfold Formalization.Kernel.DeBruijn.cheapPeel at h
      split at h
      · next hc =>
        have ih := cheapPeel_range n b (c + 1) h
        refine ⟨?_, fun _ => ih.2 (Nat.succ_le_of_lt hc)⟩
        have hb : range b ≤ range (.lam t b) + 1 := Nat.le_add_of_sub_le (Nat.le_max_right _ _)
        have := Nat.le_trans ih.1 (Nat.add_le_add_right hb i)
        rw [← Nat.add_assoc, Nat.add_right_comm (range (.lam t b)) 1 i] at this
        exact Nat.le_of_succ_le_succ this
      · cases h; exact ⟨Nat.le_refl _, id⟩
  | .bvar _, _, _, _, h | .fvar _, _, _, _, h | .sort _, _, _, _, h | .const _ _, _, _, _, h
  | .app _ _, _, _, _, h | .pi _ _, _, _, _, h | .letE _ _ _, _, _, _, h | .lit _, _, _, _, h
  | .mdata _, _, _, _, h | .proj _ _ _, _, _, _, h => by
      cases h; exact ⟨Nat.le_refl _, id⟩

/-- `cheap_beta_reduce` keeps closed terms closed. -/
theorem range_cheapBeta {e : Expr} (h : range e = 0) : range (cheapBeta e) = 0 := by
  have hargs : ∀ x ∈ getAppArgs e, range x = 0 := fun x hx => le_zero (h ▸ range_getAppArgs e x hx)
  have hfn : range (getAppFn e) = 0 := le_zero (h ▸ range_getAppFn e)
  unfold cheapBeta
  split
  · generalize hp : Formalization.Kernel.DeBruijn.cheapPeel (getAppArgs e).length (getAppFn e) 0 = p
    obtain ⟨fn, i⟩ := p
    have hpe := cheapPeel_range _ _ _ hp
    rw [hfn, Nat.zero_add, Nat.add_zero] at hpe
    have hin := hpe.2 (Nat.zero_le _)
    simp only
    split
    · next h0 => exact range_mkAppN fn _ h0 (fun x hx => hargs x (mem_drop' hx))
    · split
      · next j _ =>
        have hj : j + 1 ≤ i := hpe.1
        have hlt : i - j - 1 < (getAppArgs e).length := by
          rw [Nat.sub_sub]
          exact Nat.lt_of_lt_of_le (Nat.sub_lt (Nat.lt_of_lt_of_le (Nat.succ_pos j) hj) (Nat.succ_pos j)) hin
        exact range_mkAppN _ _ (hargs _ (mem_nth _ _ _ hlt)) (fun x hx => hargs x (mem_drop' hx))
      · exact h
  · exact h

theorem range_abstract_take {ty : Expr} (fv : List Nat) (i : Nat) (h : range ty = 0) :
    range (abstract ty (fv.take i)) ≤ i := by
  have := range_abstract ty (fv.take i)
  rw [h, Nat.zero_max] at this
  exact Nat.le_trans this (len_take_le' fv i)

theorem range_lower1 {r : Expr} {i : Nat} (hr : range r ≤ i + 1) (h : hasLooseBVar r 0 = false) :
    range (lower r 1 1) ≤ i := by
  rw [show lower r 1 1 = instantiate r 0 [.lit 0] from lower_eq_instantiate r (.lit 0) 0 h]
  have := range_instantiate r 0 [.lit 0] 0 (fun v hv => by
    cases hv with
    | head => exact Nat.le_refl 0
    | tail _ h => exact nomatch h)
  rw [Nat.zero_max, Nat.max_zero] at this
  exact Nat.le_trans this (Nat.sub_le_of_le_add hr)

theorem range_mkBindingLoop (isLam rdl : Bool) {Γ : LCtx} (hΓ : CtxClosed Γ) {fv : List Nat}
    (hfv : ∀ y ∈ fv, (find Γ y).isSome = true) :
    ∀ (i : Nat) (r : Expr), i ≤ fv.length → range r ≤ i → range (mkBindingLoop isLam rdl Γ fv i r) = 0
  | 0, r, _, h => le_zero h
  | i + 1, r, hi, h => by
      simp only [mkBindingLoop]
      apply range_mkBindingLoop isLam rdl hΓ hfv i _ (Nat.le_of_succ_le hi)
      have hs := hfv _ (mem_nth 0 fv i (Nat.lt_of_succ_le hi))
      have hr1 : range r - 1 ≤ i := Nat.sub_le_of_le_add h
      split
      · next ty v hd =>
        have hc := hΓ _ (find_mem hd)
        split
        · exact max_le_of (max_le_of (range_abstract_take fv i hc.1) (range_abstract_take fv i (hc.2 v rfl))) hr1
        · next hn =>
          have hb : hasLooseBVar r 0 = false := by
            cases hb : hasLooseBVar r 0
            · rfl
            · rw [hb, Bool.or_true] at hn; exact absurd rfl hn
          exact range_lower1 h hb
      · next ty hd =>
        have hc := hΓ _ (find_mem hd)
        split
        · exact max_le_of (range_abstract_take fv i hc.1) hr1
        · exact max_le_of (range_abstract_take fv i hc.1) hr1
      · next hd => rw [hd] at hs; cases hs

theorem range_mkBinding (isLam rdl : Bool) {Γ : LCtx} (hΓ : CtxClosed Γ) {fv : List Nat}
    (hfv : ∀ y ∈ fv, (find Γ y).isSome = true) {b : Expr} (hb : range b = 0) :
    range (mkBinding isLam rdl Γ fv b) = 0 := by
  unfold mkBinding
  refine range_mkBindingLoop isLam rdl hΓ hfv _ _ (Nat.le_refl _) ?_
  have := range_abstract b fv
  rw [hb, Nat.zero_max] at this
  exact this

theorem fvars_closed (fv : List Nat) : ∀ x ∈ fvars fv, range x = 0 := by
  intro x hx
  obtain ⟨y, _, rfl⟩ := List.mem_map.1 hx
  rfl

theorem range_instRev_fvars {t : Expr} {fv : List Nat} (h : range t ≤ fv.length) :
    range (instantiateRev t (fvars fv)) = 0 :=
  range_instantiateRev_closed t _ (fvars_closed fv) (by rw [fvars, len_map]; exact h)

theorem closed_push {Γ : LCtx} (hΓ : CtxClosed Γ) {x : Nat} {ty : Expr} {val : Option Expr}
    (ht : range ty = 0) (hv : ∀ v, val = some v → range v = 0) : CtxClosed (⟨x, ty, val⟩ :: Γ) := by
  intro d hd
  cases hd with
  | head => exact ⟨ht, hv⟩
  | tail _ hd => exact hΓ d hd

theorem found_push {Γ : LCtx} {fv : List Nat} (hfv : ∀ y ∈ fv, (find Γ y).isSome = true) (x : Nat)
    (ty : Expr) (val : Option Expr) : ∀ y ∈ fv ++ [x], (find (⟨x, ty, val⟩ :: Γ) y).isSome = true := by
  intro y hy
  simp only [find]
  split
  · rfl
  · next hne =>
    rcases List.mem_append.1 hy with h | h
    · exact hfv y h
    · cases h with
      | head => simp at hne
      | tail _ h => exact nomatch h

theorem slice_len {args : List Expr} {j i : Nat} (hi : i ≤ args.length) :
    (slice args j i).length = i - j := by
  unfold slice
  exact len_take_of_le _ _ (by rw [len_drop]; exact Nat.sub_le_sub_right hi j)

theorem appLoop_closed {C : Checker} (hW : WhnfClosed C) {Γ : LCtx} {args : List Expr}
    (hargs : ∀ x ∈ args, range x = 0) :
    ∀ (rest : List Expr) (fT : Expr) (i j : Nat) {fT' : Expr} {j' : Nat},
      i + rest.length = args.length → j ≤ i → range fT ≤ i - j →
      appLoop C Γ args rest fT i j = some (fT', j') → j' ≤ args.length ∧ range fT' ≤ args.length - j'
  | [], fT, i, j, fT', j', hl, hj, hr, h => by
      cases h
      have hl' : i = args.length := hl
      subst hl'; exact ⟨hj, hr⟩
  | x :: rest, fT, i, j, fT', j', hl, hj, hr, h => by
      have hi : (i + 1) + rest.length = args.length := by
        rw [Nat.add_assoc, Nat.add_comm 1]; exact hl
      have hle : i ≤ args.length := Nat.le_trans (Nat.le_add_right i _) (Nat.le_of_eq hl)
      cases fT with
      | pi d b =>
          refine appLoop_closed hW hargs rest b (i + 1) j hi (Nat.le_succ_of_le hj) ?_ h
          rw [Nat.succ_sub hj]
          exact (range_binder hr).2
      | _ =>
          simp only [appLoop] at h
          split at h
          · next d b hp =>
            have hq := range_instantiateRev_closed _ (slice args j i)
              (fun v hv => hargs v (mem_drop' (mem_take' hv)))
              (by rw [slice_len hle]; exact hr)
            have hb := (ensurePi_closed hW hq hp).2
            refine appLoop_closed hW hargs rest b (i + 1) i hi (Nat.le_succ i) ?_ h
            rw [Nat.add_sub_cancel_left]; exact hb
          · cases h

theorem appOnlyType_closed {C : Checker} (hW : WhnfClosed C) {Γ : LCtx} {args : List Expr}
    (hargs : ∀ x ∈ args, range x = 0) {F0 T : Expr} (hF : range F0 = 0)
    (h : appOnlyType C Γ args F0 = some T) : range T = 0 := by
  unfold appOnlyType at h
  split at h
  · next fT j hl =>
    cases h
    have := appLoop_closed hW hargs args F0 0 0 (Nat.zero_add _) (Nat.le_refl 0) (by rw [hF]; exact Nat.zero_le _) hl
    exact range_instantiateRev_closed _ _ (fun v hv => hargs v (mem_drop' (mem_take' hv)))
      (by rw [slice_len (Nat.le_refl _)]; exact this.2)
  · cases h

theorem paramsLoop_closed {C : Checker} (hW : WhnfClosed C) {Γ : LCtx} {args : List Expr}
    (hargs : ∀ x ∈ args, range x = 0) :
    ∀ (k i : Nat) (r : Expr) {r' : Expr}, i + k ≤ args.length → range r = 0 →
      paramsLoop C Γ args k i r = some r' → range r' = 0
  | 0, _, r, r', _, hr, h => by cases h; exact hr
  | k + 1, i, r, r', hk, hr, h => by
      simp only [paramsLoop] at h
      split at h
      · next d b hw =>
        have hpi := range_pi (hw ▸ hW Γ r hr)
        have hik : i < args.length := Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.succ_pos k)) hk
        refine paramsLoop_closed hW hargs k (i + 1) _ ?_ (range_inst1 hpi.2 (hargs _ (mem_nth _ _ _ hik))) h
        rw [Nat.add_right_comm]; exact hk
      · cases h

/-- What closedness says about each judgment. -/
def Goal.Closed : Goal → Prop
  | .infer Γ _ _ T => CtxClosed Γ → range T = 0
  | .lam Γ _ fv e T => CtxClosed Γ → (∀ y ∈ fv, (find Γ y).isSome = true) → range e ≤ fv.length → range T = 0
  | .pi _ _ _ _ _ T => range T = 0
  | .letE Γ _ fv e T => CtxClosed Γ → (∀ y ∈ fv, (find Γ y).isSome = true) → range e ≤ fv.length → range T = 0
  | .fields _ _ _ c _ _ r T => range c = 0 → range r = 0 → range T = 0
  | .isProp _ _ _ => True

theorem derive_closed_all {C : Checker} (hE : EnvClosed C) (hW : WhnfClosed C) {g : Goal}
    (h : Derive C g) : g.Closed := by
  induction h with
  | lit _ => intro _; rfl
  | mdata _ _ ih => exact ih
  | fvar hd => intro hΓ; exact (hΓ _ (find_mem hd)).1
  | sortOnly => intro _; rfl
  | sortCheck _ => intro _; rfl
  | constOnly hk _ => intro _; exact range_instType hE _ hk
  | constCheck hk _ _ _ => intro _; exact range_instType hE _ hk
  | lam hr _ ih => intro hΓ; exact ih hΓ (fun _ hy => nomatch hy) (Nat.le_of_eq hr)
  | lamStepOnly _ ih =>
      intro hΓ hfv hr
      have hb := range_binder hr
      exact ih (closed_push hΓ (range_instRev_fvars hb.1) (fun _ hv => nomatch hv)) (found_push hfv _ _ _)
        (by rw [len_append]; exact hb.2)
  | lamStepCheck _ _ _ _ ih =>
      intro hΓ hfv hr
      have hb := range_binder hr
      exact ih (closed_push hΓ (range_instRev_fvars hb.1) (fun _ hv => nomatch hv)) (found_push hfv _ _ _)
        (by rw [len_append]; exact hb.2)
  | lamEnd _ _ ih =>
      intro hΓ hfv _
      exact range_mkBinding false false hΓ hfv (range_cheapBeta (ih hΓ))
  | pi _ _ ih => intro _; exact ih
  | piStep _ _ _ _ ih => exact ih
  | piEnd _ _ _ _ => rfl
  | appCheck hr _ hp _ _ ihf _ =>
      intro hΓ
      exact range_inst1 (ensurePi_closed hW (ihf hΓ) hp).2 (range_app hr).2
  | @appOnly Γ f a F T hr _ ht ih =>
      intro hΓ
      exact appOnlyType_closed hW (fun x hx => le_zero (hr ▸ range_getAppArgs (.app f a) x hx)) (ih hΓ) ht
  | letIn hr _ ih => intro hΓ; exact ih hΓ (fun _ hy => nomatch hy) (Nat.le_of_eq hr)
  | letStepOnly _ ih =>
      intro hΓ hfv hr
      have hb := range_let hr
      exact ih (closed_push hΓ (range_instRev_fvars hb.1)
          (fun _ hv => by cases hv; exact range_instRev_fvars hb.2.1)) (found_push hfv _ _ _)
        (by rw [len_append]; exact hb.2.2)
  | letStepCheck _ _ _ _ _ _ _ ih =>
      intro hΓ hfv hr
      have hb := range_let hr
      exact ih (closed_push hΓ (range_instRev_fvars hb.1)
          (fun _ hv => by cases hv; exact range_instRev_fvars hb.2.1)) (found_push hfv _ _ _)
        (by rw [len_append]; exact hb.2.2)
  | letEnd _ _ ih =>
      intro hΓ hfv _
      exact range_mkBinding false true hΓ hfv (range_cheapBeta (ih hΓ))
  | @proj Γ m s idx c E I ls info ind k kinfo r pt r' dom b hc _ _ _ _ _ _ _ hlen hkinfo _ hr _ _ hw _ ihc _ ihf _ =>
      intro hΓ
      have hWE := hW Γ E (ihc hΓ)
      have hargs : ∀ x ∈ getAppArgs (C.whnf Γ E), range x = 0 :=
        fun x hx => le_zero (hWE ▸ range_getAppArgs _ x hx)
      have hr0 := paramsLoop_closed hW hargs ind.nparams 0 _
        (by rw [Nat.zero_add, hlen]; exact Nat.le_add_right _ _) (range_instType hE ls hkinfo) hr
      exact (range_pi (hw ▸ hW Γ r' (ihf hc hr0))).1
  | fieldsDone _ => intro _ hr; exact hr
  | fieldsDep _ hw _ _ _ _ ih =>
      intro hc hr
      exact ih hc (range_inst1 (range_pi (hw ▸ hW _ _ hr)).2 hc)
  | fieldsNonDep _ _ hb _ ih =>
      intro hc _
      exact ih hc hb
  | isProp _ _ _ => trivial

/-- (d) In a closed context, with closed constant types and a `whnf` that keeps terms closed,
every inferred type is closed, in both modes. (The input is closed by the guard of
`infer_type_core`, a premise of every rule that is not on an atom.) -/
theorem derive_closed {C : Checker} (hE : EnvClosed C) (hW : WhnfClosed C) {Γ : LCtx} {m : Bool}
    {e T : Expr} (hΓ : CtxClosed Γ) (h : Derive C (.infer Γ m e T)) : range T = 0 :=
  derive_closed_all hE hW h hΓ

/-! ## (a), (b): each rule, in each mode -/

theorem abstractAt_nil : ∀ (e : Expr) (k : Nat), Formalization.Kernel.DeBruijn.abstractAt [] e k = e := by
  intro e
  induction e with
  | fvar | bvar | sort | const | lit => intro _; rfl
  | app f a ihf iha => intro k; simp only [Formalization.Kernel.DeBruijn.abstractAt, ihf, iha]
  | lam t b iht ihb | pi t b iht ihb =>
      intro k; simp only [Formalization.Kernel.DeBruijn.abstractAt, iht, ihb]
  | letE t v b iht ihv ihb => intro k; simp only [Formalization.Kernel.DeBruijn.abstractAt, iht, ihv, ihb]
  | mdata e ih | proj _ _ e ih => intro k; simp only [Formalization.Kernel.DeBruijn.abstractAt, ih]

theorem abstract_nil (e : Expr) : abstract e [] = e := by
  rw [Formalization.Kernel.DeBruijn.abstract_eq, abstractAt_nil]

/-- `infer_fvar`: the declared type; an unknown free variable throws. -/
theorem fvar_iff {C : Checker} {Γ : LCtx} {m : Bool} {x : Nat} {T : Expr} :
    Derive C (.infer Γ m (.fvar x) T) ↔ ∃ d, find Γ x = some d ∧ T = d.type := by
  constructor
  · intro h; cases h with | fvar hd => exact ⟨_, hd, rfl⟩
  · rintro ⟨d, hd, rfl⟩; exact .fvar hd

/-- `infer_lit`: `Nat`, within the size guard (in both modes). -/
theorem lit_iff {C : Checker} {Γ : LCtx} {m : Bool} {n : Nat} {T : Expr} :
    Derive C (.infer Γ m (.lit n) T) ↔ C.natOK n = true ∧ T = natType := by
  constructor
  · intro h; cases h with | lit hv => exact ⟨hv, rfl⟩
  · rintro ⟨hv, rfl⟩; exact .lit hv

/-- `Sort l : Sort (succ l)`; `check_level` only in checking mode. -/
theorem sort_iff {C : Checker} {Γ : LCtx} {m : Bool} {l : Level} {T : Expr} :
    Derive C (.infer Γ m (.sort l) T) ↔ (m = true ∨ checkLevel C l = true) ∧ T = .sort (.succ l) := by
  constructor
  · intro h
    cases h with
    | sortOnly => exact ⟨Or.inl rfl, rfl⟩
    | sortCheck hl => exact ⟨Or.inr hl, rfl⟩
  · rintro ⟨hm, rfl⟩
    cases m
    · exact .sortCheck (hm.resolve_left Bool.false_ne_true)
    · exact .sortOnly

/-- `infer_constant`: the type instantiated at the given levels. The level count is checked in
both modes; safety and `check_level` only in checking mode. -/
theorem const_iff {C : Checker} {Γ : LCtx} {m : Bool} {n : Name} {ls : List Level} {T : Expr} :
    Derive C (.infer Γ m (.const n ls) T) ↔ ∃ info, C.env n = some info ∧ info.lparams.length = ls.length ∧
      (m = false → safetyOK C info = true ∧ ls.all (checkLevel C) = true) ∧ T = instType info ls := by
  constructor
  · intro h
    cases h with
    | constOnly hk hl => exact ⟨_, hk, hl, (fun h => by cases h), rfl⟩
    | constCheck hk hl hs ha => exact ⟨_, hk, hl, fun _ => ⟨hs, ha⟩, rfl⟩
  · rintro ⟨info, hk, hl, hc, rfl⟩
    cases m
    · exact .constCheck hk hl (hc rfl).1 (hc rfl).2
    · exact .constOnly hk hl

/-- `MData`: transparent. -/
theorem mdata_iff {C : Checker} {Γ : LCtx} {m : Bool} {e T : Expr} :
    Derive C (.infer Γ m (.mdata e) T) ↔ range e = 0 ∧ Derive C (.infer Γ m e T) := by
  constructor
  · intro h; cases h with | mdata hr h => exact ⟨hr, h⟩
  · rintro ⟨hr, h⟩; exact .mdata hr h

/-- (a), (b) `infer_app`, checking mode: the function's type is a Pi (after `whnf` if needed),
the argument's type is `is_def_eq` to its domain, and the type is the codomain instantiated
with the argument. -/
theorem app_check_iff {C : Checker} {Γ : LCtx} {f a T : Expr} :
    Derive C (.infer Γ false (.app f a) T) ↔ range (.app f a) = 0 ∧ ∃ F d b A,
      Derive C (.infer Γ false f F) ∧ ensurePi C Γ F = some (d, b) ∧ Derive C (.infer Γ false a A) ∧
      C.isDefEq Γ (isEagerReduce a) A d = true ∧ T = instantiate b 0 [a] := by
  constructor
  · intro h; cases h with
    | appCheck hr hf hp ha hd => exact ⟨hr, _, _, _, _, hf, hp, ha, hd, rfl⟩
  · rintro ⟨hr, F, d, b, A, hf, hp, ha, hd, rfl⟩; exact .appCheck hr hf hp ha hd

/-- `infer_app`, infer-only mode: the head's type walked along the spine. -/
theorem app_only_iff {C : Checker} {Γ : LCtx} {f a T : Expr} :
    Derive C (.infer Γ true (.app f a) T) ↔ range (.app f a) = 0 ∧ ∃ F0,
      Derive C (.infer Γ true (getAppFn f) F0) ∧ appOnlyType C Γ (getAppArgs f ++ [a]) F0 = some T := by
  constructor
  · intro h; cases h with
    | appOnly hr hh ht => exact ⟨hr, _, hh, ht⟩
  · rintro ⟨hr, F0, hh, ht⟩; exact .appOnly hr hh ht

/-- (a) `infer_app`, infer-only mode, in the checking path's terms: when the function's
infer-only type is (or reduces to) a Pi, the type is its codomain instantiated with the argument. -/
theorem app_only_type {C : Checker} {Γ : LCtx} {f a F d b : Expr} (hr : range (.app f a) = 0)
    (hf : Derive C (.infer Γ true f F)) (hp : ensurePi C Γ F = some (d, b)) :
    Derive C (.infer Γ true (.app f a) (instantiate b 0 [a])) := by
  obtain ⟨F0, hh, ht⟩ := spine_only hf
  exact .appOnly hr hh (appOnly_snoc C Γ (getAppArgs f) a F0 F d b ht hp)

/-- (c) for `infer_app`: an infer-only answer, plus exactly the checks the checking path makes
(the subterms check, the function's type is a Pi, the argument's type is `is_def_eq` to the
domain), is the checking answer. -/
theorem app_check_of_only {C : Checker} {Γ : LCtx} {f a T F d b A : Expr}
    (h : Derive C (.infer Γ true (.app f a) T)) (hf : Derive C (.infer Γ false f F))
    (hp : ensurePi C Γ F = some (d, b)) (ha : Derive C (.infer Γ false a A))
    (hd : C.isDefEq Γ (isEagerReduce a) A d = true) : Derive C (.infer Γ false (.app f a) T) := by
  have hr : range (.app f a) = 0 := by cases h with | appOnly hr _ _ => exact hr
  have hc := Derive.appCheck hr hf hp ha hd
  rw [derive_det h (derive_only hc)]
  exact hc

/-- (c) for constants: the infer-only answer plus safety and `check_level` is the checking one. -/
theorem const_check_of_only {C : Checker} {Γ : LCtx} {n : Name} {ls : List Level} {T : Expr}
    {info : ConstInfo} (h : Derive C (.infer Γ true (.const n ls) T)) (hk : C.env n = some info)
    (hs : safetyOK C info = true) (ha : ls.all (checkLevel C) = true) :
    Derive C (.infer Γ false (.const n ls) T) := by
  cases h with
  | constOnly hk' hl => rw [hk] at hk'; cases hk'; exact .constCheck hk hl hs ha

/-- (c) for sorts: the infer-only answer plus `check_level` is the checking one. -/
theorem sort_check_of_only {C : Checker} {Γ : LCtx} {l : Level} {T : Expr}
    (h : Derive C (.infer Γ true (.sort l) T)) (hl : checkLevel C l = true) :
    Derive C (.infer Γ false (.sort l) T) := by
  cases h with
  | sortOnly => exact .sortCheck hl

theorem instRev_fvars_nil (t : Expr) : instantiateRev t (fvars []) = t := instantiateRev_nil t

/-- (a) `infer_pi`, one binder (the body is not a Pi): the domain's and the opened body's types
must be sorts, in both modes, and the type is `Sort (mk_imax l₁ l₂)`. -/
theorem pi_one_iff {C : Checker} {Γ : LCtx} {m : Bool} {t b T : Expr} (hb : ∀ t' b', b ≠ .pi t' b') :
    Derive C (.infer Γ m (.pi t b) T) ↔ range (.pi t b) = 0 ∧ ∃ S₁ l₁ S₂ l₂,
      Derive C (.infer Γ m t S₁) ∧ ensureSort C Γ S₁ = some l₁ ∧
      Derive C (.infer (⟨C.fresh Γ, t, none⟩ :: Γ) m (instantiateRev b [.fvar (C.fresh Γ)]) S₂) ∧
      ensureSort C (⟨C.fresh Γ, t, none⟩ :: Γ) S₂ = some l₂ ∧ T = .sort (mkImax l₁ l₂) := by
  constructor
  · intro h
    cases h with
    | pi hr hl =>
      cases hl with
      | piStep h1 hs1 h2 =>
        rw [instRev_fvars_nil] at h1 h2
        cases h2 with
        | piStep _ _ _ => exact absurd rfl (hb _ _)
        | piEnd _ h3 hs2 => exact ⟨hr, _, _, _, _, h1, hs1, h3, hs2, rfl⟩
      | piEnd hne _ _ => exact absurd rfl (hne _ _)
  · rintro ⟨hr, S₁, l₁, S₂, l₂, h1, hs1, h2, hs2, rfl⟩
    refine .pi hr (.piStep (S := S₁) (l := l₁) ?_ hs1 ?_)
    · rw [instRev_fvars_nil]; exact h1
    · rw [instRev_fvars_nil]; exact .piEnd hb h2 hs2

/-- What a judgment of the Pi loop says about its output. -/
def Goal.PiSort : Goal → Prop
  | .pi _ _ _ us _ T => ∃ us' l, T = .sort ((us ++ us').foldr mkImax l)
  | _ => True

theorem piSort_all {C : Checker} {g : Goal} (h : Derive C g) : g.PiSort := by
  induction h with
  | @piStep _ _ _ _ _ _ _ _ l _ _ _ _ ih =>
      obtain ⟨us', l', h⟩ := ih
      refine ⟨l :: us', l', ?_⟩
      rw [h, List.append_assoc]; rfl
  | piEnd _ _ _ _ => exact ⟨[], _, by rw [List.append_nil]⟩
  | _ => trivial

/-- (a) `infer_pi`, any telescope: `Sort` of `mk_imax` folded from the last domain out, over the
domain levels and the codomain's level. -/
theorem pi_sort {C : Checker} {Γ : LCtx} {m : Bool} {t b T : Expr} (h : Derive C (.infer Γ m (.pi t b) T)) :
    ∃ (us : List Level) (l : Level), T = .sort (us.foldr mkImax l) := by
  cases h with
  | pi _ h => obtain ⟨us', l, h⟩ := piSort_all h; exact ⟨us', l, h⟩

theorem mkBinding_one_pi (Γ : LCtx) (x : Nat) (t r : Expr) :
    mkBinding false false (⟨x, t, none⟩ :: Γ) [x] r = .pi t (abstract r [x]) := by
  simp only [mkBinding, mkBindingLoop, find, nth, BEq.rfl, ite_true, Bool.false_eq_true, ite_false,
    List.length_cons, List.length_nil, List.take_zero, abstract_nil]

/-- (a), (b) `infer_lambda`, one binder (the body is not a lambda): in checking mode the domain's
type must be a sort; the type is the Pi over the same domain of the opened body's type
(`cheap_beta_reduce`d) with the fresh variable abstracted. -/
theorem lam_one_iff {C : Checker} {Γ : LCtx} {m : Bool} {t b T : Expr} (hb : ∀ t' b', b ≠ .lam t' b') :
    Derive C (.infer Γ m (.lam t b) T) ↔ range (.lam t b) = 0 ∧
      (m = false → ∃ S l, Derive C (.infer Γ false t S) ∧ ensureSort C Γ S = some l) ∧ ∃ R,
      Derive C (.infer (⟨C.fresh Γ, t, none⟩ :: Γ) m (instantiateRev b [.fvar (C.fresh Γ)]) R) ∧
      T = .pi t (abstract (cheapBeta R) [C.fresh Γ]) := by
  constructor
  · intro h
    cases h with
    | lam hr hl =>
      cases hl with
      | lamStepOnly h2 =>
        rw [instRev_fvars_nil] at h2
        cases h2 with
        | lamStepOnly _ => exact absurd rfl (hb _ _)
        | lamEnd _ h3 => exact ⟨hr, (fun h => by cases h), _, h3, mkBinding_one_pi _ _ _ _⟩
      | lamStepCheck h1 hs1 h2 =>
        rw [instRev_fvars_nil] at h1 h2
        cases h2 with
        | lamStepCheck _ _ _ => exact absurd rfl (hb _ _)
        | lamEnd _ h3 => exact ⟨hr, fun _ => ⟨_, _, h1, hs1⟩, _, h3, mkBinding_one_pi _ _ _ _⟩
      | lamEnd hne _ => exact absurd rfl (hne _ _)
  · rintro ⟨hr, hc, R, h2, rfl⟩
    rw [← mkBinding_one_pi]
    cases m
    · obtain ⟨S, l, h1, hs1⟩ := hc rfl
      refine .lam hr (.lamStepCheck (S := S) (l := l) ?_ hs1 ?_)
      · rw [instRev_fvars_nil]; exact h1
      · rw [instRev_fvars_nil]; exact .lamEnd hb h2
    · refine .lam hr (.lamStepOnly ?_)
      rw [instRev_fvars_nil]; exact .lamEnd hb h2

theorem mkBinding_one_let (Γ : LCtx) (x : Nat) (t v r : Expr) :
    mkBinding false true (⟨x, t, some v⟩ :: Γ) [x] r =
      if hasLooseBVar (abstract r [x]) 0 then .letE t v (abstract r [x]) else lower (abstract r [x]) 1 1 := by
  simp only [mkBinding, mkBindingLoop, find, nth, BEq.rfl, ite_true, Bool.not_true, Bool.false_or,
    List.length_cons, List.length_nil, List.take_zero, abstract_nil]

/-- (a), (b) `infer_let`, one `let` (the body is not a `let`): in checking mode the declared
type's type must be a sort and the value's type `is_def_eq` to it; the type is the opened body's
type (`cheap_beta_reduce`d) with the variable abstracted, under a `let` when it is used. -/
theorem let_one_iff {C : Checker} {Γ : LCtx} {m : Bool} {t v b T : Expr} (hb : ∀ t' v' b', b ≠ .letE t' v' b') :
    Derive C (.infer Γ m (.letE t v b) T) ↔ range (.letE t v b) = 0 ∧
      (m = false → ∃ S l V, Derive C (.infer Γ false t S) ∧ ensureSort C Γ S = some l ∧
        Derive C (.infer Γ false v V) ∧ C.isDefEq Γ false V t = true) ∧ ∃ R,
      Derive C (.infer (⟨C.fresh Γ, t, some v⟩ :: Γ) m (instantiateRev b [.fvar (C.fresh Γ)]) R) ∧
      T = mkBinding false true (⟨C.fresh Γ, t, some v⟩ :: Γ) [C.fresh Γ] (cheapBeta R) := by
  constructor
  · intro h
    cases h with
    | letIn hr hl =>
      cases hl with
      | letStepOnly h2 =>
        rw [instRev_fvars_nil, instRev_fvars_nil] at h2
        cases h2 with
        | letStepOnly _ => exact absurd rfl (hb _ _ _)
        | letEnd _ h3 => exact ⟨hr, (fun h => by cases h), _, h3, rfl⟩
      | letStepCheck h1 hs1 hv hd h2 =>
        rw [instRev_fvars_nil] at h1 hv hd
        rw [instRev_fvars_nil, instRev_fvars_nil] at h2
        cases h2 with
        | letStepCheck _ _ _ _ _ => exact absurd rfl (hb _ _ _)
        | letEnd _ h3 => exact ⟨hr, fun _ => ⟨_, _, _, h1, hs1, hv, hd⟩, _, h3, rfl⟩
      | letEnd hne _ => exact absurd rfl (hne _ _ _)
  · rintro ⟨hr, hc, R, h2, rfl⟩
    cases m
    · obtain ⟨S, l, V, h1, hs1, hv, hd⟩ := hc rfl
      refine .letIn hr (.letStepCheck (S := S) (l := l) (V := V) ?_ hs1 ?_ ?_ ?_)
      · rw [instRev_fvars_nil]; exact h1
      · rw [instRev_fvars_nil]; exact hv
      · rw [instRev_fvars_nil]; exact hd
      · rw [instRev_fvars_nil, instRev_fvars_nil]; exact .letEnd hb h2
    · refine .letIn hr (.letStepOnly ?_)
      rw [instRev_fvars_nil, instRev_fvars_nil]; exact .letEnd hb h2

/-- (a) `infer_let`: the type is `let x := v; B` when the body type `B` (with the variable
abstracted) uses the variable, else `B` with the value substituted (`lower_loose_bvars` on an
unused variable is instantiation, `lower_eq_instantiate`). Either way its zeta step is `B[v]`. -/
theorem let_type (Γ : LCtx) (x : Nat) (t v r : Expr) :
    (mkBinding false true (⟨x, t, some v⟩ :: Γ) [x] r = .letE t v (abstract r [x]) ∧
      hasLooseBVar (abstract r [x]) 0 = true) ∨
    (mkBinding false true (⟨x, t, some v⟩ :: Γ) [x] r = instantiate (abstract r [x]) 0 [v] ∧
      hasLooseBVar (abstract r [x]) 0 = false) := by
  rw [mkBinding_one_let]
  cases h : hasLooseBVar (abstract r [x]) 0
  · right; simp only [Bool.false_eq_true, ite_false]
    exact ⟨lower_eq_instantiate _ v 0 h, trivial⟩
  · left; exact ⟨rfl, rfl⟩

/-- (a), (b) `infer_proj`: what a derivation of a projection's type consists of. The projected
term's type reduces to the structure `s` applied to its parameters and indices; `s` has one
constructor; the constructor's type, at the structure's levels, is instantiated with the
parameters (`paramsLoop`) and then with `proj s i c` for each earlier dependent field `i`
(`fields`); the answer is the domain of what remains. Out of a proof (`pt`), every dependent
earlier field and the answer must be propositions. The same in both modes, apart from the mode
in which `c` is inferred. -/
theorem proj_inv {C : Checker} {Γ : LCtx} {m : Bool} {s : Name} {idx : Nat} {c T : Expr}
    (h : Derive C (.infer Γ m (.proj s idx c) T)) :
    ∃ E ls info ind k kinfo r pt r' b,
      range c = 0 ∧ idx < 4294967296 ∧ Derive C (.infer Γ m c E) ∧
      getAppFn (C.whnf Γ E) = .const s ls ∧ C.env s = some info ∧ info.ind = some ind ∧ ind.ctors = [k] ∧
      (getAppArgs (C.whnf Γ E)).length = ind.nparams + ind.nindices ∧
      C.env k = some kinfo ∧ kinfo.lparams.length = ls.length ∧
      paramsLoop C Γ (getAppArgs (C.whnf Γ E)) ind.nparams 0 (instType kinfo ls) = some r ∧
      Derive C (.isProp Γ (C.whnf Γ E) pt) ∧ Derive C (.fields Γ pt s c 0 idx r r') ∧
      C.whnf Γ r' = .pi T b ∧ (pt = true → Derive C (.isProp Γ T true)) := by
  cases h with
  | proj hc hidx hE hW hIs hinfo hind hk hlen hkinfo hkl hr hpt hf hw hdp =>
      subst hIs
      exact ⟨_, _, _, _, _, _, _, _, _, _, hc, hidx, hE, hW, hinfo, hind, hk, hlen, hkinfo, hkl, hr, hpt, hf, hw, hdp⟩

/-- `is_prop`: infer-only inference, `ensure_sort`, `normalizes_to_zero`. -/
theorem isProp_iff {C : Checker} {Γ : LCtx} {e : Expr} {b : Bool} :
    Derive C (.isProp Γ e b) ↔ ∃ S l, Derive C (.infer Γ true e S) ∧ ensureSort C Γ S = some l ∧
      b = normalizesToZero l := by
  constructor
  · intro h; cases h with | isProp hS hl => exact ⟨_, _, hS, hl, rfl⟩
  · rintro ⟨S, l, hS, hl, rfl⟩; exact .isProp hS hl

/-! ## Non-degeneracy: wrong mirrors refuted on a concrete checker -/

/-- A small environment: `Nat`, `Bool : Type`, `P : (α β : Type) → α`, `Q.{u} : Sort u`, and the
structure `Sig : Type` with one constructor `Sig.mk : (n : Nat) → F n → Sig`, `F : Nat → Type`. -/
def exEnv (n : Name) : Option ConstInfo :=
  if n = ["Nat"] then some ⟨[], .sort (.succ .zero), false, false, none⟩
  else if n = ["Bool"] then some ⟨[], .sort (.succ .zero), false, false, none⟩
  else if n = ["P"] then some ⟨[], .pi (.sort (.succ .zero)) (.pi (.sort (.succ .zero)) (.bvar 1)), false, false, none⟩
  else if n = ["Q"] then some ⟨[0], .sort (.param 0), false, false, none⟩
  else if n = ["F"] then some ⟨[], .pi natType (.sort (.succ .zero)), false, false, none⟩
  else if n = ["Sig"] then some ⟨[], .sort (.succ .zero), false, false, some ⟨0, 0, [["Sig", "mk"]]⟩⟩
  else if n = ["Sig", "mk"] then
    some ⟨[], .pi natType (.pi (.app (.const ["F"] []) (.bvar 0)) (.const ["Sig"] [])), false, false, none⟩
  else if n = ["s"] then some ⟨[], .const ["Sig"] [], false, false, none⟩
  else none

/-- Structural equality of levels, written out (the derived instances' auxiliary definitions are
private to their module, so a challenge could not restate them). -/
def levelEq : Level → Level → Bool
  | .zero, .zero => true
  | .succ a, .succ b => levelEq a b
  | .max a b, .max c d | .imax a b, .imax c d => levelEq a c && levelEq b d
  | .param m, .param n => m == n
  | _, _ => false

def levelsEq : List Level → List Level → Bool
  | [], [] => true
  | a :: as, b :: bs => levelEq a b && levelsEq as bs
  | _, _ => false

/-- Structural equality of terms. -/
def exprEq : Expr → Expr → Bool
  | .bvar i, .bvar j | .fvar i, .fvar j | .lit i, .lit j => i == j
  | .sort a, .sort b => levelEq a b
  | .const m as, .const n bs => m == n && levelsEq as bs
  | .app f a, .app g b | .lam f a, .lam g b | .pi f a, .pi g b => exprEq f g && exprEq a b
  | .letE t v b, .letE t' v' b' => exprEq t t' && exprEq v v' && exprEq b b'
  | .mdata e, .mdata e' => exprEq e e'
  | .proj s i e, .proj s' i' e' => s == s' && i == i' && exprEq e e'
  | _, _ => false

/-- A concrete checker: `whnf` the identity, `is_def_eq` syntactic equality, fresh names the
context length. Enough to tell the rules apart. -/
def exC : Checker where
  env := exEnv
  safety := .safe
  lparams := none
  natOK := fun _ => true
  whnf := fun _ e => e
  isDefEq := fun _ _ a b => exprEq a b
  fresh := fun Γ => Γ.length

def lv1 : Level := .succ .zero
def lv2 : Level := .succ lv1

/-- `∀ (α : Type) (p : Prop), p`. -/
def ePi : Expr := .pi (.sort lv1) (.pi (.sort .zero) (.bvar 0))

/-- `infer_pi` folds `mk_imax`: `∀ (α : Type) (p : Prop), p` is a `Prop`, in both modes; a fold
with `max` would make it a `Sort 2`, which neither mode derives. -/
theorem pi_imax_example :
    Derive exC (.infer [] false ePi (.sort .zero)) ∧ Derive exC (.infer [] true ePi (.sort .zero)) ∧
    [lv2, lv1].foldr mkImax .zero = .zero ∧ [lv2, lv1].foldr mkMax2 .zero = lv2 ∧
    ∀ m, ¬ Derive exC (.infer [] m ePi (.sort lv2)) := by
  have h : Derive exC (.infer [] false ePi (.sort .zero)) := inferF_sound (n := 10) rfl
  refine ⟨h, derive_only h, rfl, rfl, fun m h' => ?_⟩
  have h0 : Derive exC (.infer [] m ePi (.sort .zero)) := by
    cases m
    · exact h
    · exact derive_only h
  have := derive_det h0 h'
  cases this

/-- `P Nat Bool`. -/
def eApp : Expr := .app (.app (.const ["P"] []) (.const ["Nat"] [])) (.const ["Bool"] [])

/-- `infer_app` instantiates in argument order: `P Nat Bool : Nat`, in both modes, not `Bool`. -/
theorem app_order_example :
    Derive exC (.infer [] false eApp (.const ["Nat"] [])) ∧ Derive exC (.infer [] true eApp (.const ["Nat"] [])) ∧
    ∀ m, ¬ Derive exC (.infer [] m eApp (.const ["Bool"] [])) := by
  have h : Derive exC (.infer [] false eApp (.const ["Nat"] [])) := inferF_sound (n := 10) rfl
  refine ⟨h, derive_only h, fun m h' => ?_⟩
  have h0 : Derive exC (.infer [] m eApp (.const ["Nat"] [])) := by
    cases m
    · exact h
    · exact derive_only h
  have := derive_det h0 h'
  have h1 := (List.cons.inj (Formalization.Kernel.Expr.Expr.const.inj this).1).1
  exact absurd h1 (by decide)

/-- `P 0 Bool`: the first argument is a number where a type is expected. -/
def eBad : Expr := .app (.app (.const ["P"] []) (.lit 0)) (.const ["Bool"] [])

/-- Skipping the argument check is observable: infer-only mode gives `P 0 Bool` the "type" `0`;
checking mode derives nothing, because `Nat` is not `is_def_eq` to `Type`. -/
theorem skip_arg_check_example :
    Derive exC (.infer [] true eBad (.lit 0)) ∧ ∀ T, ¬ Derive exC (.infer [] false eBad T) := by
  refine ⟨inferF_sound (n := 10) rfl, fun T h => ?_⟩
  obtain ⟨_, F, d, b, A, hf, hp, _, _, _⟩ := app_check_iff.1 h
  obtain ⟨_, F', d', b', A', hf', hp', ha', hd', rfl⟩ := app_check_iff.1 hf
  obtain ⟨info, hk, _, _, rfl⟩ := const_iff.1 hf'
  obtain ⟨_, rfl⟩ := lit_iff.1 ha'
  cases hk
  cases hp'
  cases hd'

/-- The level count is checked in infer-only mode too: `Q` takes one level. -/
theorem const_count_example (m : Bool) (T : Expr) : ¬ Derive exC (.infer [] m (.const ["Q"] []) T) := by
  intro h
  obtain ⟨info, hk, hl, _, _⟩ := const_iff.1 h
  cases hk
  cases hl

/-- `Sig.2 s : F (Sig.1 s)`: the earlier field is substituted by its projection. -/
theorem proj_example :
    Derive exC (.infer [] false (.proj ["Sig"] 1 (.const ["s"] []))
      (.app (.const ["F"] []) (.proj ["Sig"] 0 (.const ["s"] [])))) := inferF_sound (n := 10) rfl

end Formalization.Kernel.Infer
