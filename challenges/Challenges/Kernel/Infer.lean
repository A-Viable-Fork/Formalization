/-
Challenge for Formalization/Kernel/Infer.lean (draft node for the typing rules of
`infer_type_core` at 470d5ce, type_checker.cpp 62-83 and 93-372).

Written from the solution's source and kept identical to it in every definition: the checker's
state and oracles (`Decl`, `LCtx`, `find`, `IndInfo`, `ConstInfo`, `Safety`, `Checker`), the
auxiliary functions (`undefParam`, `checkLevel`, `safetyOK`, `instLevels`, `instType`, `natType`,
`isEagerReduce`, `ensureSort`, `ensurePi`, `mkBindingLoop`, `mkBinding`, `slice`, `appLoop`,
`appOnlyType`, `paramsLoop`), the judgments and rules (`Goal`, `Derive`), the executable mirror
(`inferF`, `lamF`, `piF`, `letF`, `projF`, `fieldsF`, `isPropF`), `Goal.only`, the closedness
hypotheses and the example checker and terms. Every definition is compared in full by comparator,
none is a hole, and none derives an instance. The statements are the solution's, with `sorry`
proofs; the solution's auxiliary lemmas are not restated.

The claims: the executable mirror is sound for the relation; each rule's type in each mode, with
its checks in checking mode; checking mode implies infer-only mode with the same type, and per
rule the converse given the skipped checks; the relation is a function; closed in, closed out;
`imax` against `max`, argument order, a skipped argument check, the level count and a dependent
projection on a concrete checker.
-/
import Challenges.Kernel.DeBruijn
import Challenges.Kernel.LevelInst

namespace Formalization.Kernel.Infer

open Formalization.Kernel.Level (Level normalizesToZero)

open Formalization.Kernel.Expr (Expr Name)

open Formalization.Kernel.Expr.Expr (mkAppN getAppFn getAppArgs)

open Formalization.Kernel.DeBruijn (range instantiate instantiateRev abstract lower hasLooseBVar instantiateRev_eq instantiate_zero instantiateRev_eq_instantiate instSubst subst_subst range_instantiate_closed range_instantiateRev_closed range_instantiate range_abstract lower_eq_instantiate cheapBeta nth fvars subst scons up rename)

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

/-- What the executable mirror answers is derivable. -/
theorem inferF_sound {C : Checker} {n : Nat} {Γ : LCtx} {m : Bool} {e T : Expr}
    (h : inferF C n Γ m e = some T) : Derive C (.infer Γ m e T) :=
  sorry

/-! ## Substitution and list facts for the application spine -/

/-- Instantiating a Pi instantiates its body under one binder. -/
theorem instRev_pi (t b : Expr) (vs : List Expr) :
    instantiateRev (.pi t b) vs = .pi (instantiateRev t vs) (subst (up (instSubst 0 vs.reverse)) b) :=
  sorry

/-- Instantiating the body of an instantiated Pi with one more argument is instantiating the
original body with all of them: batch instantiation is successive instantiation. -/
theorem instantiate_up (b a : Expr) (vs : List Expr) :
    instantiate (subst (up (instSubst 0 vs.reverse)) b) 0 [a] = instantiateRev b (vs ++ [a]) :=
  sorry

/-! ## The infer-only application path agrees with the checking path -/

/-- The last step of the infer-only loop, on the argument appended last. -/
def appStep (C : Checker) (Γ : LCtx) (args : List Expr) (a : Expr) : Option (Expr × Nat) → Option (Expr × Nat)
  | some (fT, j) => appLoop C Γ (args ++ [a]) [a] fT args.length j
  | none => none

/-- The crux: if the infer-only path gives `F` for `f args` and `F` is (or reduces to) a Pi with
body `b`, it gives `b[a]` for `f args a`, which is what the checking path returns. -/
theorem appOnly_snoc (C : Checker) (Γ : LCtx) (args : List Expr) (a F0 F d b : Expr)
    (h : appOnlyType C Γ args F0 = some F) (hp : ensurePi C Γ F = some (d, b)) :
    appOnlyType C Γ (args ++ [a]) F0 = some (instantiate b 0 [a]) :=
  sorry

/-- The same judgment with `infer_only` set. -/
def Goal.only : Goal → Goal
  | .infer Γ _ e T => .infer Γ true e T
  | .lam Γ _ fv e T => .lam Γ true fv e T
  | .pi Γ _ fv us e T => .pi Γ true fv us e T
  | .letE Γ _ fv e T => .letE Γ true fv e T
  | g => g

/-- (c) Whatever checking mode derives, infer-only mode derives, with the same type: setting
`infer_only` only removes checks. For the application this is the agreement of the two
algorithms (`appOnly_snoc`); for every other rule the infer-only rule has a subset of the
premises. No hypothesis on `whnf` or `is_def_eq`. -/
theorem derive_only {C : Checker} {g : Goal} (h : Derive C g) : Derive C g.only :=
  sorry

/-- (c), at the entry point: if `check` (infer_only = false) returns `T`, `infer_type`
(infer_only = true) returns `T`. -/
theorem check_infer_only {C : Checker} {Γ : LCtx} {e T : Expr} (h : Derive C (.infer Γ false e T)) :
    Derive C (.infer Γ true e T) :=
  sorry

/-! ## The relation is a function -/

/-- The output of a judgment is determined by its inputs. -/
def Goal.Det (C : Checker) : Goal → Prop
  | .infer Γ m e T => ∀ T', Derive C (.infer Γ m e T') → T = T'
  | .lam Γ m fv e T => ∀ T', Derive C (.lam Γ m fv e T') → T = T'
  | .pi Γ m fv us e T => ∀ T', Derive C (.pi Γ m fv us e T') → T = T'
  | .letE Γ m fv e T => ∀ T', Derive C (.letE Γ m fv e T') → T = T'
  | .fields Γ pt I c i idx r T => ∀ T', Derive C (.fields Γ pt I c i idx r T') → T = T'
  | .isProp Γ e b => ∀ b', Derive C (.isProp Γ e b') → b = b'

/-- The inferred type is unique, in each mode. -/
theorem derive_det {C : Checker} {Γ : LCtx} {m : Bool} {e T T' : Expr}
    (h : Derive C (.infer Γ m e T)) (h' : Derive C (.infer Γ m e T')) : T = T' :=
  sorry

/-! ## (d) Closed in, closed out -/

/-- Every declared type and value in the context is closed. -/
def CtxClosed (Γ : LCtx) : Prop := ∀ d ∈ Γ, range d.type = 0 ∧ ∀ v, d.value = some v → range v = 0

/-- Every constant's type is closed (the kernel checks a declaration's type before adding it). -/
def EnvClosed (C : Checker) : Prop := ∀ n info, C.env n = some info → range info.type = 0

/-- `whnf` keeps closed terms closed. -/
def WhnfClosed (C : Checker) : Prop := ∀ Γ e, range e = 0 → range (C.whnf Γ e) = 0

/-- What closedness says about each judgment. -/
def Goal.Closed : Goal → Prop
  | .infer Γ _ _ T => CtxClosed Γ → range T = 0
  | .lam Γ _ fv e T => CtxClosed Γ → (∀ y ∈ fv, (find Γ y).isSome = true) → range e ≤ fv.length → range T = 0
  | .pi _ _ _ _ _ T => range T = 0
  | .letE Γ _ fv e T => CtxClosed Γ → (∀ y ∈ fv, (find Γ y).isSome = true) → range e ≤ fv.length → range T = 0
  | .fields _ _ _ c _ _ r T => range c = 0 → range r = 0 → range T = 0
  | .isProp _ _ _ => True

/-- (d) In a closed context, with closed constant types and a `whnf` that keeps terms closed,
every inferred type is closed, in both modes. (The input is closed by the guard of
`infer_type_core`, a premise of every rule that is not on an atom.) -/
theorem derive_closed {C : Checker} (hE : EnvClosed C) (hW : WhnfClosed C) {Γ : LCtx} {m : Bool}
    {e T : Expr} (hΓ : CtxClosed Γ) (h : Derive C (.infer Γ m e T)) : range T = 0 :=
  sorry

/-! ## (a), (b): each rule, in each mode -/

/-- `infer_fvar`: the declared type; an unknown free variable throws. -/
theorem fvar_iff {C : Checker} {Γ : LCtx} {m : Bool} {x : Nat} {T : Expr} :
    Derive C (.infer Γ m (.fvar x) T) ↔ ∃ d, find Γ x = some d ∧ T = d.type :=
  sorry

/-- `infer_lit`: `Nat`, within the size guard (in both modes). -/
theorem lit_iff {C : Checker} {Γ : LCtx} {m : Bool} {n : Nat} {T : Expr} :
    Derive C (.infer Γ m (.lit n) T) ↔ C.natOK n = true ∧ T = natType :=
  sorry

/-- `Sort l : Sort (succ l)`; `check_level` only in checking mode. -/
theorem sort_iff {C : Checker} {Γ : LCtx} {m : Bool} {l : Level} {T : Expr} :
    Derive C (.infer Γ m (.sort l) T) ↔ (m = true ∨ checkLevel C l = true) ∧ T = .sort (.succ l) :=
  sorry

/-- `infer_constant`: the type instantiated at the given levels. The level count is checked in
both modes; safety and `check_level` only in checking mode. -/
theorem const_iff {C : Checker} {Γ : LCtx} {m : Bool} {n : Name} {ls : List Level} {T : Expr} :
    Derive C (.infer Γ m (.const n ls) T) ↔ ∃ info, C.env n = some info ∧ info.lparams.length = ls.length ∧
      (m = false → safetyOK C info = true ∧ ls.all (checkLevel C) = true) ∧ T = instType info ls :=
  sorry

/-- `MData`: transparent. -/
theorem mdata_iff {C : Checker} {Γ : LCtx} {m : Bool} {e T : Expr} :
    Derive C (.infer Γ m (.mdata e) T) ↔ range e = 0 ∧ Derive C (.infer Γ m e T) :=
  sorry

/-- (a), (b) `infer_app`, checking mode: the function's type is a Pi (after `whnf` if needed),
the argument's type is `is_def_eq` to its domain, and the type is the codomain instantiated
with the argument. -/
theorem app_check_iff {C : Checker} {Γ : LCtx} {f a T : Expr} :
    Derive C (.infer Γ false (.app f a) T) ↔ range (.app f a) = 0 ∧ ∃ F d b A,
      Derive C (.infer Γ false f F) ∧ ensurePi C Γ F = some (d, b) ∧ Derive C (.infer Γ false a A) ∧
      C.isDefEq Γ (isEagerReduce a) A d = true ∧ T = instantiate b 0 [a] :=
  sorry

/-- `infer_app`, infer-only mode: the head's type walked along the spine. -/
theorem app_only_iff {C : Checker} {Γ : LCtx} {f a T : Expr} :
    Derive C (.infer Γ true (.app f a) T) ↔ range (.app f a) = 0 ∧ ∃ F0,
      Derive C (.infer Γ true (getAppFn f) F0) ∧ appOnlyType C Γ (getAppArgs f ++ [a]) F0 = some T :=
  sorry

/-- (a) `infer_app`, infer-only mode, in the checking path's terms: when the function's
infer-only type is (or reduces to) a Pi, the type is its codomain instantiated with the argument. -/
theorem app_only_type {C : Checker} {Γ : LCtx} {f a F d b : Expr} (hr : range (.app f a) = 0)
    (hf : Derive C (.infer Γ true f F)) (hp : ensurePi C Γ F = some (d, b)) :
    Derive C (.infer Γ true (.app f a) (instantiate b 0 [a])) :=
  sorry

/-- (c) for `infer_app`: an infer-only answer, plus exactly the checks the checking path makes
(the subterms check, the function's type is a Pi, the argument's type is `is_def_eq` to the
domain), is the checking answer. -/
theorem app_check_of_only {C : Checker} {Γ : LCtx} {f a T F d b A : Expr}
    (h : Derive C (.infer Γ true (.app f a) T)) (hf : Derive C (.infer Γ false f F))
    (hp : ensurePi C Γ F = some (d, b)) (ha : Derive C (.infer Γ false a A))
    (hd : C.isDefEq Γ (isEagerReduce a) A d = true) : Derive C (.infer Γ false (.app f a) T) :=
  sorry

/-- (c) for constants: the infer-only answer plus safety and `check_level` is the checking one. -/
theorem const_check_of_only {C : Checker} {Γ : LCtx} {n : Name} {ls : List Level} {T : Expr}
    {info : ConstInfo} (h : Derive C (.infer Γ true (.const n ls) T)) (hk : C.env n = some info)
    (hs : safetyOK C info = true) (ha : ls.all (checkLevel C) = true) :
    Derive C (.infer Γ false (.const n ls) T) :=
  sorry

/-- (c) for sorts: the infer-only answer plus `check_level` is the checking one. -/
theorem sort_check_of_only {C : Checker} {Γ : LCtx} {l : Level} {T : Expr}
    (h : Derive C (.infer Γ true (.sort l) T)) (hl : checkLevel C l = true) :
    Derive C (.infer Γ false (.sort l) T) :=
  sorry

/-- (a) `infer_pi`, one binder (the body is not a Pi): the domain's and the opened body's types
must be sorts, in both modes, and the type is `Sort (mk_imax l₁ l₂)`. -/
theorem pi_one_iff {C : Checker} {Γ : LCtx} {m : Bool} {t b T : Expr} (hb : ∀ t' b', b ≠ .pi t' b') :
    Derive C (.infer Γ m (.pi t b) T) ↔ range (.pi t b) = 0 ∧ ∃ S₁ l₁ S₂ l₂,
      Derive C (.infer Γ m t S₁) ∧ ensureSort C Γ S₁ = some l₁ ∧
      Derive C (.infer (⟨C.fresh Γ, t, none⟩ :: Γ) m (instantiateRev b [.fvar (C.fresh Γ)]) S₂) ∧
      ensureSort C (⟨C.fresh Γ, t, none⟩ :: Γ) S₂ = some l₂ ∧ T = .sort (mkImax l₁ l₂) :=
  sorry

/-- What a judgment of the Pi loop says about its output. -/
def Goal.PiSort : Goal → Prop
  | .pi _ _ _ us _ T => ∃ us' l, T = .sort ((us ++ us').foldr mkImax l)
  | _ => True

/-- (a) `infer_pi`, any telescope: `Sort` of `mk_imax` folded from the last domain out, over the
domain levels and the codomain's level. -/
theorem pi_sort {C : Checker} {Γ : LCtx} {m : Bool} {t b T : Expr} (h : Derive C (.infer Γ m (.pi t b) T)) :
    ∃ (us : List Level) (l : Level), T = .sort (us.foldr mkImax l) :=
  sorry

theorem mkBinding_one_pi (Γ : LCtx) (x : Nat) (t r : Expr) :
    mkBinding false false (⟨x, t, none⟩ :: Γ) [x] r = .pi t (abstract r [x]) :=
  sorry

/-- (a), (b) `infer_lambda`, one binder (the body is not a lambda): in checking mode the domain's
type must be a sort; the type is the Pi over the same domain of the opened body's type
(`cheap_beta_reduce`d) with the fresh variable abstracted. -/
theorem lam_one_iff {C : Checker} {Γ : LCtx} {m : Bool} {t b T : Expr} (hb : ∀ t' b', b ≠ .lam t' b') :
    Derive C (.infer Γ m (.lam t b) T) ↔ range (.lam t b) = 0 ∧
      (m = false → ∃ S l, Derive C (.infer Γ false t S) ∧ ensureSort C Γ S = some l) ∧ ∃ R,
      Derive C (.infer (⟨C.fresh Γ, t, none⟩ :: Γ) m (instantiateRev b [.fvar (C.fresh Γ)]) R) ∧
      T = .pi t (abstract (cheapBeta R) [C.fresh Γ]) :=
  sorry

theorem mkBinding_one_let (Γ : LCtx) (x : Nat) (t v r : Expr) :
    mkBinding false true (⟨x, t, some v⟩ :: Γ) [x] r =
      if hasLooseBVar (abstract r [x]) 0 then .letE t v (abstract r [x]) else lower (abstract r [x]) 1 1 :=
  sorry

/-- (a), (b) `infer_let`, one `let` (the body is not a `let`): in checking mode the declared
type's type must be a sort and the value's type `is_def_eq` to it; the type is the opened body's
type (`cheap_beta_reduce`d) with the variable abstracted, under a `let` when it is used. -/
theorem let_one_iff {C : Checker} {Γ : LCtx} {m : Bool} {t v b T : Expr} (hb : ∀ t' v' b', b ≠ .letE t' v' b') :
    Derive C (.infer Γ m (.letE t v b) T) ↔ range (.letE t v b) = 0 ∧
      (m = false → ∃ S l V, Derive C (.infer Γ false t S) ∧ ensureSort C Γ S = some l ∧
        Derive C (.infer Γ false v V) ∧ C.isDefEq Γ false V t = true) ∧ ∃ R,
      Derive C (.infer (⟨C.fresh Γ, t, some v⟩ :: Γ) m (instantiateRev b [.fvar (C.fresh Γ)]) R) ∧
      T = mkBinding false true (⟨C.fresh Γ, t, some v⟩ :: Γ) [C.fresh Γ] (cheapBeta R) :=
  sorry

/-- (a) `infer_let`: the type is `let x := v; B` when the body type `B` (with the variable
abstracted) uses the variable, else `B` with the value substituted (`lower_loose_bvars` on an
unused variable is instantiation, `lower_eq_instantiate`). Either way its zeta step is `B[v]`. -/
theorem let_type (Γ : LCtx) (x : Nat) (t v r : Expr) :
    (mkBinding false true (⟨x, t, some v⟩ :: Γ) [x] r = .letE t v (abstract r [x]) ∧
      hasLooseBVar (abstract r [x]) 0 = true) ∨
    (mkBinding false true (⟨x, t, some v⟩ :: Γ) [x] r = instantiate (abstract r [x]) 0 [v] ∧
      hasLooseBVar (abstract r [x]) 0 = false) :=
  sorry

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
      C.whnf Γ r' = .pi T b ∧ (pt = true → Derive C (.isProp Γ T true)) :=
  sorry

/-- `is_prop`: infer-only inference, `ensure_sort`, `normalizes_to_zero`. -/
theorem isProp_iff {C : Checker} {Γ : LCtx} {e : Expr} {b : Bool} :
    Derive C (.isProp Γ e b) ↔ ∃ S l, Derive C (.infer Γ true e S) ∧ ensureSort C Γ S = some l ∧
      b = normalizesToZero l :=
  sorry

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
    ∀ m, ¬ Derive exC (.infer [] m ePi (.sort lv2)) :=
  sorry

/-- `P Nat Bool`. -/
def eApp : Expr := .app (.app (.const ["P"] []) (.const ["Nat"] [])) (.const ["Bool"] [])

/-- `infer_app` instantiates in argument order: `P Nat Bool : Nat`, in both modes, not `Bool`. -/
theorem app_order_example :
    Derive exC (.infer [] false eApp (.const ["Nat"] [])) ∧ Derive exC (.infer [] true eApp (.const ["Nat"] [])) ∧
    ∀ m, ¬ Derive exC (.infer [] m eApp (.const ["Bool"] [])) :=
  sorry

/-- `P 0 Bool`: the first argument is a number where a type is expected. -/
def eBad : Expr := .app (.app (.const ["P"] []) (.lit 0)) (.const ["Bool"] [])

/-- Skipping the argument check is observable: infer-only mode gives `P 0 Bool` the "type" `0`;
checking mode derives nothing, because `Nat` is not `is_def_eq` to `Type`. -/
theorem skip_arg_check_example :
    Derive exC (.infer [] true eBad (.lit 0)) ∧ ∀ T, ¬ Derive exC (.infer [] false eBad T) :=
  sorry

/-- The level count is checked in infer-only mode too: `Q` takes one level. -/
theorem const_count_example (m : Bool) (T : Expr) : ¬ Derive exC (.infer [] m (.const ["Q"] []) T) :=
  sorry

/-- `Sig.2 s : F (Sig.1 s)`: the earlier field is substituted by its projection. -/
theorem proj_example :
    Derive exC (.infer [] false (.proj ["Sig"] 1 (.const ["s"] []))
      (.app (.const ["F"] []) (.proj ["Sig"] 0 (.const ["s"] [])))) :=
  sorry

end Formalization.Kernel.Infer
