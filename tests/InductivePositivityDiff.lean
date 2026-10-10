/-
Differential test: the mirror of `check_inductive_types`, `check_constructors` and
`check_positivity` (Formalization/Kernel/InductivePositivity.lean) against the compiled kernel's
`Environment.addDecl` on generated inductive declarations.

Declarations: one type `T` or a mutual pair `T`, `U`, with zero or one parameter `(α : Type)`;
`U`'s type is `Type`, `Prop`, `Sort (max 1 0)`, the definition `PTy := Type` (or `PArr :=
Type → Type`, so the telescope is hidden behind delta), has the parameter at `Prop`, or is `PTy`
under one parameter (too few after `whnf`); `T`'s
constructor has zero to two fields drawn from shapes with no occurrence, a recursive occurrence,
positive and negative occurrences, a negative occurrence under a domain, and occurrences hidden
behind definitions and beta redexes that `whnf` unfolds (`PK α := Nat`, `PNeg α := α → Nat`,
`PPos α := Nat → α`, `PNeg2 α := (α → Nat) → Nat`), an occurrence under an opaque constant
(`POpq T`, stuck), and a field `Type` too big for `T : Type`; its result is `T α`, `Nat`, `PId (T α)`
(a valid result hidden behind a definition) or `U α`; a constructor parameter at `PTy`. A
separate family has an index (`T : Nat → Type`) whose constructors return `T 0` or
`T (PCnt T)`, an index that mentions the block (lean4#2125). Every declaration is also sent
unsafe. Occurrences are uniform and not nested, so every rejection comes from the checks
mirrored.

Comparison: the kernel's verdict, its error classified by message (non-positive, non-valid,
universe, parameter mismatch, constructor parameter, field universe, invalid return type, type
error), against the mirror's `checkInductiveTypes` then `checkConstructors`, run on the
kernel's own `whnf`, `infer` (`Kernel.check`), `is_def_eq` and `tc().check`, with the block's
types as axioms for the constructor phase (`declare_inductive_types`). A second run puts
TB-K-WHNF's mirror in the `whnf` slot. Wrong mirrors: positivity ignoring Pi domains, positivity
without `whnf`.

Run: `lake env lean tests/InductivePositivityDiff.lean`.
-/
import Lean
import Formalization
open Lean Meta
open Formalization.Kernel.InductivePositivity
abbrev ME := Formalization.Kernel.Expr.Expr
abbrev ML := Formalization.Kernel.Level.Level
abbrev RREnv := Formalization.Kernel.RecReduce.Env
abbrev MName := Formalization.Kernel.Expr.Name

set_option maxHeartbeats 0
set_option Elab.async false

def PTy : Type 1 := Type
def PArr : Type 1 := Type → Type
def PK (_ : Type) : Type := Nat
def PNeg (α : Type) : Type := α → Nat
def PPos (α : Type) : Type := Nat → α
def PNeg2 (α : Type) : Type := (α → Nat) → Nat
def PId (α : Type) : Type := α
def PCnt (_ : Type) : Nat := 0
opaque POpq : Type → Type

/-! ## Conversions (as in tests/WhnfDiff.lean) -/

structure Tab where
  fvars : Array FVarId
  lps : Array Name
  lpIdx : Std.HashMap Name Nat

def lvlToM (t : Tab) : Level → ML
  | .zero => .zero
  | .succ l => .succ (lvlToM t l)
  | .max a b => .max (lvlToM t a) (lvlToM t b)
  | .imax a b => .imax (lvlToM t a) (lvlToM t b)
  | .param n => .param (t.lpIdx.getD n 999999)
  | .mvar _ => .param 1000000

def lvlOfM (t : Tab) : ML → Level
  | .zero => .zero
  | .succ l => .succ (lvlOfM t l)
  | .max a b => .max (lvlOfM t a) (lvlOfM t b)
  | .imax a b => .imax (lvlOfM t a) (lvlOfM t b)
  | .param i => .param (t.lps[i]?.getD `unknownLevel)

def nameToM : Name → List String
  | .anonymous => []
  | .str p s => nameToM p ++ [s]
  | .num p k => nameToM p ++ [toString k]

def nameOfM (l : List String) : Name := l.foldl (fun n s => .str n s) .anonymous

def toM (t : Tab) : Expr → ME
  | .bvar i => .bvar i
  | .fvar id => .fvar ((t.fvars.findIdx? (· == id)).getD 100000)
  | .mvar _ => .fvar 200000
  | .sort l => .sort (lvlToM t l)
  | .const n ls => .const (nameToM n) (ls.map (lvlToM t))
  | .app f a => .app (toM t f) (toM t a)
  | .lam _ ty b _ => .lam (toM t ty) (toM t b)
  | .forallE _ ty b _ => .pi (toM t ty) (toM t b)
  | .letE _ ty v b _ => .letE (toM t ty) (toM t v) (toM t b)
  | .lit (.natVal n) => .lit n
  | .lit (.strVal s) => .const ["__strlit", s] []
  | .mdata _ e => .mdata (toM t e)
  | .proj s i e => .proj (nameToM s) i (toM t e)

def ofM (t : Tab) : ME → Expr
  | .bvar i => .bvar i
  | .fvar i => .fvar (t.fvars[i]?.getD ⟨`unknownFVar⟩)
  | .sort l => .sort (lvlOfM t l)
  | .const n ls => .const (nameOfM n) (ls.map (lvlOfM t))
  | .app f a => .app (ofM t f) (ofM t a)
  | .lam ty b => .lam `x (ofM t ty) (ofM t b) .default
  | .pi ty b => .forallE `x (ofM t ty) (ofM t b) .default
  | .letE ty v b => .letE `x (ofM t ty) (ofM t v) (ofM t b) false
  | .lit n => .lit (.natVal n)
  | .mdata e => .mdata {} (ofM t e)
  | .proj s i e => .proj (nameOfM s) i (ofM t e)

/-- The local context of a mirror context (newest first). -/
def lctxOf (t : Tab) (Γ : Ctx) : LocalContext :=
  Γ.reverse.foldl (fun lc d => lc.mkLocalDecl (t.fvars[d.id]?.getD ⟨`unknownFVar⟩) `x (ofM t d.type)) {}

/-! ## TB-K-WHNF's mirror over a Lean environment (as in tests/WhnfDiff.lean) -/

def majorInduct (rv : RecursorVal) : Name := Id.run do
  let mut ty := rv.type
  for _ in [0:rv.numParams + rv.numMotives + rv.numMinors + rv.numIndices] do
    match ty with
    | .forallE _ _ b _ => ty := b
    | _ => pure ()
  match ty with
  | .forallE _ d _ _ => match d.getAppFn with
    | .const n _ => return n
    | _ => return .anonymous
  | _ => return .anonymous

def lpsOf (t : Tab) (ns : List Name) : List Nat := ns.map fun p => t.lpIdx.getD p 999999

def mkRREnv (env : Environment) (t : Tab) : RREnv where
  recursor n := match env.find? (nameOfM n) with
    | some (.recInfo rv) => some
      { lparams := lpsOf t rv.levelParams
        nparams := rv.numParams, nindices := rv.numIndices, nmotives := rv.numMotives,
        nminors := rv.numMinors
        rules := rv.rules.map fun r => ⟨nameToM r.ctor, r.nfields, toM t r.rhs⟩
        k := rv.k, majorInduct := nameToM (majorInduct rv) }
    | _ => none
  isCtor n := match env.find? (nameOfM n) with | some (.ctorInfo _) => true | _ => false
  firstCtor n := match env.find? (nameOfM n) with
    | some (.inductInfo v) => v.ctors.head?.map nameToM
    | _ => none
  ctorNParams n := match env.find? (nameOfM n) with | some (.ctorInfo v) => v.numParams | _ => 0
  ctorNFields n := match env.find? (nameOfM n) with | some (.ctorInfo v) => v.numFields | _ => 0
  nonRecStruct n := match env.find? (nameOfM n) with
    | some (.inductInfo v) => v.ctors.length == 1 && v.numIndices == 0 && !v.isRec
    | _ => false

def hintsToM : ReducibilityHints → Formalization.Kernel.Whnf.Hints
  | .opaque => .opaque
  | .abbrev => .abbrev
  | .regular h => .regular h.toNat

def mkFind (env : Environment) (t : Tab) (n : List String) : Option Formalization.Kernel.Whnf.ConstInfo :=
  match env.find? (nameOfM n) with
  | none => none
  | some ci =>
    let kind : Formalization.Kernel.Whnf.Kind := match ci with
      | .defnInfo v => .defn (toM t v.value) (hintsToM v.hints)
      | .thmInfo v => .thm (toM t v.value)
      | .opaqueInfo v => .opaq (toM t v.value)
      | .axiomInfo _ => .axiom
      | .inductInfo _ => .induct
      | .ctorInfo v => .ctor (nameToM v.induct) v.numParams
      | .recInfo _ => .recursor
      | .quotInfo _ => .quot
    some ⟨lpsOf t ci.levelParams, kind⟩

def isPropK (env : Environment) (lctx : LocalContext) (t : Tab) (e : ME) : Bool :=
  match Kernel.check env lctx (ofM t e) with
  | .ok ty => match Kernel.whnf env lctx ty with
    | .ok (.sort l) => Formalization.Kernel.Level.normalizesToZero (lvlToM t l)
    | _ => false
  | .error _ => false

def mkCfg (env : Environment) (lctx : LocalContext) (t : Tab) : Formalization.Kernel.Whnf.Cfg where
  find := mkFind env t
  E := mkRREnv env t
  quotInit := true
  letVal _ := none
  infer e := match Kernel.check env lctx (ofM t e) with | .ok r => toM t r | .error _ => .bvar 77777
  isDefEq a b := match Kernel.isDefEq env lctx (ofM t a) (ofM t b) with | .ok r => r | .error _ => false
  isProp := isPropK env lctx t
  k := 63
  G := Formalization.Kernel.NatLit.refGmp 63
  wb := 8
  M := 128 * 1024 * 1024

/-! ## The oracles -/

/-- The kernel's judgments in environment `env`; with `mirrorWhnf`, TB-K-WHNF's mirror for `whnf`. -/
def oracles (env : Environment) (t : Tab) (mirrorWhnf : Bool) : Oracles where
  whnf Γ e :=
    let lctx := lctxOf t Γ
    if mirrorWhnf then Formalization.Kernel.Whnf.whnf (mkCfg env lctx t) 4096 e
    else match Kernel.whnf env lctx (ofM t e) with
      | .ok r => some (toM t r)
      | .error _ => none
  infer Γ e := match Kernel.check env (lctxOf t Γ) (ofM t e) with
    | .ok r => some (toM t r)
    | .error _ => none
  isDefEq Γ a b := match Kernel.isDefEq env (lctxOf t Γ) (ofM t a) (ofM t b) with
    | .ok r => r
    | .error _ => false
  check e := (Kernel.check env {} (ofM t e)).toBool
  nameOk n := (env.find? (nameOfM n)).isNone
  annot e := toM t (ofM t e).consumeTypeAnnotations
  fresh Γ := Γ.length
  geqFuel := 64

/-! ## Wrong positivity checks, through a copy of the constructor loop -/

def ctorLoopW (pos : Oracles → Block → Nat → Ctx → ME → Except Err Unit) (O : Oracles) (B : Block) (uns : Bool) :
    Nat → Ctx → Nat → ME → Except Err ME
  | 0, _, _, _ => .error .abort
  | n + 1, Γ, i, t =>
    match t with
    | .pi d b =>
      if i < B.params.length then
        match lget B.params i with
        | some p =>
          if O.isDefEq Γ d p.type then ctorLoopW pos O B uns n Γ (i + 1) (Formalization.Kernel.DeBruijn.instantiate b 0 [.fvar p.id])
          else .error .ctorParam
        | none => .error .abort
      else
        match ensureType O Γ d with
        | none => .error .notSort
        | some l =>
          if Formalization.Kernel.InductiveElim.fieldLevelOk Formalization.Kernel.LevelNormalize.isort O.geqFuel B.result l = false then .error .fieldUniverse
          else
            match (if uns then .ok () else pos O B n Γ d) with
            | .error e => .error e
            | .ok () =>
              ctorLoopW pos O B uns n (mkLocal O Γ d :: Γ) (i + 1) (Formalization.Kernel.DeBruijn.instantiate b 0 [.fvar (O.fresh Γ)])
    | t => .ok t

def checkCtorsW (pos : Oracles → Block → Nat → Ctx → ME → Except Err Unit) (O : Oracles) (B : Block) (uns : Bool) (fuel : Nat) :
    Nat → List IndType → Except Err Unit
  | _, [] => .ok ()
  | idx, T :: Ts =>
    let r : Except Err Unit := T.ctors.foldl (fun (acc : Except Err Unit) c => match acc with
      | .error e => .error e
      | .ok () =>
        if O.nameOk c.name = false then .error .name
        else if O.check c.type = false then .error .typeCheck
        else match ctorLoopW pos O B uns fuel B.params.reverse 0 c.type with
          | .error e => .error e
          | .ok t => if validIndAppAt B t idx then .ok () else .error .badReturn) (Except.ok ())
    match r with
    | .error e => .error e
    | .ok () => checkCtorsW pos O B uns fuel (idx + 1) Ts

/-! ## Classification -/

/-- Classes compared: 0 accept, 10 non-positive, 11 non-valid, 6 universe, 3 parameter mismatch,
4 parameter count, 8 constructor parameter, 9 field universe, 12 invalid return, 7 duplicate,
0+20 name, 30 type error (type checking or a sort expected), 99 anything else. -/
def classOfErr (e : Err) : Nat :=
  match e.code with
  | 2 | 5 => 30
  | 0 => 20
  | c => c

def classOfMirror (r : Except Err Unit) : Nat :=
  match r with
  | .ok () => 100
  | .error e => classOfErr e

def has (s p : String) : Bool := (s.splitOn p).length > 1

def classOfKernel : Except Kernel.Exception Kernel.Environment → Nat
  | .ok _ => 100
  | .error (.other msg) =>
    if has msg "non positive occurrence" then 10
    else if has msg "non valid occurrence" then 11
    else if has msg "same universe" then 6
    else if has msg "parameters of all inductive datatypes must match" then 3
    else if has msg "number of parameters mismatch" then 4
    else if has msg "does not match inductive datatypes parameters" then 8
    else if has msg "is too big for the corresponding" then 9
    else if has msg "invalid return type" then 12
    else if has msg "duplicate constructor" then 7
    else 99
  | .error (.alreadyDeclared _ _) => 20
  | .error (.typeExpected _ _ _) | .error (.appTypeMismatch _ _ _ _ _) | .error (.funExpected _ _ _)
  | .error (.unknownConstant _ _) | .error (.exprTypeMismatch _ _ _ _) => 30
  | .error _ => 99

/-! ## Declarations -/

/-- Field shapes, at `k` binders below the parameter. `self k` is `T α` (or `T`). -/
inductive FS | nat | recur | pos | pos2 | neg | negneg | hidK | hidNeg | hidPos | hidNeg2 | beta | betaNeg | opq | big | other
  deriving Repr, BEq

def allFS : List FS := [.nat, .recur, .pos, .pos2, .neg, .negneg, .hidK, .hidNeg, .hidPos, .hidNeg2, .beta, .betaNeg,
  .opq, .big]

def natE : Expr := mkConst ``Nat
def typeE : Expr := .sort 1

def field (self : Nat → Expr) (other : Nat → Expr) (k : Nat) : FS → Expr
  | .nat => natE
  | .recur => self k
  | .pos => .forallE `n natE (self (k + 1)) .default
  | .pos2 => .forallE `n natE (.forallE `m natE (self (k + 2)) .default) .default
  | .neg => .forallE `x (self k) natE .default
  | .negneg => .forallE `f (.forallE `x (self k) natE .default) natE .default
  | .hidK => mkApp (mkConst ``PK) (self k)
  | .hidNeg => mkApp (mkConst ``PNeg) (self k)
  | .hidPos => mkApp (mkConst ``PPos) (self k)
  | .hidNeg2 => mkApp (mkConst ``PNeg2) (self k)
  | .beta => mkApp (.lam `X typeE natE .default) (self k)
  | .betaNeg => mkApp (.lam `X typeE (.forallE `x (.bvar 0) natE .default) .default) (self k)
  | .opq => mkApp (mkConst ``POpq) (self k)
  | .big => typeE
  | .other => other k

inductive Res | good | nat | hidden | other
  deriving Repr, BEq

inductive UKind | type | prop | maxType | pty | paramProp | fewParams
  deriving Repr, BEq

structure Case where
  np : Nat
  mutual_ : Option UKind
  fields : List FS
  res : Res
  ctorParamPTy : Bool
  uns : Bool

def mkDecl (n : Nat) (c : Case) : Declaration × Name × Name := Id.run do
  let T := Name.mkSimple s!"IPD{n}"
  let U := Name.mkSimple s!"IPD{n}u"
  let app (I : Name) (k : Nat) : Expr := if c.np == 1 then mkApp (.const I []) (.bvar k) else .const I []
  let self := app T
  let other := app U
  let nf := c.fields.length
  let res : Expr := match c.res with
    | .good => self nf
    | .nat => natE
    | .hidden => mkApp (mkConst ``PId) (self nf)
    | .other => other nf
  let body := (c.fields.zip (List.range nf)).foldr (fun (f, j) acc =>
    .forallE (Name.mkSimple s!"f{j}") (field self other j f) acc .default) res
  let ctorTy := if c.np == 1 then .forallE `α (if c.ctorParamPTy then mkConst ``PTy else typeE) body .default else body
  let tyT : Expr := if c.np == 1 then .forallE `α typeE typeE .default else typeE
  let uSort : Expr := match c.mutual_ with
    | some .prop => .sort 0
    | some .maxType => .sort (.max 1 0)
    | _ => typeE
  let tyU : Expr := match c.mutual_ with
    | some .pty => if c.np == 1 then mkConst ``PArr else mkConst ``PTy
    | some .fewParams => mkConst ``PTy
    | some .paramProp => if c.np == 1 then .forallE `α (.sort 0) uSort .default else uSort
    | _ => if c.np == 1 then .forallE `α typeE uSort .default else uSort
  let uCtor : Expr := if c.np == 1 then
      .forallE `α (match c.mutual_ with | some .paramProp => .sort 0 | _ => typeE) (other 0) .default
    else other 0
  let types : List InductiveType :=
    [{ name := T, type := tyT, ctors := [{ name := T ++ `mk, type := ctorTy }] }] ++
    (match c.mutual_ with
      | some _ => [{ name := U, type := tyU, ctors := [{ name := U ++ `mk, type := uCtor }] }]
      | none => [])
  (.inductDecl [] c.np types c.uns, T, U)

/-- The index family: `T : Nat → Type`, constructor `T 0` or `T (PCnt T)` after optional fields. -/
def mkIdxDecl (n : Nat) (fields : List FS) (bad : Bool) (uns : Bool) : Declaration × Name × Name := Id.run do
  let T := Name.mkSimple s!"IPI{n}"
  let self (_ : Nat) : Expr := mkApp (.const T []) (mkNatLit 0)
  let nf := fields.length
  let idx : Expr := if bad then mkApp (mkConst ``PCnt) (mkApp (.const T []) (mkNatLit 0)) else mkNatLit 0
  let res := mkApp (.const T []) idx
  let body := (fields.zip (List.range nf)).foldr (fun (f, j) acc =>
    .forallE (Name.mkSimple s!"f{j}") (field self self j f) acc .default) res
  let types : List InductiveType :=
    [{ name := T, type := .forallE `i natE typeE .default, ctors := [{ name := T ++ `mk, type := body }] }]
  (.inductDecl [] 0 types uns, T, T)

/-! ## Running one declaration -/

structure Stats where
  cases : Nat := 0
  accepted : Nat := 0
  byClass : Std.HashMap Nat Nat := {}
  disagreements : Nat := 0
  whnfMirrorDisagreements : Nat := 0
  noDomCaught : Nat := 0
  noWhnfCaught : Nat := 0
  outside : Nat := 0

def declOf (t : Tab) : Declaration → Option Decl
  | .inductDecl lps np types uns => some
    { lparams := lps.map fun p => t.lpIdx.getD p 999999, nparams := np, isUnsafe := uns
      types := types.map fun T => ⟨nameToM T.name, toM t T.type,
        T.ctors.map fun c => ⟨nameToM c.name, toM t c.type⟩⟩ }
  | _ => none

/-- The mirror, `check_inductive_types` in `env0`, then the constructors in `envA` (the block's
types declared). -/
def runMirror (env0 envA : Environment) (t : Tab) (mw : Bool) (d : Decl)
    (pos : Option (Oracles → Block → Nat → Ctx → ME → Except Err Unit)) : Except Err Unit :=
  let fuel := 64
  match checkInductiveTypes (oracles env0 t mw) fuel d with
  | .error e => .error e
  | .ok B =>
    match pos with
    | none => match checkConstructors (oracles envA t mw) B d.isUnsafe fuel 0 d.types with
      | .error e => .error e
      | .ok () => .ok ()
    | some p => checkCtorsW p (oracles envA t mw) B d.isUnsafe fuel 0 d.types

def runCase (t : Tab) (st : Stats) (decl : Declaration) : MetaM Stats := do
  let env0 ← getEnv
  let kres := env0.toKernelEnv.addDecl {} decl
  let kc := classOfKernel kres
  let some d := declOf t decl | return st
  -- the block's types as axioms, for the constructor phase
  let .inductDecl _ _ types _ := decl | return st
  let envA ← withoutModifyingEnv do
    for T in types do
      match (← getEnv).toKernelEnv.addDecl {} (.axiomDecl { name := T.name, levelParams := [], type := T.type, isUnsafe := false }) with
      | .ok e => modifyEnv fun _ => Environment.ofKernelEnv e
      | .error _ => pure ()
    getEnv
  let mc := classOfMirror (runMirror env0 envA t false d none)
  let mcw := classOfMirror (runMirror env0 envA t true d none)
  let mut st := { st with cases := st.cases + 1, byClass := st.byClass.insert kc ((st.byClass.getD kc 0) + 1) }
  if kc == 100 then st := { st with accepted := st.accepted + 1 }
  if kc == 99 then st := { st with outside := st.outside + 1 }
  if mc != kc then
    st := { st with disagreements := st.disagreements + 1 }
    if st.disagreements ≤ 10 then
      IO.println s!"disagreement: kernel {kc}, mirror {mc} on {repr (types.map (·.name))}"
      match kres with
      | .error (.other m) => IO.println s!"  kernel: {m}"
      | _ => pure ()
      for T in types do
        IO.println s!"  {T.name} : {T.type}"
        for c in T.ctors do IO.println s!"    {c.name} : {c.type}"
  if mcw != kc then
    st := { st with whnfMirrorDisagreements := st.whnfMirrorDisagreements + 1 }
    if st.whnfMirrorDisagreements ≤ 5 then IO.println s!"whnf-mirror run: kernel {kc}, mirror {mcw}"
  let nd := classOfMirror (runMirror env0 envA t false d (some checkPosNoDom))
  let nw := classOfMirror (runMirror env0 envA t false d (some checkPosNoWhnf))
  if nd != kc then st := { st with noDomCaught := st.noDomCaught + 1 }
  if nw != kc then st := { st with noWhnfCaught := st.noWhnfCaught + 1 }
  return st

def fieldLists : List (List FS) :=
  [[]] ++ allFS.map (fun a => [a]) ++
    ([FS.nat, .recur, .neg, .hidK, .hidNeg, .pos].flatMap fun a => allFS.map fun b => [a, b])

def run : MetaM Unit := do
  let t0 ← IO.monoMsNow
  let mut fvars : Array FVarId := #[]
  for i in [0:64] do fvars := fvars.push ⟨Name.mkNum `_ipd i⟩
  let t : Tab := { fvars, lps := #[], lpIdx := {} }
  let mut st : Stats := {}
  let mut n := 0
  for np in [0, 1] do
    for mu in [none, some UKind.type, some .prop, some .maxType, some .pty, some .paramProp, some .fewParams] do
      for fs in fieldLists do
        for res in [Res.good, .nat, .hidden, .other] do
          if res == .other && mu.isNone then continue
          for uns in [false, true] do
            -- the mutual variants and wrong results only on short field lists
            if (mu.isSome || res != .good || uns) && fs.length > 1 then continue
            n := n + 1
            let (decl, _, _) := mkDecl n { np, mutual_ := mu, fields := fs, res, ctorParamPTy := false, uns }
            st ← runCase t st decl
    -- a constructor parameter at the definition `PTy`
    for fs in allFS.map (fun a => [a]) do
      n := n + 1
      let (decl, _, _) := mkDecl n { np := 1, mutual_ := none, fields := fs, res := .good, ctorParamPTy := true, uns := false }
      st ← runCase t st decl
  for fs in [[]] ++ allFS.map (fun a => [a]) do
    for bad in [false, true] do
      for uns in [false, true] do
        n := n + 1
        let (decl, _, _) := mkIdxDecl n fs bad uns
        st ← runCase t st decl
  -- the verdict on each single field shape and result, safe, no parameter, one type
  let mut shapes : List String := []
  for f in allFS do
    n := n + 1
    let (decl, _, _) := mkDecl n { np := 0, mutual_ := none, fields := [f], res := .good, ctorParamPTy := false, uns := false }
    shapes := shapes ++ [s!"{repr f}:{classOfKernel ((← getEnv).toKernelEnv.addDecl {} decl)}"]
  for r in [Res.nat, .hidden] do
    n := n + 1
    let (decl, _, _) := mkDecl n { np := 0, mutual_ := none, fields := [], res := r, ctorParamPTy := false, uns := false }
    shapes := shapes ++ [s!"result {repr r}:{classOfKernel ((← getEnv).toKernelEnv.addDecl {} decl)}"]
  let t1 ← IO.monoMsNow
  IO.println s!"single shapes (kernel class): {shapes}"
  IO.println s!"declarations {st.cases}, accepted {st.accepted}, outside the mirrored checks {st.outside}"
  let classes := st.byClass.toList.toArray.qsort (fun a b => a.1 < b.1)
  IO.println s!"kernel classes (class, count): {classes.toList}"
  IO.println s!"wrong mirrors caught: ignoring Pi domains {st.noDomCaught}, without whnf {st.noWhnfCaught}"
  IO.println s!"whnf-mirror run disagreements {st.whnfMirrorDisagreements}"
  IO.println s!"positivity disagreements {st.disagreements}; {t1 - t0} ms"

#eval run
