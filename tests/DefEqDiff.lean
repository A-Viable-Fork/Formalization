/-
Differential test: the definitional-equality mirror (Formalization/Kernel/DefEq.lean) against the
compiled kernel's `is_def_eq` (`Kernel.isDefEq`, a fresh type checker per call).

The mirror runs on the kernel's own judgments: inference is `Kernel.check`, `whnf` is
`Kernel.whnf`, both in the local context extended by the free variables the mirror's binder rule
introduced; `whnf_core` is the TB-K-WHNF mirror (`Whnf.whnfCore`, fuel 4096) over the same
oracles; `reduce_nat` is the TB-K-WHNF option-monad mirror over the kernel's `whnf`; `is_prop` is
the TB-K-ISPROP mirror over those. The environment is read through `Environment.find?`. String
literals are not generated (the term mirror has none).

Environment: a non-recursive structure with two fields, a structure with no fields (unit-like),
a proposition with two proofs in the local context, regular definitions of heights h, h + 1,
h + 2 and a second of height h + 1, an abbreviation, two definitions with opaque hints (through
`addDecl`), two theorems, an `opaque` constant, an axiom, and the Prelude. Terms are grouped by
type (natural numbers with offsets and literals, proofs, functions, structures, unit-like
values, booleans, sorts, binders) and every ordered pair in a group is compared, both orders.

Rule coverage is measured on each pair at the top, after `whnf_core(·, false, true)` as the code
does: which of the binder rule, proof irrelevance, offsets, `reduce_nat`, lazy delta with
different heights, with equal heights, eta, structure eta, unit-like and the `Bool.true` shortcut
apply. Wrong mirrors: proof irrelevance without the `Prop` check, eta expanding the lambda side,
and a lazy step that unfolds the lower height.

Modes. CI (the default, about 25 s): every fifth pair of the natural-number group and every second
of the function group, all pairs of the others; the wrong mirrors only on the groups they target,
at fuel 24 (eta expanding the lambda side re-expands its own result until the fuel runs out, and
such an abort counts as caught); the lower-height mirror is not run. Full (`DEFEQ_FULL=1`, about
4 minutes): every pair, and the lower-height mirror on the natural-number and function groups.

Run: `lake env lean tests/DefEqDiff.lean`.
-/
import Lean
import Formalization
open Lean Meta
open Formalization.Kernel.Whnf (Hints Kind ConstInfo isDelta)
open Formalization.Kernel.DefEq
abbrev ME := Formalization.Kernel.Expr.Expr
abbrev ML := Formalization.Kernel.Level.Level
abbrev RREnv := Formalization.Kernel.RecReduce.Env
abbrev WCfg := Formalization.Kernel.Whnf.Cfg
abbrev DCfg := Formalization.Kernel.DefEq.Cfg

set_option maxHeartbeats 0
set_option Elab.async false

structure DPt where
  x : Nat
  y : Nat

structure DUnit where
  mk ::

def dh1 (n : Nat) : Nat := Nat.succ n
def dh2 (n : Nat) : Nat := dh1 n
def dh3 (n : Nat) : Nat := dh2 n
def dk2 (n : Nat) : Nat := dh1 n
@[reducible] def dab (n : Nat) : Nat := Nat.succ n
def dpt : DPt := ⟨1, 2⟩
def dfn : Nat → Nat := Nat.succ
def did (n : Nat) : Nat := n
theorem dthm : True := trivial
theorem dthm2 : True := True.intro
opaque dop : Nat
axiom dax : Nat
def dP : Prop := True
theorem dprf : dP := trivial
def dfive : Nat := 5

/-! ## Conversions -/

structure Tab where
  fvars : Array FVarId
  idx : Std.HashMap FVarId Nat
  lps : Array Name
  lpIdx : Std.HashMap Name Nat
  /-- The environment view, converted once for the constants the terms can reach. -/
  found : Std.HashMap (List String) ConstInfo := {}
  recs : Std.HashMap (List String) Formalization.Kernel.RecReduce.RecVal := {}

/-- The free variable the mirror's counter value `i` stands for. -/
def freshId (i : Nat) : FVarId := ⟨Name.mkSimple s!"_dm{i}"⟩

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
  | .fvar id => .fvar (t.idx.getD id 100000)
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
  | .fvar i => .fvar (if h : i < t.fvars.size then t.fvars[i] else freshId i)
  | .sort l => .sort (lvlOfM t l)
  | .const n ls => .const (nameOfM n) (ls.map (lvlOfM t))
  | .app f a => .app (ofM t f) (ofM t a)
  | .lam ty b => .lam `x (ofM t ty) (ofM t b) .default
  | .pi ty b => .forallE `x (ofM t ty) (ofM t b) .default
  | .letE ty v b => .letE `x (ofM t ty) (ofM t v) (ofM t b) false
  | .lit n => .lit (.natVal n)
  | .mdata e => .mdata {} (ofM t e)
  | .proj s i e => .proj (nameOfM s) i (ofM t e)

/-- The local context and table extended by the mirror's binder variables (latest first). -/
def extend (lctx : LocalContext) (t : Tab) (Γ : LCtx) : LocalContext × Tab := Id.run do
  let mut l := lctx
  let mut t := t
  for (x, _) in Γ do
    t := { t with idx := t.idx.insert (freshId x) x }
  for (x, ty) in Γ.reverse do
    l := l.mkLocalDecl (freshId x) (Name.mkSimple s!"x{x}") (ofM t ty)
  return (l, t)

/-! ## The environment as the mirrors read it -/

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
  recursor n := if let some r := t.recs.get? n then some r else
    match env.find? (nameOfM n) with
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

def hintsToM : ReducibilityHints → Hints
  | .opaque => .opaque
  | .abbrev => .abbrev
  | .regular h => .regular h.toNat

def mkFind (env : Environment) (t : Tab) (n : List String) : Option ConstInfo :=
  if let some ci := t.found.get? n then some ci else
  match env.find? (nameOfM n) with
  | none => none
  | some ci =>
    let kind : Kind := match ci with
      | .defnInfo v => .defn (toM t v.value) (hintsToM v.hints)
      | .thmInfo v => .thm (toM t v.value)
      | .opaqueInfo v => .opaq (toM t v.value)
      | .axiomInfo _ => .axiom
      | .inductInfo _ => .induct
      | .ctorInfo v => .ctor (nameToM v.induct) v.numParams
      | .recInfo _ => .recursor
      | .quotInfo _ => .quot
    some ⟨lpsOf t ci.levelParams, kind⟩

def kWhnf (env : Environment) (l : LocalContext) (t : Tab) (e : ME) : Option ME :=
  match Kernel.whnf env l (ofM t e) with | .ok r => some (toM t r) | .error _ => none

def kInfer (env : Environment) (l : LocalContext) (t : Tab) (e : ME) : Option ME :=
  match Kernel.check env l (ofM t e) with | .ok r => some (toM t r) | .error _ => none

def isPropK (env : Environment) (l : LocalContext) (t : Tab) (e : ME) : Bool :=
  match Kernel.check env l (ofM t e) with
  | .ok ty => match Kernel.whnf env l ty with
    | .ok (.sort lv) => Formalization.Kernel.Level.normalizesToZero (lvlToM t lv)
    | _ => false
  | .error _ => false

def natMax : Nat := 128 * 1024 * 1024

/-- TB-K-WHNF's configuration at a local context. -/
def mkW (env : Environment) (l : LocalContext) (t : Tab) : WCfg where
  find := mkFind env t
  E := mkRREnv env t
  quotInit := true
  letVal x :=
    let id := if h : x < t.fvars.size then t.fvars[x] else freshId x
    match l.find? id with
    | some d => if d.isLet then some (toM t d.value) else none
    | none => none
  infer e := (kInfer env l t e).getD (.bvar 77777)
  isDefEq a b := match Kernel.isDefEq env l (ofM t a) (ofM t b) with | .ok r => r | .error _ => false
  isProp := isPropK env l t
  k := 63
  G := Formalization.Kernel.NatLit.refGmp 63
  wb := 8
  M := natMax

def wfuel : Nat := 4096

def outToOpt : Option Formalization.Kernel.NatLit.Out → Option (Option ME)
  | some (.val v) => some (some v)
  | some .none => some none
  | _ => none

/-- The mirror's configuration: the kernel's inference and `whnf`, the TB-K-WHNF mirrors of
`whnf_core` and `reduce_nat`. -/
def mkD (env : Environment) (lctx : LocalContext) (t : Tab) : DCfg where
  W := mkW env lctx t
  infer Γ e := let (l, t') := extend lctx t Γ; kInfer env l t' e
  whnf Γ e := let (l, t') := extend lctx t Γ; kWhnf env l t' e
  whnfCore Γ cr cp e := let (l, t') := extend lctx t Γ
    Formalization.Kernel.Whnf.whnfCore (mkW env l t') wfuel cr cp e
  reduceNat Γ e := let (l, t') := extend lctx t Γ
    outToOpt (Formalization.Kernel.Whnf.reduceNatM (mkW env l t') (kWhnf env l t') e)
  strLit _ := none
  eager := false

/-! ## Wrong mirrors

`is_def_eq_core` re-assembled with one rule changed; the rest is the library's. -/

structure Var where
  noProp : Bool := false
  etaWrong : Bool := false
  lowHeight : Bool := false

def lazyStepV (v : Var) (D : DCfg) (F : Core) (Γ : LCtx) (t s : ME) (S : St) :=
  if v.lowHeight then lazyStepG cmpHintsLow D F Γ t s S else lazyStep D F Γ t s S

def lazyLoopV (v : Var) (D : DCfg) (F : Core) (Γ : LCtx) : Nat → ME → ME → St →
    Option (Option Bool × ME × ME × St)
  | 0, _, _, _ => none
  | m + 1, t, s, S =>
    match offset F Γ t s S with
    | none => none
    | some (some b, S1) => some (some b, t, s, S1)
    | some (none, S1) =>
      match natStep D F Γ t s S1 with
      | none => none
      | some (some b, S2) => some (some b, t, s, S2)
      | some (none, S2) =>
        match lazyStepV v D F Γ t s S2 with
        | none => none
        | some (.cont, t', s', S3) => lazyLoopV v D F Γ m t' s' S3
        | some (.unknown, t', s', S3) => some (none, t', s', S3)
        | some (.eq, t', s', S3) => some (some true, t', s', S3)
        | some (.diff, t', s', S3) => some (some false, t', s', S3)

def lazyProjV (v : Var) (D : DCfg) (F : Core) (Γ : LCtx) (sn : List String) (i : Nat) :
    Nat → ME → ME → St → Option (Bool × St)
  | 0, _, _, _ => none
  | m + 1, t, s, S =>
    match lazyStepV v D F Γ t s S with
    | none => none
    | some (.cont, t', s', S1) => lazyProjV v D F Γ sn i m t' s' S1
    | some (.eq, _, _, S1) => some (true, S1)
    | some (.unknown, t', s', S1) => projFallback D F Γ sn i t' s' S1
    | some (.diff, t', s', S1) => projFallback D F Γ sn i t' s' S1

def projCaseV (v : Var) (D : DCfg) (F : Core) (n : Nat) (Γ : LCtx) (t s : ME) (S : St) :
    Option (Bool × St) :=
  match t, s with
  | .proj sn i a, .proj sn' i' b =>
    if sn = sn' && i = i' then lazyProjV v D F Γ sn i n a b S else some (false, S)
  | _, _ => some (false, S)

def etaV (v : Var) (D : DCfg) (F : Core) (Γ : LCtx) (t s : ME) (S : St) :=
  if v.etaWrong then orB (etaCoreWrong D F Γ t s S) (etaCoreWrong D F Γ s t)
  else eta D F Γ t s S

def tailV (v : Var) (D : DCfg) (F : Core) (Γ : LCtx) (t s : ME) (S : St) : Option (Bool × St) :=
  orB (defEqApp F Γ t s S) fun S1 =>
  orB (etaV v D F Γ t s S1) fun S2 =>
  orB (etaStruct D F Γ t s S2) fun S3 =>
  orL (strExp D F Γ t s S3) fun S4 =>
  unitLike D F Γ t s S4

def afterLazyV (v : Var) (D : DCfg) (F : Core) (n : Nat) (Γ : LCtx) (t s : ME) (S : St) :
    Option (Bool × St) :=
  match atomSame t s with
  | true => some (true, S)
  | false =>
  orB (projCaseV v D F n Γ t s S) fun S1 =>
  match D.whnfCore Γ false false t, D.whnfCore Γ false false s with
  | some t', some s' =>
    match Formalization.Kernel.Whnf.eqE t' t && Formalization.Kernel.Whnf.eqE s' s with
    | true => tailV v D F Γ t s S1
    | false => F Γ t' s' S1
  | _, _ => none

def afterCoreV (v : Var) (D : DCfg) (F : Core) (n : Nat) (Γ : LCtx) (t s tn sn : ME) (S : St) :
    Option (Bool × St) :=
  orL (quickAgain F Γ t s tn sn S) fun S1 =>
  orL (if v.noProp then proofIrrelNoProp D F Γ tn sn S1 else proofIrrel D F Γ tn sn S1) fun S2 =>
  match lazyLoopV v D F Γ n tn sn S2 with
  | none => none
  | some (some b, _, _, S3) => some (b, S3)
  | some (none, tn', sn', S3) => afterLazyV v D F n Γ tn' sn' S3

def coreStepV (v : Var) (D : DCfg) (F : Core) (n : Nat) : Core := fun Γ t s S =>
  orL (quick F Γ t s S) fun S1 =>
  match boolTrueStep D Γ t s with
  | none => none
  | some true => some (true, S1)
  | some false =>
  match D.whnfCore Γ false true t, D.whnfCore Γ false true s with
  | some tn, some sn => afterCoreV v D F n Γ t s tn sn S1
  | _, _ => none

def defEqCoreV (v : Var) (D : DCfg) : Nat → Core
  | 0 => fun _ _ _ _ => none
  | n + 1 => coreStepV v D (defEqCoreV v D n) n

def fuel : Nat := 256

/-- Fuel for the wrong mirrors: eta expanding the lambda side re-expands its own result, so it
runs until the fuel is spent; an abort counts as caught. -/
def vfuel : Nat := 24

def runMirror (v : Option Var) (D : DCfg) (t s : ME) : Option Bool :=
  let S0 : St := ⟨1000, [], []⟩
  match v with
  | none => (isDefEq D fuel [] t s S0).map Prod.fst
  | some v => (isDefEqOf (defEqCoreV v D vfuel) [] t s S0).map Prod.fst

/-! ## Rule coverage at the top of a pair -/

structure Stats where
  pairs : Nat := 0
  kernelTrue : Nat := 0
  kernelErrors : Nat := 0
  mirrorAborts : Nat := 0
  disagreements : Nat := 0
  asymKernel : Nat := 0
  binder : Nat := 0
  proofIrrel : Nat := 0
  offset : Nat := 0
  natRed : Nat := 0
  lazyDiff : Nat := 0
  lazySame : Nat := 0
  eta : Nat := 0
  etaStruct : Nat := 0
  unitLike : Nat := 0
  boolTrue : Nat := 0
  noProp : Nat := 0
  etaWrong : Nat := 0
  lowHeight : Nat := 0
  varAborts : Nat := 0
  tKernel : Nat := 0
  tMirror : Nat := 0
  tCov : Nat := 0
  tVar : Nat := 0

def bump (b : Bool) (n : Nat) : Nat := if b then n + 1 else n

def coverage (D : DCfg) (st : Stats) (t s : ME) : Stats := Id.run do
  let S0 : St := ⟨1000, [], []⟩
  let F := defEqCore D fuel
  let fires (r : Option (Bool × St)) : Bool := match r with | some (true, _) => true | _ => false
  let firesL (r : Option (Option Bool × St)) : Bool :=
    match r with | some (some true, _) => true | _ => false
  let tn := (D.whnfCore [] false true t).getD t
  let sn := (D.whnfCore [] false true s).getD s
  let isBind (e : ME) : Bool := match e with | .lam _ _ | .pi _ _ => true | _ => false
  let delta := match isDelta D.W tn, isDelta D.W sn with
    | some a, some b => some (cmpHints (hintsOf a) (hintsOf b))
    | _, _ => none
  return { st with
    binder := bump (isBind t && isBind s) st.binder
    proofIrrel := bump (firesL (proofIrrel D F [] tn sn S0)) st.proofIrrel
    offset := bump (firesL (offset F [] tn sn S0)) st.offset
    natRed := bump (match natStep D F [] tn sn S0 with | some (some _, _) => true | _ => false)
      st.natRed
    lazyDiff := bump (match delta with | some .lt | some .gt => true | _ => false) st.lazyDiff
    lazySame := bump (match delta with | some .eq => true | _ => false) st.lazySame
    eta := bump (fires (eta D F [] tn sn S0)) st.eta
    etaStruct := bump (fires (etaStruct D F [] tn sn S0)) st.etaStruct
    unitLike := bump (fires (unitLike D F [] tn sn S0)) st.unitLike
    boolTrue := bump (boolTrueStep D [] t s == some true) st.boolTrue }

def check1 (t : Tab) (vars : List Var) (st : Stats) (a b : Expr) : MetaM Stats := do
  let env ← getEnv
  let lctx ← getLCtx
  let D := mkD env lctx t
  let am := toM t a
  let bm := toM t b
  let mut st := { st with pairs := st.pairs + 1 }
  let c0 ← IO.monoMsNow
  let kr := Kernel.isDefEq env lctx a b
  let kr' := Kernel.isDefEq env lctx b a
  let c1 ← IO.monoMsNow
  st := { st with tKernel := st.tKernel + (c1 - c0) + (if kr matches .ok true then 0 else 0) + (if kr' matches .ok true then 0 else 0) }
  match kr with
  | .error _ => return { st with kernelErrors := st.kernelErrors + 1 }
  | .ok k =>
    if k then st := { st with kernelTrue := st.kernelTrue + 1 }
    if let .ok k' := kr' then
      if k' != k then st := { st with asymKernel := st.asymKernel + 1 }
    let c2 ← IO.monoMsNow
    let mr := runMirror none D am bm
    match mr with
    | none =>
      st := { st with mirrorAborts := st.mirrorAborts + 1, disagreements := st.disagreements + 1 }
      if st.disagreements ≤ 8 then IO.println s!"mirror aborted on {a} =?= {b}, kernel {k}"
    | some r =>
      if r != k then
        st := { st with disagreements := st.disagreements + 1 }
        if st.disagreements ≤ 8 then IO.println s!"disagreement on {a} =?= {b}: kernel {k}, mirror {r}"
    let c3 ← IO.monoMsNow
    st := { st with tMirror := st.tMirror + (c3 - c2) + (if mr.isSome then 0 else 0) }
    st := coverage D st am bm
    let c4 ← IO.monoMsNow
    st := { st with tCov := st.tCov + (c4 - c3) + st.binder * 0 + st.unitLike * 0 }
    for v in vars do
      let r := runMirror (some v) D am bm
      if r.isNone then st := { st with varAborts := st.varAborts + 1 }
      if r != some k then
        if v.noProp then st := { st with noProp := st.noProp + 1 }
        if v.etaWrong then st := { st with etaWrong := st.etaWrong + 1 }
        if v.lowHeight then st := { st with lowHeight := st.lowHeight + 1 }
    let c5 ← IO.monoMsNow
    st := { st with tVar := st.tVar + (c5 - c4) }
    return st

/-- Every ordered pair of `xs`, or in CI mode every `stride`-th one (by a fixed pattern that
keeps both orders of a pair together). -/
def allPairs (t : Tab) (vars : List Var) (st : Stats) (xs : List Expr) (stride : Nat := 1) :
    MetaM Stats := do
  let mut st := st
  let mut i := 0
  for a in xs do
    let mut j := 0
    for b in xs do
      if stride ≤ 1 || (i + j) % stride == 0 then
        st ← check1 t vars st a b
      j := j + 1
    i := i + 1
  return st

/-! ## Terms -/

def natE : Expr := mkConst ``Nat
def nat (n : Nat) : Expr := mkNatLit n
def succ (e : Expr) : Expr := mkApp (mkConst ``Nat.succ) e
def add (a b : Expr) : Expr := mkApp2 (mkConst ``Nat.add) a b
def c1 (n : Name) (a : Expr) : Expr := mkApp (mkConst n) a
def lamN (b : Expr) : Expr := .lam `x natE b .default
def ptE : Expr := mkConst ``DPt
def ptMk (a b : Expr) : Expr := mkApp2 (mkConst ``DPt.mk) a b

def run : MetaM Unit := do
  let t0 ← IO.monoMsNow
  let full := (← IO.getEnv "DEFEQ_FULL").isSome
  let stride := if full then 1 else 5
  let low : List Var := if full then [{ lowHeight := true }] else []
  let env ← getEnv
  let mut lps : Array Name := #[]
  let mut lpIdx : Std.HashMap Name Nat := {}
  for (_, ci) in env.constants.toList do
    for p in ci.levelParams do
      unless lpIdx.contains p do
        lpIdx := lpIdx.insert p lps.size
        lps := lps.push p
  let d1 : DefinitionVal :=
    { name := `dopq, levelParams := [], type := natE, value := nat 5
      hints := .opaque, safety := .safe, all := [`dopq] }
  let d2 : DefinitionVal :=
    { name := `dopqF, levelParams := [], type := .forallE `n natE natE .default
      value := lamN (succ (.bvar 0)), hints := .opaque, safety := .safe, all := [`dopqF] }
  addDecl (.defnDecl d1)
  addDecl (.defnDecl d2)
  let env ← getEnv
  let hs := [``dh1, ``dh2, ``dh3, ``dk2, ``dab, ``dfn, ``did, ``dfive].map fun n =>
    match env.find? n with
    | some (.defnInfo v) => s!"{n}: {match v.hints with | .regular h => s!"regular {h}" | .abbrev => "abbrev" | .opaque => "opaque"}"
    | _ => s!"{n}: ?"
  IO.println s!"hints: {hs}"
  withLocalDeclD `n natE fun n =>
  withLocalDeclD `m natE fun m =>
  withLocalDeclD `f (.forallE `x natE natE .default) fun f =>
  withLocalDeclD `g (.forallE `x natE natE .default) fun g =>
  withLocalDeclD `P (mkSort .zero) fun P =>
  withLocalDeclD `hp P fun hp =>
  withLocalDeclD `hq P fun hq =>
  withLocalDeclD `pt ptE fun pt =>
  withLocalDeclD `u (mkConst ``DUnit) fun u =>
  withLocalDeclD `v (mkConst ``DUnit) fun v =>
  withLocalDeclD `b (mkConst ``Bool) fun b =>
  withLetDecl `ln natE (nat 3) fun ln => do
    let lctx ← getLCtx
    let fv := lctx.getFVarIds
    let idx := fv.foldl (init := ({} : Std.HashMap FVarId Nat)) fun m id => m.insert id m.size
    let t0' : Tab := { fvars := fv, idx, lps, lpIdx }
    -- every constant reachable from the test terms' constants through types and values
    let env ← getEnv
    let mut seen : Std.HashSet Name := {}
    let mut stack : Array Name := #[``DPt, ``DUnit, ``dh3, ``dk2, ``dab, ``dpt, ``dfn, ``did, ``dthm,
      ``dthm2, ``dop, ``dax, ``dprf, ``dfive, `dopq, `dopqF, ``Nat.add, ``Nat.ble, ``Nat.beq,
      ``Nat.succ, ``Bool.true, ``Bool.false, ``trivial, ``True.intro, ``Nat.zero]
    while !stack.isEmpty && seen.size < 20000 do
      let c := stack.back!
      stack := stack.pop
      if seen.contains c then continue
      seen := seen.insert c
      let some ci := env.find? c | continue
      let mut deps := ci.type.getUsedConstants ++
        ((ci.value? (allowOpaque := true)).map (·.getUsedConstants)).getD #[]
      match ci with
      | .inductInfo v => deps := deps ++ v.ctors.toArray
      | .ctorInfo v => deps := deps.push v.induct
      | _ => pure ()
      for d in deps do
        unless seen.contains d do stack := stack.push d
    let mut found : Std.HashMap (List String) ConstInfo := {}
    let mut recs : Std.HashMap (List String) Formalization.Kernel.RecReduce.RecVal := {}
    for c in seen do
      if let some ci := mkFind env t0' (nameToM c) then found := found.insert (nameToM c) ci
      if let some r := (mkRREnv env t0').recursor (nameToM c) then recs := recs.insert (nameToM c) r
    let t : Tab := { t0' with found, recs }
    IO.println s!"environment view: {found.size} constants, {recs.size} recursors"
    let mut st : Stats := {}
    -- natural numbers: literals, offsets, delta at every height, opaque and axiom heads
    let nats : List Expr :=
      [nat 0, mkConst ``Nat.zero, nat 1, succ (nat 0), nat 5, succ (nat 4), mkConst ``dfive,
       add (nat 2) (nat 3), succ n, add n (nat 1), c1 ``dh1 n, c1 ``dh2 n, c1 ``dh3 n,
       c1 ``dk2 n, c1 ``dab n, c1 ``dh2 m, c1 ``dh3 (nat 4), c1 ``dfn n, c1 ``dfn (nat 4),
       mkApp f n, mkApp g n, mkApp (lamN (.bvar 0)) n, c1 ``did n, mkConst ``dop,
       mkConst ``dax, mkConst `dopq, c1 `dopqF n, c1 `dopqF (nat 4), .proj ``DPt 0 pt,
       mkApp (mkConst ``DPt.x) pt, .proj ``DPt 0 (mkConst ``dpt), mkApp (mkConst ``DPt.y) (mkConst ``dpt),
       ln, succ (succ n), add n (nat 2), n, m, .mdata {} n, .letE `y natE n (.bvar 0) false]
    st ← allPairs t low st nats stride
    -- proofs: proof irrelevance
    let prfs : List Expr := [hp, hq, mkApp (.lam `z P (.bvar 0) .default) hp]
    st ← allPairs t [{ noProp := true }] st prfs
    let trues : List Expr := [mkConst ``dthm, mkConst ``dthm2, mkConst ``trivial,
      mkConst ``True.intro, mkConst ``dprf]
    st ← allPairs t [{ noProp := true }] st trues
    -- functions: eta, delta, binders
    let fns : List Expr :=
      [f, g, lamN (mkApp f (.bvar 0)), lamN (mkApp g (.bvar 0)), mkConst ``dfn,
       mkConst ``Nat.succ, lamN (succ (.bvar 0)), mkConst ``dh1, lamN (c1 ``dh1 (.bvar 0)),
       lamN (add (.bvar 0) (nat 1)), mkConst ``dab, mkConst ``dh2, mkConst `dopqF,
       lamN (.bvar 0), mkConst ``did, .lam `y natE (c1 ``did (.bvar 0)) .default]
    st ← allPairs t ([{ etaWrong := true }] ++ low) st fns (if full then 1 else 2)
    -- structures: structure eta
    let pts : List Expr :=
      [pt, ptMk (.proj ``DPt 0 pt) (.proj ``DPt 1 pt),
       ptMk (mkApp (mkConst ``DPt.x) pt) (mkApp (mkConst ``DPt.y) pt), mkConst ``dpt,
       ptMk (nat 1) (nat 2), ptMk (nat 2) (nat 1), ptMk n m, ptMk (.proj ``DPt 0 pt) m]
    st ← allPairs t [{ noProp := true }] st pts
    -- unit-like
    let units : List Expr :=
      [u, v, mkConst ``DUnit.mk, mkApp (.lam `z (mkConst ``DUnit) (.bvar 0) .default) u]
    st ← allPairs t [{ noProp := true }] st units
    -- booleans: the Bool.true shortcut
    let bools : List Expr :=
      [mkConst ``Bool.true, mkApp2 (mkConst ``Nat.ble) (nat 2) (nat 3),
       mkApp2 (mkConst ``Nat.beq) n n, mkApp2 (mkConst ``Nat.ble) (nat 3) (nat 2), b,
       mkConst ``Bool.false, mkApp2 (mkConst ``Nat.beq) (mkConst ``dfive) (nat 5)]
    st ← allPairs t [] st bools
    -- sorts and binder types
    let sorts : List Expr :=
      [mkSort .zero, mkSort (.succ .zero), mkSort (.max .zero (.succ .zero)),
       mkSort (.imax (.succ .zero) .zero), mkSort (.max (.succ .zero) (.succ .zero)),
       .forallE `x natE natE .default, .forallE `y natE natE .default,
       .forallE `x natE (mkApp (.lam `z (mkSort (.succ .zero)) (.bvar 0) .default) natE) .default,
       .forallE `x (mkConst ``DPt) natE .default, .forallE `x natE (mkSort .zero) .default,
       .forallE `x natE (.forallE `y natE (mkConst ``True) .default) .default,
       .forallE `x natE (.forallE `y natE (mkConst ``dP) .default) .default]
    st ← allPairs t [] st sorts
    IO.println s!"mode {if full then "full" else "ci"}"
    IO.println s!"pairs {st.pairs}, kernel true {st.kernelTrue}, kernel errors {st.kernelErrors}, mirror aborts {st.mirrorAborts}; kernel answers that change with the order {st.asymKernel}"
    IO.println s!"rules at the top: binders {st.binder}, proof irrelevance {st.proofIrrel}, offsets {st.offset}, reduce_nat {st.natRed}, lazy delta different heights {st.lazyDiff}, same heights {st.lazySame}, eta {st.eta}, structure eta {st.etaStruct}, unit-like {st.unitLike}, Bool.true {st.boolTrue}"
    IO.println s!"defeq disagreements {st.disagreements}"
    IO.println s!"wrong mirrors caught: proof irrelevance without Prop {st.noProp}, eta expanding the lambda {st.etaWrong}, lower height first {st.lowHeight} (of these, wrong-mirror aborts {st.varAborts})"
    IO.println s!"time {(← IO.monoMsNow) - t0} ms (kernel {st.tKernel}, mirror {st.tMirror}, coverage {st.tCov}, wrong mirrors {st.tVar})"

#eval run
