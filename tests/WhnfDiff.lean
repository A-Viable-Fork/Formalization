/-
Differential test: the weak-head-normalization mirror (Formalization/Kernel/Whnf.lean) against the
compiled kernel's `whnf`.

Environment: the declarations below (a structure with two parameters, definitions with regular,
abbreviation and opaque reducibility hints, a universe-polymorphic definition, a theorem, an
`opaque` constant, an axiom, a definition whose value is a constructor application, a definition
whose value is a lambda, a quotient relation) plus the Prelude (`Nat`, `Prod`, `Quot`, `Bool`).
A local context of free variables, some of them `let` variables.

Terms: atoms (literals, constructor applications, projections, beta redexes, `let`s, constants of
every kind at right and wrong universe level counts, `Quot.lift` and `Quot.ind` on `Quot.mk` at
every argument count, `Nat` arithmetic, recursor applications), each under wrappers that make
the head reducible in a different way (metadata, `let`, a beta redex, a `let` free variable, a
definition and a theorem unfolding to the identity), and projections of every index (one out of
range) and of a wrong structure name over those.

Comparison: the mirror's `whnf` (fuel 4096), with the kernel's own inference, `is_def_eq` and
`is_prop` as its oracles, Lean's `Expr.instantiate` as `inst`, and the environment read through
`Environment.find?`, against `Kernel.whnf`, exactly (after the shared conversion, which drops
binder names and metadata contents). Wrong mirrors: projections reading field `idx` without the
parameters (the environment reporting no constructor parameters), a delta that also unfolds
opaque constants (the environment reporting them as definitions), and `Quot.lift` with its
premise at position 4 (compared one step at a time: the kernel's `whnf` of the wrong step's
result).

Run: `lake env lean tests/WhnfDiff.lean`.
-/
import Lean
import Formalization
open Lean Meta
open Formalization.Kernel.Whnf
abbrev ME := Formalization.Kernel.Expr.Expr
abbrev ML := Formalization.Kernel.Level.Level
abbrev RREnv := Formalization.Kernel.RecReduce.Env

set_option maxHeartbeats 0
set_option Elab.async false

structure WS (α : Type) (β : Type) where
  x : α
  y : β
  z : Nat

def wdef : Nat := 5
@[reducible] def wabbrev : Nat := 7
def wpoly.{u} (α : Sort u) (a : α) : α := a
theorem wthm : True := trivial
theorem wthmId : (fun (n : Nat) => n) = (fun n => n) := rfl
opaque wop : Nat
axiom wax : Nat
def wsv : WS Nat Bool := ⟨1, true, 2⟩
def wf : Nat → Nat → Nat := fun a _ => a
def wid {α : Type} (a : α) : α := a
def wr : Nat → Nat → Prop := fun _ _ => True

/-! ## Conversions -/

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

/-- `recursor_val::get_major_induct`: the head of the major premise's type. -/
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

def hintsToM : ReducibilityHints → Hints
  | .opaque => .opaque
  | .abbrev => .abbrev
  | .regular h => .regular h.toNat

/-- How the environment is presented to the mirror: as it is, with opaque constants reported as
definitions (a delta that unfolds them), or with every constructor reporting no parameters (a
projection reading field `idx`). -/
inductive EnvView | real | opaqueAsDefn | noCtorParams
  deriving BEq

def mkFind (env : Environment) (t : Tab) (view : EnvView) (n : List String) : Option ConstInfo :=
  match env.find? (nameOfM n) with
  | none => none
  | some ci =>
    let kind : Kind := match ci with
      | .defnInfo v => .defn (toM t v.value) (hintsToM v.hints)
      | .thmInfo v => .thm (toM t v.value)
      | .opaqueInfo v => if view == .opaqueAsDefn then .defn (toM t v.value) .opaque else .opaq (toM t v.value)
      | .axiomInfo _ => .axiom
      | .inductInfo _ => .induct
      | .ctorInfo v => .ctor (nameToM v.induct) (if view == .noCtorParams then 0 else v.numParams)
      | .recInfo _ => .recursor
      | .quotInfo _ => .quot
    some ⟨lpsOf t ci.levelParams, kind⟩

def isPropK (env : Environment) (lctx : LocalContext) (t : Tab) (e : ME) : Bool :=
  match Kernel.check env lctx (ofM t e) with
  | .ok ty => match Kernel.whnf env lctx ty with
    | .ok (.sort l) => Formalization.Kernel.Level.normalizesToZero (lvlToM t l)
    | _ => false
  | .error _ => false

def natMax : Nat := 128 * 1024 * 1024

def mkCfg (env : Environment) (lctx : LocalContext) (t : Tab) (view : EnvView) : Cfg where
  find := mkFind env t view
  E := mkRREnv env t
  quotInit := true
  letVal x := match t.fvars[x]? with
    | some id => match lctx.find? id with
      | some d => if d.isLet then some (toM t d.value) else none
      | none => none
    | none => none
  inst b s := toM t ((ofM t b).instantiate (s.map (ofM t)).toArray)
  infer e := match Kernel.check env lctx (ofM t e) with | .ok r => toM t r | .error _ => .bvar 77777
  isDefEq a b := match Kernel.isDefEq env lctx (ofM t a) (ofM t b) with | .ok r => r | .error _ => false
  isProp := isPropK env lctx t
  k := 63
  G := Formalization.Kernel.NatLit.refGmp 63
  wb := 8
  M := natMax

/-! ## Cases -/

structure Stats where
  cases : Nat := 0
  changed : Nat := 0
  mirrorAborts : Nat := 0
  kernelErrors : Nat := 0
  disagreements : Nat := 0
  projNoParams : Nat := 0
  unfoldOpaque : Nat := 0
  quotCases : Nat := 0
  quotFired : Nat := 0
  quotWrongPos : Nat := 0

def fuel : Nat := 4096

abbrev mwhnf := @Formalization.Kernel.Whnf.whnf


/-- `Quot.lift` with its premise at position 4. -/
def quotPosWrong (n : List String) : Option (Nat × Nat) :=
  if n = quotLiftN then some (4, 3) else quotPos n

def check1 (t : Tab) (st : Stats) (e : Expr) : MetaM Stats := do
  let env ← getEnv
  let lctx ← getLCtx
  let t := { t with fvars := lctx.getFVarIds }
  let em := toM t e
  let mut st := { st with cases := st.cases + 1 }
  match Kernel.whnf env lctx e with
  | .error _ => return { st with kernelErrors := st.kernelErrors + 1 }
  | .ok k =>
    let km := toM t k
    unless decide (km = em) do st := { st with changed := st.changed + 1 }
    let C := mkCfg env lctx t .real
    match mwhnf C fuel em with
    | none =>
      st := { st with mirrorAborts := st.mirrorAborts + 1, disagreements := st.disagreements + 1 }
      if st.disagreements ≤ 8 then IO.println s!"mirror aborted on {e}\n  kernel {k}"
    | some r =>
      unless decide (r = km) do
        st := { st with disagreements := st.disagreements + 1 }
        if st.disagreements ≤ 8 then
          IO.println s!"disagreement on {e}\n  kernel {k}\n  mirror {ofM t r}"
    unless decide (mwhnf (mkCfg env lctx t .noCtorParams) fuel em = some km) do
      st := { st with projNoParams := st.projNoParams + 1 }
    unless decide (mwhnf (mkCfg env lctx t .opaqueAsDefn) fuel em = some km) do
      st := { st with unfoldOpaque := st.unfoldOpaque + 1 }
    -- quotient heads: the wrong position, one step, then the kernel's whnf
    if e.getAppFn.isConstOf ``Quot.lift || e.getAppFn.isConstOf ``Quot.ind then
      st := { st with quotCases := st.quotCases + 1 }
      if let some (some _) := quotReduce (mwhnf C fuel) em then st := { st with quotFired := st.quotFired + 1 }
      let pred : Option ME := match quotReduceG quotPosWrong (mwhnf C fuel) em with
        | some none => some em
        | some (some r) => match Kernel.whnf env lctx (ofM t r) with
          | .ok x => some (toM t x)
          | .error _ => none
        | none => none
      unless decide (pred = some km) do st := { st with quotWrongPos := st.quotWrongPos + 1 }
    return st

/-! ## Terms -/

def natE : Expr := mkConst ``Nat
def wsT : Expr := mkApp2 (mkConst ``WS) natE (mkConst ``Bool)
def wsMk (a b c : Expr) : Expr := mkApp5 (mkConst ``WS.mk) natE (mkConst ``Bool) a b c
def quotMk (a : Expr) : Expr := mkApp3 (mkConst ``Quot.mk [1]) natE (mkConst ``wr) a
def quotT : Expr := mkApp2 (mkConst ``Quot [1]) natE (mkConst ``wr)

/-- Wrappers: each keeps the value and the type `ty` of `x`, and makes the head reducible in a
different way. `lv` is a `let` free variable whose value is `x`, when one exists. -/
def wrappers (ty x : Expr) (a : Expr) (isType : Bool) : List Expr :=
  [x,
   .mdata {} x,
   .letE `y ty x (.bvar 0) false,
   mkApp (.lam `y ty (.bvar 0) .default) x,
   mkApp2 (.lam `y ty (.lam `z natE (.bvar 1) .default) .default) x a,
   mkApp2 (.lam `z natE (.lam `y ty (.bvar 0) .default) .default) a x,
   mkApp2 (.lam `g (.forallE `y ty ty .default) (.bvar 0) .default) (.lam `y ty (.bvar 0) .default) x,
   mkApp2 (mkConst ``wpoly [1]) ty x,
   .letE `g (.forallE `y ty ty .default) (.lam `y ty (.bvar 0) .default) (mkApp (.bvar 0) x) false] ++
  (if isType then [mkApp2 (mkConst ``wid) ty x] else [])

def run : MetaM Unit := do
  let t0 ← IO.monoMsNow
  let env ← getEnv
  -- the universe-parameter table: every name any constant uses
  let mut lps : Array Name := #[]
  let mut lpIdx : Std.HashMap Name Nat := {}
  for (_, ci) in env.constants.toList do
    for p in ci.levelParams do
      unless lpIdx.contains p do
        lpIdx := lpIdx.insert p lps.size
        lps := lps.push p
  let t : Tab := { fvars := #[], lps, lpIdx }
  -- a definition with opaque reducibility hints
  let d1 : DefinitionVal :=
    { name := `wopq, levelParams := [], type := natE, value := mkNatLit 11
      hints := .opaque, safety := .safe, all := [`wopq] }
  let d2 : DefinitionVal :=
    { name := `wopqLam, levelParams := [], type := .forallE `n natE natE .default
      value := .lam `n natE (mkApp (mkConst ``Nat.succ) (.bvar 0)) .default
      hints := .opaque, safety := .safe, all := [`wopqLam] }
  addDecl (.defnDecl d1)
  addDecl (.defnDecl d2)
  let mut st : Stats := {}
  withLocalDeclD `a natE fun a =>
  withLocalDeclD `b natE fun b =>
  withLocalDeclD `p wsT fun p =>
  withLocalDeclD `q quotT fun q =>
  withLocalDeclD `f (.forallE `x natE natE .default) fun f =>
  withLocalDeclD `h (mkConst ``True) fun h =>
  withLocalDeclD `β (.forallE `x quotT (mkSort .zero) .default) fun β =>
  withLocalDeclD `mk (mkConst ``True) fun mk =>
  withLetDecl `lx wsT (wsMk (mkNatLit 3) (mkConst ``Bool.false) (mkNatLit 4)) fun lx =>
  withLetDecl `ln natE (mkNatLit 6) fun ln =>
  withLetDecl `ll (.forallE `x natE natE .default) (.lam `x natE (.bvar 0) .default) fun ll =>
  withLetDecl `lq quotT (quotMk (mkNatLit 9)) fun lq =>
  withLetDecl `lw natE (mkConst ``wdef) fun lw => do
    let mut st := st
    let ctorWS := wsMk a (mkConst ``Bool.true) (mkNatLit 2)
    -- structure-valued terms, each under every wrapper
    let structs : List Expr := [ctorWS, mkConst ``wsv, p, lx, wsMk b (mkConst ``Bool.false) a]
    let mut structTerms : List Expr := []
    for s in structs do
      for w in wrappers wsT s a true do
        structTerms := structTerms ++ [w]
    for s in structTerms do
      for i in [0, 1, 2, 3] do
        st ← check1 t st (.proj ``WS i s)
        st ← check1 t st (mkApp (.lam `y natE (.proj ``WS i s) .default) a)
      st ← check1 t st (.proj ``Prod 0 s)
      st ← check1 t st (.proj ``WS 0 (.proj ``WS 0 s))
      st ← check1 t st s
    -- projections of Prod
    for x in wrappers (mkApp2 (mkConst ``Prod [1, 1]) natE natE)
        (mkApp4 (mkConst ``Prod.mk [1, 1]) natE natE a (mkNatLit 8)) b true do
      for i in [0, 1, 2] do
        st ← check1 t st (.proj ``Prod i x)
      st ← check1 t st (.proj ``WS 1 x)
    -- Nat-valued atoms
    let nats : List Expr :=
      [mkNatLit 4, a, ln, lw, mkConst ``wdef, mkConst ``wabbrev, mkConst ``wop, mkConst ``wax,
       mkConst `wopq, mkApp (mkConst `wopqLam) a, mkApp2 (mkConst ``wpoly [1]) natE a,
       mkApp2 (mkConst ``wpoly []) natE a, mkApp2 (mkConst ``wpoly [1, 1]) natE a,
       mkApp2 (mkConst ``wf) (mkNatLit 1) b, mkApp (mkConst ``wf) a, mkApp f a, mkApp ll b,
       mkApp2 (mkConst ``Nat.add) (mkNatLit 2) (mkNatLit 3),
       mkApp2 (mkConst ``Nat.add) a (mkNatLit 3),
       mkApp2 (mkConst ``Nat.mul) ln lw,
       mkApp (mkConst ``Nat.succ) (mkConst ``wdef),
       mkApp2 (mkConst ``Nat.ble) (mkNatLit 2) (mkConst ``wabbrev),
       mkApp2 (mkConst ``Nat.beq) a a,
       mkApp2 (mkConst ``Nat.sub) (mkNatLit 2) (mkNatLit 30),
       mkApp4 (mkConst ``Nat.rec [1]) (.lam `n natE natE .default) (mkNatLit 0)
         (.lam `n natE (.lam `r natE (mkApp (mkConst ``Nat.succ) (.bvar 0)) .default) .default) (mkNatLit 3),
       mkApp4 (mkConst ``Nat.rec [1]) (.lam `n natE natE .default) b
         (.lam `n natE (.lam `r natE (.bvar 1) .default) .default) lw,
       .proj ``WS 2 (mkConst ``wsv),
       mkApp3 (mkConst ``Prod.fst [1, 1]) natE natE (mkApp4 (mkConst ``Prod.mk [1, 1]) natE natE a b),
       mkApp3 (mkConst ``Prod.fst [1, 1]) natE natE (mkApp2 (mkConst ``Prod.mk [1, 1]) natE natE),
       mkConst ``wthm, mkConst ``trivial, mkApp2 (mkConst ``wid) natE (mkConst ``wthm),
       mkConst ``wthmId, mkConst ``Nat.add, mkConst ``Bool.true]
    for x in nats do
      for w in wrappers natE x a true do
        st ← check1 t st w
        st ← check1 t st (.mdata {} (mkApp (.lam `z natE (.bvar 0) .default) w))
    -- quotients
    let liftC := mkApp5 (mkConst ``Quot.lift [1, 1]) natE (mkConst ``wr) natE f h
    let indC := mkApp4 (mkConst ``Quot.ind [1]) natE (mkConst ``wr) β mk
    let premises : List Expr :=
      [quotMk a, quotMk (mkConst ``wdef), q, lq,
       mkApp2 (mkConst ``Quot.mk [1]) natE (mkConst ``wr),
       mkApp (quotMk a) b,
       mkApp3 (mkConst ``Quot.mk [0]) natE (mkConst ``wr) a,
       mkApp3 (mkConst ``Quot.lift [1, 1]) natE (mkConst ``wr) natE]
    for pr in premises do
      for w in wrappers quotT pr a false do
        for extras in [#[], #[b], #[b, a]] do
          st ← check1 t st (mkAppN liftC (#[w] ++ extras))
          st ← check1 t st (mkAppN indC (#[w] ++ extras))
        st ← check1 t st (mkApp4 (mkConst ``Quot.lift [1, 1]) natE (mkConst ``wr) natE f)
        st ← check1 t st (mkAppN (mkConst ``Quot.lift [1, 1]) #[natE, mkConst ``wr, natE, f, w])
        st ← check1 t st (mkAppN (mkConst ``Quot.ind [1]) #[natE, mkConst ``wr, β, w])
    IO.println s!"cases {st.cases}, kernel changed the term {st.changed}, kernel errors {st.kernelErrors}, mirror aborts {st.mirrorAborts}; quotient heads {st.quotCases}, quotient reductions {st.quotFired}"
    IO.println s!"whnf disagreements {st.disagreements}"
    IO.println s!"wrong mirrors caught: projection field without parameters {st.projNoParams}, delta unfolding opaque {st.unfoldOpaque}, Quot.lift premise at 4 {st.quotWrongPos}"
    IO.println s!"time {(← IO.monoMsNow) - t0} ms"

#eval run
