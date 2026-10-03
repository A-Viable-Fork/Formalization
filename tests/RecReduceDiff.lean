/-
Differential test: the recursor-reduction mirror (Formalization/Kernel/RecReduce.lean) against the
compiled kernel.

Inductive types: a grid of generated families sent straight to the kernel (`addDecl`): zero or one
parameter `α : Type`, zero or one `Nat` index, result `Type` or `Prop`, zero to two constructors
with zero to two fields drawn from `α`, `Nat`, `True` and a recursive occurrence (the index of a
constructor's result is `Nat.succ` of its first `Nat` field, or `Nat.zero`); and the declarations
below: structures (with and without parameters, polymorphic, with no field, a `Prop` structure),
K targets (`Eq`, `HEq`, an indexed nullary predicate), mutual families (indexed predicates and
types), a nested inductive (its auxiliary recursors reduce `List` and `Option` constructors),
and `Nat` for literals.

Recursor applications: for every recursor and every rule, the recursor at rotating universe
levels applied to free variables for the parameters, motives and minor premises, the indices of
the constructor's result, a major premise, and zero or two extra arguments. Major premises: the
constructor application on free-variable fields, the same under a beta redex and under a `let`
(so `whnf` matters), a free variable of the constructor's result type (structure eta, K, or no
reduction), and the constructor application missing its last argument. For `Nat.rec`: literals
(0, 1, 7, 2^70), `Nat.succ` of a literal, `OfNat.ofNat` and `Nat.add` of literals. Controls:
the recursor with the wrong number of universe levels, and without its major premise.

Comparison: the kernel's `Kernel.whnf` of the application against the mirror. The mirror runs on
oracles built from the kernel itself (`Kernel.whnf`, `Kernel.check` for inference,
`Kernel.isDefEq`, and `is_prop` as `normalizes_to_zero` of the sort of the inferred type) and on
the environment's `RecursorVal`s. When it returns `none`, the kernel must return the application
unchanged; when it returns `r`, the kernel's `whnf` of the application must equal its `whnf` of
`r`. Minor premises are free variables, so both stop one step after the iota reduction and the
fields and extra arguments are compared exactly. The four wrong mirrors of RecReduce.lean run on
the same cases.

Run: `lake env lean tests/RecReduceDiff.lean`.
-/
import Lean
import Formalization
open Lean Meta
open Formalization.Kernel.RecReduce
abbrev ME := Formalization.Kernel.Expr.Expr
abbrev ML := Formalization.Kernel.Level.Level

set_option maxHeartbeats 0
set_option Elab.async false

structure RRS (α : Type) where
  a : α
  b : Nat
structure RRS0 where
structure RRS3 where
  x : Nat
  y : Bool
  z : Nat
structure RRSP (p q : Prop) : Prop where
  hp : p
  hq : q
structure RRSU.{u} (α : Sort u) where
  val : α
inductive RRKT : Nat → Prop
  | mk : RRKT 0

mutual
  inductive RREven : Nat → Prop
    | zero : RREven 0
    | succ (n : Nat) : RROdd n → RREven (n + 1)
  inductive RROdd : Nat → Prop
    | succ (n : Nat) : RREven n → RROdd (n + 1)
end

mutual
  inductive RRTree (α : Type) where
    | leaf : α → RRTree α
    | node : RRForest α → RRTree α
  inductive RRForest (α : Type) where
    | nil : RRForest α
    | cons : RRTree α → RRForest α → RRForest α
end

inductive RRNest (α : Type) where
  | mk : α → List (RRNest α) → Option (RRNest α) → RRNest α

/-! ## Conversions -/

structure Tab where
  fvars : Array FVarId
  lps : Array Name

def lvlToM (t : Tab) : Level → ML
  | .zero => .zero
  | .succ l => .succ (lvlToM t l)
  | .max a b => .max (lvlToM t a) (lvlToM t b)
  | .imax a b => .imax (lvlToM t a) (lvlToM t b)
  | .param n => .param ((t.lps.findIdx? (· == n)).getD 999)
  | .mvar _ => .param 1000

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

def mkEnv (env : Environment) (t : Tab) : Env where
  recursor n := match env.find? (nameOfM n) with
    | some (.recInfo rv) => some
      { lparams := rv.levelParams.map fun p => (t.lps.findIdx? (· == p)).getD 999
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

def mkOracles (env : Environment) (lctx : LocalContext) (t : Tab) : Oracles where
  whnf e := match Kernel.whnf env lctx (ofM t e) with | .ok r => toM t r | .error _ => e
  infer e := match Kernel.check env lctx (ofM t e) with | .ok r => toM t r | .error _ => .bvar 77777
  isDefEq a b := match Kernel.isDefEq env lctx (ofM t a) (ofM t b) with | .ok r => r | .error _ => false
  isProp e := match Kernel.check env lctx (ofM t e) with
    | .ok ty => match Kernel.whnf env lctx ty with
      | .ok (.sort l) => Formalization.Kernel.Level.normalizesToZero (lvlToM t l)
      | _ => false
    | .error _ => false

/-! ## Cases -/

structure Stats where
  cases : Nat := 0
  fired : Nat := 0
  kernelErrors : Nat := 0
  disagreements : Nat := 0
  viaCtor : Nat := 0
  viaLit : Nat := 0
  viaEta : Nat := 0
  viaK : Nat := 0
  recParams : Nat := 0
  extrasOff : Nat := 0
  firstRule : Nat := 0
  noIndices : Nat := 0
  partialFired : Nat := 0
  recs : Std.HashSet Name := {}

def levelNames : Array Name := #[`w, `v, `u, `u_1, `u_2, `u_3, `v_1]

def tabOf (lctx : LocalContext) (lps : List Name) : Tab :=
  { fvars := lctx.getFVarIds, lps := levelNames ++ lps.toArray.filter (!levelNames.contains ·) }

/-- What the mirror predicts for `Kernel.whnf app`, from its own result. -/
def predict (env : Environment) (lctx : LocalContext) (t : Tab) (app : Expr) :
    Option ME → Option ME
  | none => some (toM t app)
  | some r => match Kernel.whnf env lctx (ofM t r) with
    | .ok k => some (toM t k)
    | .error _ => none

def check1 (st : Stats) (app : Expr) (rec : Name) (lps : List Name) : MetaM Stats := do
  let env ← getEnv
  let lctx ← getLCtx
  let t := tabOf lctx lps
  let E := mkEnv env t
  let O := mkOracles env lctx t
  let em := toM t app
  let mut st := { st with cases := st.cases + 1, recs := st.recs.insert rec }
  match Kernel.whnf env lctx app with
  | .error _ => return { st with kernelErrors := st.kernelErrors + 1 }
  | .ok k =>
    let km := toM t k
    let mr := reduceRec E O em
    if mr.isSome then
      st := { st with fired := st.fired + 1 }
      -- which path
      match getAppArgs' em with
      | _ => pure ()
      match E.recursor (match Formalization.Kernel.Expr.Expr.getAppFn em with
          | .const n _ => n | _ => []) with
      | some rv =>
        match nth? (Formalization.Kernel.Expr.Expr.getAppArgs em) rv.majorIdx with
        | some m =>
          let m1 := kStep E O rv m
          let changedK := !(decide (m1 = m))
          let w := O.whnf m1
          let isLit := match w with | .lit _ => true | _ => false
          let isEta := !isLit && !(decide (prepMajor E O rv m = w))
          if changedK then st := { st with viaK := st.viaK + 1 }
          else if isLit then st := { st with viaLit := st.viaLit + 1 }
          else if isEta then st := { st with viaEta := st.viaEta + 1 }
          else st := { st with viaCtor := st.viaCtor + 1 }
        | none => pure ()
      | none => pure ()
    let ok := fun (r : Option ME) => decide (predict env lctx t app r = some km)
    unless ok mr do
      st := { st with disagreements := st.disagreements + 1 }
      if st.disagreements ≤ 5 then
        IO.println s!"disagreement on {app}\n  kernel {k}\n  mirror {mr.map (ofM t)}"
    unless ok (reduceRecRecParams E O em) do st := { st with recParams := st.recParams + 1 }
    unless ok (reduceRecExtrasOff E O em) do st := { st with extrasOff := st.extrasOff + 1 }
    unless ok (reduceRecFirstRule E O em) do st := { st with firstRule := st.firstRule + 1 }
    unless ok (reduceRecNoIndices E O em) do st := { st with noIndices := st.noIndices + 1 }
    return st
where getAppArgs' (e : ME) : List ME := Formalization.Kernel.Expr.Expr.getAppArgs e

def levelChoices : Array Level :=
  #[.succ .zero, .param `w, .max (.param `w) (.succ .zero), .succ (.param `v), .zero,
    .imax (.succ .zero) (.param `w)]

/-- All recursor applications for one recursor. -/
def testRec (st0 : Stats) (rec : Name) (salt : Nat) : MetaM Stats := do
  let some (.recInfo rv) := (← getEnv).find? rec | return st0
  let lvls := (List.range rv.levelParams.length).map fun i =>
    levelChoices[(i + salt) % levelChoices.size]!
  let recTy ← instantiateTypeLevelParams rv.toConstantVal lvls
  let npre := rv.numParams + rv.numMotives + rv.numMinors
  forallBoundedTelescope recTy (some (npre + rv.numIndices + 1)) fun ys _ => do
    let mut st := st0
    if ys.size != npre + rv.numIndices + 1 then return st
    let pre := ys[0:npre].toArray
    let majorTy ← inferType ys.back!
    let .const _ indLvls := majorTy.getAppFn | return st
    let recC := mkConst rec lvls
    -- controls: missing major, wrong number of levels
    st ← check1 st (mkAppN recC (pre ++ ys[npre:npre + rv.numIndices].toArray)) rec []
    st ← check1 st (mkAppN (mkConst rec (lvls ++ [.zero])) (ys)) rec []
    -- the free major premise of the recursor's own type (no reduction, or structure eta)
    st ← check1 st (mkAppN recC ys) rec []
    for rule in rv.rules do
      let some (.ctorInfo ci) := (← getEnv).find? rule.ctor | continue
      let cparams := majorTy.getAppArgs[0:ci.numParams].toArray
      let cty ← instantiateForall (← instantiateTypeLevelParams ci.toConstantVal indLvls) cparams
      st ← forallTelescope cty fun fs resTy => do
        let mut st := st
        let idx := resTy.getAppArgs[ci.numParams:].toArray
        let ctorApp := mkAppN (mkConst rule.ctor indLvls) (cparams ++ fs)
        let base := pre ++ idx
        let majors : List Expr :=
          [ctorApp,
           mkApp (.lam `x resTy (.bvar 0) .default) ctorApp,
           .letE `x resTy ctorApp (.bvar 0) false]
        for mj in majors do
          st ← check1 st (mkAppN recC (base.push mj)) rec []
        if fs.size + cparams.size > 0 then
          let f0 := st.fired
          st ← check1 st (mkAppN recC (base.push ctorApp.appFn!)) rec []
          if st.fired > f0 then st := { st with partialFired := st.partialFired + 1 }
        -- a free variable of the constructor's result type: K or structure eta
        st ← withLocalDeclD `h resTy fun h => do
          let mut st := st
          st ← check1 st (mkAppN recC (base.push h)) rec []
          st ← withLocalDeclD `e1 (mkConst ``Nat) fun e1 => withLocalDeclD `e2 (mkConst ``Bool) fun e2 => do
            let mut st := st
            st ← check1 st (mkAppN recC ((base.push h).push e1 |>.push e2)) rec []
            st ← check1 st (mkAppN recC ((base.push ctorApp).push e1 |>.push e2)) rec []
            return st
          return st
        return st
    return st

/-! ## Generated families -/

inductive RFK | alpha | nat | prf | recur
  deriving Repr, BEq, Inhabited

def fieldLists : List (List RFK) :=
  [[]] ++ [RFK.alpha, .nat, .prf, .recur].map (fun a => [a]) ++
    ([RFK.alpha, .nat, .prf, .recur].flatMap fun a => [RFK.alpha, .nat, .prf, .recur].map fun b => [a, b])

def ctorLists : List (List (List RFK)) :=
  [[]] ++ fieldLists.map (fun a => [a]) ++
    ((fieldLists.flatMap fun a => fieldLists.map fun b => [a, b]).zipIdx.filterMap fun (c, i) =>
      if i % 11 == 0 then some c else none)

def withParams {β : Type} (np : Nat) (k : Array Expr → MetaM β) : MetaM β :=
  if np = 0 then k #[] else withLocalDeclD `α (mkSort (.succ .zero)) fun a => k #[a]

def withFields {β : Type} (T : Expr) (hasIdx : Bool) (ps : Array Expr) :
    List RFK → Array Expr → (Array Expr → MetaM β) → MetaM β
  | [], acc, k => k acc
  | f :: fs, acc, k => do
    let ty := match f with
      | .alpha => ps[0]?.getD (mkConst ``Nat)
      | .nat => mkConst ``Nat
      | .prf => mkConst ``True
      | .recur => mkAppN T (ps ++ (if hasIdx then #[mkConst ``Nat.zero] else #[]))
    withLocalDeclD `f ty fun x => withFields T hasIdx ps fs (acc.push x) k

def genDecl (i : Nat) (np : Nat) (hasIdx prop : Bool) (cs : List (List RFK)) : MetaM (Option Name) := do
  let T := Name.mkSimple s!"RRG{i}"
  let Tc := mkConst T []
  let sortT := if prop then mkSort .zero else mkSort (.succ .zero)
  let decl? ← withParams np fun ps => do
    let ty ← mkForallFVars ps (if hasIdx then .forallE `i (mkConst ``Nat) sortT .default else sortT)
    let ctors ← cs.zipIdx.mapM fun (fs, j) =>
      withFields Tc hasIdx ps fs #[] fun xs => do
        let natField := (fs.zip xs.toList).find? (fun (f, _) => f == .nat)
        let idx := match natField with
          | some (_, x) => mkApp (mkConst ``Nat.succ) x
          | none => mkConst ``Nat.zero
        let res := mkAppN Tc (ps ++ (if hasIdx then #[idx] else #[]))
        return { name := T ++ Name.mkSimple s!"c{j}", type := ← mkForallFVars (ps ++ xs) res : Constructor }
    return Declaration.inductDecl [] np [{ name := T, type := ty, ctors }] false
  try
    addDecl decl?
    return some T
  catch _ => return none

def natCases (st0 : Stats) : MetaM Stats := do
  let mut st := st0
  let recC := mkConst ``Nat.rec [.succ .zero]
  withLocalDeclD `motive (.forallE `n (mkConst ``Nat) (mkSort (.succ .zero)) .default) fun mot =>
  withLocalDeclD `z (mkApp mot (mkConst ``Nat.zero)) fun z =>
  withLocalDeclD `s (mkConst ``Nat) fun s => do
    let mut st := st
    let majors : List Expr :=
      [mkNatLit 0, mkNatLit 1, mkNatLit 7, mkNatLit (2 ^ 70),
       mkApp (mkConst ``Nat.succ) (mkNatLit 4),
       mkApp3 (mkConst ``OfNat.ofNat [.zero]) (mkConst ``Nat) (mkNatLit 3)
         (mkApp (mkConst ``instOfNatNat) (mkNatLit 3)),
       mkApp2 (mkConst ``Nat.add) (mkNatLit 2) (mkNatLit 3),
       mkApp2 (mkConst ``Nat.mul) (mkNatLit 0) (mkNatLit 3)]
    for mj in majors do
      st ← check1 st (mkAppN recC #[mot, z, s, mj]) ``Nat.rec []
      st ← check1 st (mkAppN recC #[mot, z, s, mj, mkNatLit 5]) ``Nat.rec []
    return st

def run : MetaM Unit := do
  let t0 ← IO.monoMsNow
  let mut st : Stats := {}
  let mut i := 0
  let mut decls := 0
  let mut accepted := 0
  for np in [0, 1] do
    for hasIdx in [false, true] do
      for prop in [false, true] do
        for cs in ctorLists do
          i := i + 1
          decls := decls + 1
          if let some T ← genDecl i np hasIdx prop cs then
            accepted := accepted + 1
            st ← testRec st (T ++ `rec) i
  let fixed : List Name :=
    [``Nat.rec, ``Prod.rec, ``PProd.rec, ``PUnit.rec, ``Bool.rec, ``Option.rec, ``List.rec,
     ``Eq.rec, ``HEq.rec, ``True.rec, ``And.rec, ``Sigma.rec, ``Subtype.rec, ``Fin.rec,
     ``RRS.rec, ``RRS0.rec, ``RRS3.rec, ``RRSP.rec, ``RRSU.rec, ``RRKT.rec,
     ``RREven.rec, ``RROdd.rec, ``RRTree.rec, ``RRForest.rec,
     ``RRNest.rec, ``RRNest.rec_1, ``RRNest.rec_2, ``Acc.rec]
  for (r, j) in fixed.zipIdx do
    for salt in [0, 1, 2] do
      st ← testRec st r (j + salt)
  st ← natCases st
  IO.println s!"generated declarations {decls}, accepted {accepted}; recursors {st.recs.size}"
  IO.println s!"cases {st.cases}, fired {st.fired} (constructor {st.viaCtor}, literal {st.viaLit}, structure eta {st.viaEta}, K {st.viaK}), kernel errors {st.kernelErrors}; constructor applications missing their last argument that still reduce {st.partialFired}"
  IO.println s!"recursor-reduction disagreements {st.disagreements}"
  IO.println s!"wrong mirrors caught: fields after the recursor's parameters {st.recParams}, extra arguments off by one {st.extrasOff}, first rule {st.firstRule}, major index without indices {st.noIndices}"
  IO.println s!"time {(← IO.monoMsNow) - t0} ms"

#eval run
