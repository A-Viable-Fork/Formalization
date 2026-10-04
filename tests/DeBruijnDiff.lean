/-
Differential test: the de Bruijn mirrors (Formalization/Kernel/DeBruijn.lean) against the compiled
kernel.

Part A, the exported operations. `Expr.instantiate`, `instantiate1`, `instantiateRev`,
`instantiateRange`, `instantiateRevRange`, `abstract`, `abstractRange`, `liftLooseBVars`,
`lowerLooseBVars` and `hasLooseBVar` are `@[extern]` to the C++ of instantiate.cpp, abstract.cpp
and expr.cpp at the pin. `instantiate1`, `liftLooseBVars`, `lowerLooseBVars` and `hasLooseBVar`
call the kernel's own `instantiate`, `lift_loose_bvars`, `lower_loose_bvars` and `has_loose_bvar`;
`instantiate`, `instantiateRev` and `abstract` call exported twins (`lean_expr_instantiate_core`,
`lean_expr_instantiate_rev_core`, `lean_expr_abstract_core`) whose callbacks are the kernel
functions' at offset 0. Random terms with loose bound variables, free variables, every
constructor; random substitutions (which have loose bound variables too), offsets and lists.

Part B, the beta step of `whnf_core`. `Kernel.whnf` on closed beta redexes
`(λ x₁ … xₘ. b) a₁ … aₙ` (also under metadata and `let` heads) against a mirror of `whnf_core`
built from `betaStep`, `instantiate` and `mkRevApp`. The arguments contain no self-application,
so reduction terminates.

Part C, `cheap_beta_reduce`. `Kernel.check (λ x : Nat. h)` where `h` is a local whose type is a
closed beta redex: `infer_lambda` returns `∀ x : Nat, cheap_beta_reduce(type of h)`.

The wrong mirrors of DeBruijn.lean run on the same cases and must be caught.

Not reached: the kernel's `instantiate` at a nonzero offset `s` (no caller in src/kernel),
`apply_beta` and `head_beta_reduce` (no caller in src/kernel; Lean's `Expr.headBeta` is Lean
code, not an extern), metavariables (the exported `abstract` also abstracts them; the mirror has
none).

Run: `lake env lean tests/DeBruijnDiff.lean`.
-/
import Lean
import Formalization
open Lean
open Formalization.Kernel.DeBruijn
abbrev ME := Formalization.Kernel.Expr.Expr
abbrev ML := Formalization.Kernel.Level.Level

set_option maxHeartbeats 0

/-! ## Conversions -/

def nFV : Nat := 6
def fvIds : Array FVarId := (Array.range nFV).map fun i => ⟨Name.mkNum `dbfv i⟩

def lvlToM : Level → ML
  | .zero => .zero
  | .succ l => .succ (lvlToM l)
  | .max a b => .max (lvlToM a) (lvlToM b)
  | .imax a b => .imax (lvlToM a) (lvlToM b)
  | _ => .param 1000

def lvlOfM : ML → Level
  | .zero => .zero
  | .succ l => .succ (lvlOfM l)
  | .max a b => .max (lvlOfM a) (lvlOfM b)
  | .imax a b => .imax (lvlOfM a) (lvlOfM b)
  | .param _ => .param `u

def nameToM : Name → List String
  | .anonymous => []
  | .str p s => nameToM p ++ [s]
  | .num p k => nameToM p ++ [toString k]

def nameOfM (l : List String) : Name := l.foldl (fun n s => .str n s) .anonymous

def toM : Expr → ME
  | .bvar i => .bvar i
  | .fvar id => .fvar ((fvIds.findIdx? (· == id)).getD 100000)
  | .mvar _ => .fvar 200000
  | .sort l => .sort (lvlToM l)
  | .const n ls => .const (nameToM n) (ls.map lvlToM)
  | .app f a => .app (toM f) (toM a)
  | .lam _ ty b _ => .lam (toM ty) (toM b)
  | .forallE _ ty b _ => .pi (toM ty) (toM b)
  | .letE _ ty v b _ => .letE (toM ty) (toM v) (toM b)
  | .lit (.natVal n) => .lit n
  | .lit (.strVal s) => .const ["__strlit", s] []
  | .mdata _ e => .mdata (toM e)
  | .proj s i e => .proj (nameToM s) i (toM e)

def ofM : ME → Expr
  | .bvar i => .bvar i
  | .fvar i => .fvar (fvIds[i]?.getD ⟨`unknownFVar⟩)
  | .sort l => .sort (lvlOfM l)
  | .const n ls => .const (nameOfM n) (ls.map lvlOfM)
  | .app f a => .app (ofM f) (ofM a)
  | .lam ty b => .lam `x (ofM ty) (ofM b) .default
  | .pi ty b => .forallE `x (ofM ty) (ofM b) .default
  | .letE ty v b => .letE `x (ofM ty) (ofM v) (ofM b) false
  | .lit n => .lit (.natVal n)
  | .mdata e => .mdata (KVMap.empty.insert `k (.ofNat 1)) (ofM e)
  | .proj s i e => .proj (nameOfM s) i (ofM e)

/-! ## Random terms -/

abbrev R := StateM UInt64

def next : R Nat := modifyGet fun (s : UInt64) =>
  let s' := s * 6364136223846793005 + 1442695040888963407
  ((s' >>> 33).toNat, s')

def pick (n : Nat) : R Nat := do return (← next) % (max n 1)

/-- A random term of depth at most `d`; bound variables below `bv` (at the root), so loose ones
are produced when `bv` exceeds the binders crossed. `lamOk`: lambdas allowed. `projOk`. -/
partial def gen (d bv : Nat) (lamOk projOk : Bool := true) : R ME := do
  let k ← pick (if d = 0 then 5 else 12)
  match k with
  | 0 => if bv = 0 then return .fvar (← pick nFV) else return .bvar (← pick bv)
  | 1 => return .fvar (← pick nFV)
  | 2 => return .sort (if (← pick 2) = 0 then .zero else .succ .zero)
  | 3 => return .const ["Nat"] []
  | 4 => return .lit (← pick 3)
  | 5 | 6 => return .app (← gen (d - 1) bv lamOk projOk) (← gen (d - 1) bv lamOk projOk)
  | 7 => if lamOk then return .lam (← gen (d - 1) bv lamOk projOk) (← gen (d - 1) (bv + 1) lamOk projOk)
         else return .fvar (← pick nFV)
  | 8 => return .pi (← gen (d - 1) bv lamOk projOk) (← gen (d - 1) (bv + 1) lamOk projOk)
  | 9 => return .letE (← gen (d - 1) bv lamOk projOk) (← gen (d - 1) bv lamOk projOk)
           (← gen (d - 1) (bv + 1) lamOk projOk)
  | 10 => return .mdata (← gen (d - 1) bv lamOk projOk)
  | _ => if projOk then return .proj ["Prod"] (← pick 2) (← gen (d - 1) bv lamOk projOk)
         else return .app (← gen (d - 1) bv lamOk projOk) (.fvar (← pick nFV))

def genList (n d bv : Nat) : R (List ME) := do
  let mut l := []
  for _ in [0:n] do l := (← gen d bv) :: l
  return l

/-! ## The wrong mirrors, as whole operations -/

def instStrict (e : ME) (vs : List ME) : ME :=
  if range e ≤ 0 ∨ vs.length = 0 then e else replaceOff (instCbStrict 0 vs) e 0
def instLift1 (e : ME) (vs : List ME) : ME :=
  if range e ≤ 0 ∨ vs.length = 0 then e else replaceOff (instCbLift1 0 vs) e 0
def instRevOff (e : ME) (vs : List ME) : ME :=
  if range e = 0 then e else replaceOff (instRevCbOff vs) e 0
def liftStrict (e : ME) (s d : Nat) : ME :=
  if d = 0 ∨ range e ≤ s then e else replaceOff (liftCbStrict s d) e 0
def abstractFwd (e : ME) (ps : List Nat) : ME :=
  if !hasFVar e then e else replaceOff (abstractCbFwd ps) e 0

/-! ## Part A -/

structure A where
  ops : Nat := 0
  dis : Nat := 0
  byOp : Std.HashMap String Nat := {}
  strict : Nat := 0
  lift1 : Nat := 0
  revOff : Nat := 0
  liftS : Nat := 0
  absFwd : Nat := 0

def A.cmp (a : A) (op : String) (lean : Expr) (mirror : ME) (ctx : String) : IO A := do
  let ok := decide (toM lean = mirror)
  let a := { a with ops := a.ops + 1, byOp := a.byOp.insert op (a.byOp.getD op 0 + 1) }
  if ok then return a
  if a.dis < 5 then IO.println s!"disagreement {op}: {ctx}\n  lean   {lean}\n  mirror {ofM mirror}"
  return { a with dis := a.dis + 1 }

def partA (n : Nat) : IO A := do
  let mut a : A := {}
  let mut seed : UInt64 := 20261003
  for _ in [0:n] do
    let ((e, vs, v, xs, s, d, i, b, en), s') := (do
      let e ← gen 4 4
      let vs ← genList (← pick 4) 2 3
      let v ← gen 2 3
      let xs ← (List.range (← pick 4)).mapM fun _ => pick nFV
      let s ← pick 5
      let d ← pick 4
      let i ← pick 7
      let b ← pick (vs.length + 1)
      let en ← pick (vs.length + 1)
      return (e, vs, v, xs, s, d, i, min b en, max b en)) |>.run seed
    seed := s'
    let le := ofM e
    let lvs := (vs.map ofM).toArray
    let ctx := s!"{le}"
    a ← a.cmp "instantiate" (le.instantiate lvs) (instantiate e 0 vs) ctx
    a ← a.cmp "instantiate1" (le.instantiate1 (ofM v)) (instantiate e 0 [v]) ctx
    a ← a.cmp "instantiateRev" (le.instantiateRev lvs) (instantiateRev e vs) ctx
    a ← a.cmp "instantiateRange" (le.instantiateRange b en lvs) (instantiate e 0 ((vs.drop b).take (en - b))) ctx
    a ← a.cmp "instantiateRevRange" (le.instantiateRevRange b en lvs) (instantiateRev e ((vs.drop b).take (en - b))) ctx
    let lxs := (xs.map fun x => ofM (.fvar x)).toArray
    a ← a.cmp "abstract" (le.abstract lxs) (abstract e xs) ctx
    a ← a.cmp "abstractRange" (le.abstractRange d lxs) (abstract e (xs.take d)) ctx
    a ← a.cmp "liftLooseBVars" (le.liftLooseBVars s d) (lift e s d) ctx
    if d ≤ s then
      a ← a.cmp "lowerLooseBVars" (le.lowerLooseBVars s d) (lower e s d) ctx
    else
      a ← a.cmp "lowerLooseBVars (s < d, guard)" (le.lowerLooseBVars s d) e ctx
    let hb := le.hasLooseBVar i
    a := { a with ops := a.ops + 1, byOp := a.byOp.insert "hasLooseBVar" (a.byOp.getD "hasLooseBVar" 0 + 1) }
    unless hb == hasLooseBVar e i do
      a := { a with dis := a.dis + 1 }
      if a.dis ≤ 5 then IO.println s!"disagreement hasLooseBVar {i}: {ctx}"
    -- wrong mirrors
    let li := toM (le.instantiate lvs)
    unless decide (instStrict e vs = li) do a := { a with strict := a.strict + 1 }
    unless decide (instLift1 e vs = li) do a := { a with lift1 := a.lift1 + 1 }
    unless decide (instRevOff e vs = toM (le.instantiateRev lvs)) do a := { a with revOff := a.revOff + 1 }
    unless decide (liftStrict e s d = toM (le.liftLooseBVars s d)) do a := { a with liftS := a.liftS + 1 }
    unless decide (abstractFwd e xs = toM (le.abstract lxs)) do a := { a with absFwd := a.absFwd + 1 }
  return a

/-! ## Part B: `whnf_core`'s beta step, through `Kernel.whnf` -/

/-- A mirror of `whnf_core` on the terms generated here (no projections, constants without
values, free variables without values), with the beta step `step`. `none` when out of fuel. -/
partial def whnfM (step : ME → List ME → ME) (fuel : Nat) (e : ME) : Option ME :=
  if fuel = 0 then none else
  match e with
  | .mdata e => whnfM step (fuel - 1) e
  | .letE _ v b => whnfM step (fuel - 1) (instantiate b 0 [v])
  | .app _ _ =>
    let f0 := Formalization.Kernel.Expr.Expr.getAppFn e
    let rargs := getAppRevArgs e
    match whnfM step (fuel - 1) f0 with
    | none => none
    | some f =>
      if isLam f then whnfM step (fuel - 1) (step f rargs)
      else if decide (f = f0) then some e
      else whnfM step (fuel - 1) (mkRevApp f rargs.length rargs)
  | e => some e

/-- An argument: closed, no self-application (only `λ. #0` and `λ. fvar` as lambdas). -/
def genArg : R ME := do
  match ← pick 4 with
  | 0 => return .lam (.const ["Nat"] []) (.bvar 0)
  | 1 => return .lam (.const ["Nat"] []) (.fvar (← pick nFV))
  | _ => gen 2 0 false false

/-- A closed redex: `m` lambdas, a body over them, `n` arguments; optionally under a metadata or
`let` head. -/
def genRedex : R ME := do
  let m := (← pick 3) + 1
  let mut body ← gen 3 m false false
  let mut f := body
  for _ in [0:m] do f := .lam (.const ["Nat"] []) f
  match ← pick 5 with
  | 0 => f := .mdata f
  | 1 => f := .letE (.const ["Nat"] []) (.lit 1) (lift f 0 1)
  | _ => pure ()
  let n := (← pick 4) + 1
  let mut e := f
  for _ in [0:n] do e := .app e (← genArg)
  return e

structure B where
  cases : Nat := 0
  errors : Nat := 0
  skipped : Nat := 0
  dis : Nat := 0
  fwd : Nat := 0
  app : Nat := 0
  partialBeta : Nat := 0
  extra : Nat := 0

def partB (n : Nat) : CoreM B := do
  let env ← getEnv
  let mut lctx : LocalContext := {}
  for i in [0:nFV] do
    lctx := lctx.mkLocalDecl fvIds[i]! (Name.mkSimple s!"h{i}") (mkConst ``Nat)
  let mut b : B := {}
  let mut seed : UInt64 := 4242
  for _ in [0:n] do
    let (e, s') := genRedex.run seed
    seed := s'
    match whnfM betaStep 400 e with
    | none => b := { b with skipped := b.skipped + 1 }
    | some r =>
      b := { b with cases := b.cases + 1 }
      let nl := Formalization.Kernel.Expr.Expr.getAppArgs e |>.length
      let rec lamDepth : ME → Nat
        | .lam _ x => lamDepth x + 1
        | .mdata x => lamDepth x
        | .letE _ _ x => lamDepth x
        | _ => 0
      let ld := lamDepth (Formalization.Kernel.Expr.Expr.getAppFn e)
      if ld < nl then b := { b with extra := b.extra + 1 }
      if nl < ld then b := { b with partialBeta := b.partialBeta + 1 }
      match Kernel.whnf env lctx (ofM e) with
      | .error _ => b := { b with errors := b.errors + 1 }
      | .ok k =>
        unless decide (toM k = r) do
          b := { b with dis := b.dis + 1 }
          if b.dis ≤ 5 then IO.println s!"whnf disagreement on {ofM e}\n  kernel {k}\n  mirror {ofM r}"
        unless decide (whnfM betaStepFwd 400 e = some (toM k)) do b := { b with fwd := b.fwd + 1 }
        unless decide (whnfM betaStepApp 400 e = some (toM k)) do b := { b with app := b.app + 1 }
  return b

/-! ## Part C: `cheap_beta_reduce`, through `infer_lambda` -/

structure C where
  cases : Nat := 0
  errors : Nat := 0
  dis : Nat := 0
  reduced : Nat := 0

def partC (n : Nat) : CoreM C := do
  let env ← getEnv
  let hId : FVarId := ⟨`dbh⟩
  let xId : FVarId := ⟨`dbx⟩
  let mut c : C := {}
  let mut seed : UInt64 := 777
  for _ in [0:n] do
    let (e, s') := genRedex.run seed
    seed := s'
    -- strip a metadata or let head: cheap_beta_reduce needs a lambda head
    let e := match Formalization.Kernel.Expr.Expr.getAppFn e with
      | .mdata _ | .letE _ _ _ => Formalization.Kernel.Expr.Expr.mkAppN (.lam (.const ["Nat"] []) (.bvar 0))
          (Formalization.Kernel.Expr.Expr.getAppArgs e)
      | _ => e
    let mut lctx : LocalContext := {}
    for i in [0:nFV] do
      lctx := lctx.mkLocalDecl fvIds[i]! (Name.mkSimple s!"h{i}") (mkConst ``Nat)
    lctx := lctx.mkLocalDecl hId `h (ofM e)
    let lam := Expr.lam `x (mkConst ``Nat) (.fvar hId) .default
    c := { c with cases := c.cases + 1 }
    let _ := xId
    match Kernel.check env lctx lam with
    | .error _ => c := { c with errors := c.errors + 1 }
    | .ok (.forallE _ _ r _) =>
      let m := cheapBeta e
      unless decide (m = e) do c := { c with reduced := c.reduced + 1 }
      unless decide (toM r = m) do
        c := { c with dis := c.dis + 1 }
        if c.dis ≤ 5 then IO.println s!"cheap_beta disagreement on {ofM e}\n  kernel {r}\n  mirror {ofM m}"
    | .ok t =>
      c := { c with dis := c.dis + 1 }
      IO.println s!"unexpected type {t}"
  return c

#eval show CoreM Unit from do
  let t0 ← IO.monoMsNow
  let a ← partA 3000
  IO.println s!"part A: {a.ops} comparisons over 3000 terms ({a.byOp.toList}); disagreements {a.dis}"
  IO.println s!"part A wrong mirrors caught: instantiate strict {a.strict}, lift by one more {a.lift1}, instantiate_rev off by one {a.revOff}, lift strict {a.liftS}, abstract from the front {a.absFwd}"
  let b ← partB 3000
  IO.println s!"part B: {b.cases} beta redexes through Kernel.whnf ({b.extra} with arguments left over, {b.partialBeta} with lambdas left over, {b.skipped} skipped for fuel); kernel errors {b.errors}; whnf disagreements {b.dis}"
  IO.println s!"part B wrong mirrors caught: instantiate in application order {b.fwd}, mk_app on the reversed buffer {b.app}"
  let c ← partC 2000
  IO.println s!"part C: {c.cases} cheap_beta_reduce cases through Kernel.check ({c.reduced} reduced); kernel errors {c.errors}; cheap_beta disagreements {c.dis}"
  IO.println s!"debruijn disagreements {a.dis + b.dis + c.dis}; time {(← IO.monoMsNow) - t0} ms"
