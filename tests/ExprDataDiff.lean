/-
Differential test: the cached term data, `expr_eq_fn` and `check_no_metavar_no_fvar` mirrors
(Formalization/Kernel/ExprData.lean) against the compiled code.

Data. Random `ExprM Lean.Level` terms (every constructor: bound variables, free variables,
metavariables, sorts and constants over levels with parameters and metavariables, applications,
both binders with names and binder information, `let` with `nondep`, both literal kinds,
metadata and projections), plus metadata chains up to 300 deep, are built as `Lean.Expr` with the
compiled constructors, so their computed field is packed by the C++ `lean_expr_mk_data` and
`lean_expr_mk_app_data`. The whole 64-bit word `Expr.data` is compared with the mirror `data`,
run with the runtime's own `mixHash`, `Hashable` instances and level flags; so are the exported
accessors (`hash`, `approxDepth`, `looseBVarRange`, the four flags) and the exactness claims
(flags against occurrence, range against `lbr`, depth against the clamped structural depth).

Equality. `Expr.eqv` is `@[extern "lean_expr_eqv"]` (`is_equal`) and `Expr.equal` is
`@[extern "lean_expr_equal"]` (`is_bi_equal`). Both are compared with the specification (equality
after erasing binder names, binder information and `let` names; equality) and with the mirror
`eqApply` run with the real hash, no pointer sharing and a cache that hits on held pairs, on five
kinds of pair: random, equal terms rebuilt as separate objects, binder-renamed copies, one-leaf
mutations, and pairs with equal 32-bit hash and different structure found by bucketing random
terms. The last kind passes the hash and kind shortcuts.

Closure check. For each term `e`, an `opaque`, a `def` and a `theorem` with value `e` go straight
to the kernel (`Kernel.Environment.addDecl`). The value's closure check runs after the type's,
before inference, so the kernel throws `declHasMVars`, `declHasFVars`, or gets past it; the mirror
predicts which from the cached word.

Wrong mirrors measure what the test can see: the binder range without the
`- 1`, `has_fvar` blind to binder bodies, an unclamped depth, and equality by kind and hash alone.

Run: `lake env lean tests/ExprDataDiff.lean`.
-/
import Lean
import Formalization
open Lean
open Formalization.Kernel.ExprData

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

abbrev M := ExprM Lean.Level
instance : Inhabited M := ⟨.bvar 0⟩
deriving instance DecidableEq for Lean.LevelMVarId
deriving instance DecidableEq for Lean.Level

def toName (n : List String) : Name := n.foldl Name.str .anonymous
def fv (x : Nat) : FVarId := ⟨Name.mkSimple s!"x{x}"⟩
def mv (x : Nat) : MVarId := ⟨Name.mkSimple s!"m{x}"⟩

def toBI : Formalization.Kernel.ExprData.BinderInfo → Lean.BinderInfo
  | .default => .default | .implicit => .implicit | .strictImplicit => .strictImplicit
  | .instImplicit => .instImplicit

def toLit : Formalization.Kernel.ExprData.Literal → Lean.Literal
  | .natVal n => .natVal n
  | .strVal s => .strVal s

def toKV (m : Formalization.Kernel.ExprData.MData) : KVMap := ⟨m.map fun (k, v) => (toName k, DataValue.ofString v)⟩

def toLean : M → Lean.Expr
  | .bvar i => .bvar i
  | .fvar x => .fvar (fv x)
  | .mvar x => .mvar (mv x)
  | .sort l => .sort l
  | .const n ls => .const (toName n) ls
  | .app f a => .app (toLean f) (toLean a)
  | .lam n t b bi => .lam (toName n) (toLean t) (toLean b) (toBI bi)
  | .forallE n t b bi => .forallE (toName n) (toLean t) (toLean b) (toBI bi)
  | .letE n t v b nd => .letE (toName n) (toLean t) (toLean v) (toLean b) nd
  | .lit v => .lit (toLit v)
  | .mdata m e => .mdata (toKV m) (toLean e)
  | .proj s i e => .proj (toName s) i (toLean e)

def ctx : Ctx Lean.Level where
  mix a b := (mixHash a.toUInt64 b.toUInt64).toNat
  hName n := (hash (toName n)).toNat
  hLevel l := (hash l).toNat
  hLevels ls := (hash ls).toNat
  hNat i := (hash i).toNat
  hFVar x := (hash (fv x)).toNat
  hMVar x := (hash (mv x)).toNat
  hLit l := (hash (toLit l)).toNat
  lvlMVar := Lean.Level.hasMVar
  lvlParam := Lean.Level.hasParam

/-! ### Random terms -/

def next (s : Nat) : Nat := (s * 6364136223846793005 + 1442695040888963407) % 2^64

def levels : Array Lean.Level :=
  #[.zero, .succ .zero, .param `u, .param `v, .mvar ⟨`a⟩, .max (.param `u) (.succ .zero),
    .imax (.param `v) .zero, .succ (.mvar ⟨`b⟩)]
def names : Array (List String) := #[["Nat"], ["f"], ["g", "h"], ["x"], ["y"]]
def bis : Array Formalization.Kernel.ExprData.BinderInfo := #[.default, .implicit, .strictImplicit, .instImplicit]

def pickL (s : Nat) : Lean.Level := levels[s / 13 % levels.size]!
def pickN (s : Nat) : List String := names[s / 17 % names.size]!
def pickB (s : Nat) : Formalization.Kernel.ExprData.BinderInfo := bis.getD (s / 19 % bis.size) .default

def genLeaf (s : Nat) : M :=
  match s % 9 with
  | 0 | 1 => .bvar (s / 7 % 4)
  | 2 => .fvar (s / 7 % 3)
  | 3 => .mvar (s / 7 % 2)
  | 4 => .sort (pickL s)
  | 5 => .const (pickN s) (if s / 23 % 2 = 0 then [] else [pickL s, pickL (s / 29)])
  | 6 => .lit (.natVal (s / 7 % 50))
  | 7 => .lit (.strVal s!"s{s / 7 % 5}")
  | _ => .const (pickN s) []

def gen : Nat → Nat → M × Nat
  | 0, s => let s := next s; (genLeaf s, s)
  | d + 1, s =>
    let s := next s
    match s % 12 with
    | 0 | 1 => (genLeaf s, s)
    | 2 | 3 => let (a, s) := gen d s; let (b, s) := gen d s; (.app a b, s)
    | 4 => let (a, s) := gen d s; let (b, s) := gen d s; (.lam (pickN s) a b (pickB s), s)
    | 5 => let (a, s) := gen d s; let (b, s) := gen d s; (.forallE (pickN s) a b (pickB s), s)
    | 6 => let (a, s) := gen d s; let (b, s) := gen d s; let (c, s) := gen d s
           (.letE (pickN s) a b c (s / 31 % 2 = 0), s)
    | 7 => let (a, s) := gen d s; (.mdata (if s / 37 % 2 = 0 then [] else [(["k"], "v")]) a, s)
    | 8 => let (a, s) := gen d s; (.proj (pickN s) (s / 41 % 3) a, s)
    | 9 => let (a, s) := gen d s; let (b, s) := gen d s; (.app (.app a b) b, s)
    | _ => let (a, s) := gen d s; (.lam (pickN s) (.sort .zero) a .default, s)

def chainM : Nat → M
  | 0 => .fvar 0
  | n + 1 => .mdata [] (chainM n)

/-! ### Test-side structural equality, for the specification -/

def sameB (u : Bool) : M → M → Bool
  | .bvar i, .bvar j => i == j
  | .fvar x, .fvar y => x == y
  | .mvar x, .mvar y => x == y
  | .sort l, .sort l' => l == l'
  | .const n ls, .const n' ls' => n == n' && ls == ls'
  | .app f x, .app g y => sameB u f g && sameB u x y
  | .lam n t b bi, .lam n' t' b' bi' | .forallE n t b bi, .forallE n' t' b' bi' =>
      sameB u t t' && sameB u b b' && (!u || (n == n' && bi.toNat == bi'.toNat))
  | .letE n t v b nd, .letE n' t' v' b' nd' =>
      sameB u t t' && sameB u v v' && sameB u b b' && nd == nd' && (!u || n == n')
  | .lit (.natVal a), .lit (.natVal b) => a == b
  | .lit (.strVal a), .lit (.strVal b) => a == b
  | .mdata m e, .mdata m' e' => sameB u e e' && m == m'
  | .proj s i e, .proj s' i' e' => sameB u e e' && s == s' && i == i'
  | _, _ => false

def renameBinders (s : Nat) : M → M
  | .app f a => .app (renameBinders s f) (renameBinders (s + 1) a)
  | .lam _ t b _ => .lam (pickN (s * 7)) (renameBinders s t) (renameBinders (s + 3) b) (pickB (s * 11))
  | .forallE _ t b _ => .forallE (pickN (s * 7)) (renameBinders s t) (renameBinders (s + 3) b) (pickB (s * 11))
  | .letE _ t v b nd => .letE (pickN (s * 5)) (renameBinders s t) (renameBinders s v) (renameBinders s b) nd
  | .mdata m e => .mdata m (renameBinders s e)
  | .proj n i e => .proj n i (renameBinders s e)
  | e => e

def mutate : M → M
  | .bvar i => .bvar (i + 1)
  | .fvar x => .fvar (x + 1)
  | .mvar x => .mvar (x + 1)
  | .sort l => .sort (.succ l)
  | .const n ls => .const (n ++ ["z"]) ls
  | .app f a => .app (mutate f) a
  | .lam n t b bi => .lam n (mutate t) b bi
  | .forallE n t b bi => .forallE n (mutate t) b bi
  | .letE n t v b nd => .letE n (mutate t) v b nd
  | .lit (.natVal v) => .lit (.natVal (v + 1))
  | .lit (.strVal v) => .lit (.strVal (v ++ "z"))
  | .mdata m e => .mdata m (mutate e)
  | .proj s i e => .proj s (i + 1) e

/-! ### Wrong mirrors -/

/-- The binder range without `- 1`. -/
def lbrNoShift : M → Nat
  | .bvar i => i + 1
  | .app f a => max (lbrNoShift f) (lbrNoShift a)
  | .lam _ t b _ | .forallE _ t b _ => max (lbrNoShift t) (lbrNoShift b)
  | .letE _ t v b _ => max (max (lbrNoShift t) (lbrNoShift v)) (lbrNoShift b)
  | .mdata _ e | .proj _ _ e => lbrNoShift e
  | _ => 0

/-- `has_fvar` blind to binder bodies. -/
def fvarShallow : M → Bool
  | .fvar _ => true
  | .app f a => fvarShallow f || fvarShallow a
  | .lam _ t _ _ | .forallE _ t _ _ => fvarShallow t
  | .letE _ t v _ _ => fvarShallow t || fvarShallow v
  | .mdata _ e | .proj _ _ e => fvarShallow e
  | _ => false

def oracles (useCache : Bool) : EqOracles Lean.Level where
  hs e := dHash (data ctx e)
  eqp _ _ := false
  shared _ _ := useCache
  hit c a b := c.any fun p => sameB true p.1 a && sameB true p.2 b

/-! ### Runs -/

def runData (terms : Array M) : IO Unit := do
  let mut bad := 0
  let mut exactBad := 0
  let mut noShift := 0
  let mut shallow := 0
  let mut unclamped := 0
  let mut withF := 0
  for e in terms do
    let x := toLean e
    let w := data ctx e
    let d : UInt64 := x.data
    let ok := d.toNat == w && x.hash.toNat == dHash w && x.approxDepth.toNat == dDepth w &&
      x.looseBVarRange == dRange w && x.hasFVar == dHasFVar w && x.hasExprMVar == dHasExprMVar w &&
      x.hasLevelMVar == dHasLevelMVar w && x.hasLevelParam == dHasLevelParam w
    if !ok then
      bad := bad + 1
      if bad ≤ 5 then IO.println s!"data disagreement on {x}: runtime {d.toNat}, mirror {w}"
    let exact := dHasFVar w == occFVar e && dHasExprMVar w == occMVar e &&
      dHasLevelMVar w == anyLevel Lean.Level.hasMVar e &&
      dHasLevelParam w == anyLevel Lean.Level.hasParam e && dRange w == lbr e &&
      dDepth w == clamp (sdepth e) && x.hasLooseBVars == decide (0 < lbr e)
    if !exact then exactBad := exactBad + 1
    if occFVar e then withF := withF + 1
    if lbrNoShift e != x.looseBVarRange then noShift := noShift + 1
    if fvarShallow e != x.hasFVar then shallow := shallow + 1
    if sdepth e != x.approxDepth.toNat then unclamped := unclamped + 1
  IO.println s!"terms {terms.size} ({withF} with a free variable): data disagreements {bad}, exactness failures {exactBad}"
  IO.println s!"wrong mirrors caught: range without -1 {noShift}, has_fvar blind to bodies {shallow}, unclamped depth {unclamped}"

def runEq (pairs : Array (String × M × M)) : IO Unit := do
  let mut bad := 0
  let mut hashOnly := 0
  let mut counts : Std.HashMap String Nat := {}
  let mut eqvTrue := 0
  let mut equalTrue := 0
  for (kind, a, b) in pairs do
    let x := toLean a
    let y := toLean b
    let eqv := x.eqv y
    let equal := x.equal y
    let specEqv := sameB false a b
    let specEq := sameB true a b
    let m0 := (eqApply false (oracles false) [] true a b).1
    let m1 := (eqApply true (oracles false) [] true a b).1
    let m0c := (eqApply false (oracles true) [] true a b).1
    let m1c := (eqApply true (oracles true) [] true a b).1
    if eqv then eqvTrue := eqvTrue + 1
    if equal then equalTrue := equalTrue + 1
    counts := counts.insert kind ((counts.getD kind 0) + 1)
    unless eqv == specEqv && equal == specEq && m0 == eqv && m1 == equal && m0c == eqv && m1c == equal do
      bad := bad + 1
      if bad ≤ 5 then IO.println s!"eq disagreement ({kind}) on {x} / {y}: eqv {eqv} equal {equal} spec {specEqv} {specEq} mirror {m0} {m1} {m0c} {m1c}"
    if (a.kind == b.kind && x.hash == y.hash) != eqv then hashOnly := hashOnly + 1
  IO.println s!"pairs {pairs.size} {counts.toList}: eqv true {eqvTrue}, equal true {equalTrue}, disagreements {bad}"
  IO.println s!"wrong mirror caught: equality by kind and hash alone {hashOnly}"

inductive Verdict | mvars | fvars | other | ok
  deriving BEq, Repr

def kernelVerdict (env : Kernel.Environment) (d : Declaration) : Verdict :=
  match env.addDecl {} d with
  | .error (.declHasMVars ..) => .mvars
  | .error (.declHasFVars ..) => .fvars
  | .error _ => .other
  | .ok _ => .ok

def mirrorPasses (e : M) : Bool := checkNoMVarNoFVar (data ctx e)

def runClosure (terms : Array M) : CoreM Unit := do
  let env := (← getEnv).toKernelEnv
  let nat : Lean.Expr := .const ``Nat []
  let tru : Lean.Expr := .const ``True []
  let mut n := 0
  let mut bad := 0
  let mut rejected := 0
  let mut shallowCaught := 0
  for i in [0:terms.size] do
    let e := terms[i]!
    let v := toLean e
    let w := data ctx e
    let want : Verdict := if dHasExprMVar w || dHasLevelMVar w then .mvars
      else if dHasFVar w then .fvars else .other
    let no := Name.mkSimple s!"EDo{i}"
    let nd := Name.mkSimple s!"EDd{i}"
    let nt := Name.mkSimple s!"EDt{i}"
    let decls : List Declaration :=
      [.opaqueDecl ({ name := no, levelParams := [], type := nat, value := v, isUnsafe := false, all := [no] } : OpaqueVal),
       .defnDecl ({ name := nd, levelParams := [], type := nat, value := v, hints := .opaque, safety := .safe, all := [nd] } : DefinitionVal),
       .thmDecl ({ name := nt, levelParams := [], type := tru, value := v, all := [nt] } : TheoremVal)]
    for d in decls do
      n := n + 1
      let k := kernelVerdict env d
      let k' := if k == .ok then Verdict.other else k
      if k' != .other then rejected := rejected + 1
      if k' != want then
        bad := bad + 1
        if bad ≤ 5 then IO.println s!"closure disagreement on {v}: kernel {repr k}, mirror {repr want}"
      if (k' == .fvars) != (!(dHasExprMVar w || dHasLevelMVar w) && fvarShallow e) then
        shallowCaught := shallowCaught + 1
  IO.println s!"declarations {n}, closure rejections {rejected}, disagreements {bad}; has_fvar blind to bodies caught {shallowCaught}"

def runAll : CoreM Unit := do
  let mut s := 72711
  let mut terms : Array M := #[]
  for _ in [0:3000] do
    let (e, s') := gen 4 s
    s := s'
    terms := terms.push e
  for k in [250, 255, 256, 257, 300] do
    terms := terms.push (chainM k)
    terms := terms.push (.lam ["x"] (.sort .zero) (chainM k) .default)
  runData terms
  -- pairs
  let mut pairs : Array (String × M × M) := #[]
  for i in [0:1000] do
    pairs := pairs.push ("random", terms[i]!, terms[i + 1000]!)
    pairs := pairs.push ("rebuilt", terms[i]!, terms[i]!)
    pairs := pairs.push ("binder-renamed", terms[i]!, renameBinders i terms[i]!)
    pairs := pairs.push ("mutated", terms[i]!, mutate terms[i]!)
  -- collisions of the 32-bit hash among small terms
  let mut seen : Std.HashMap UInt64 M := {}
  let mut coll := 0
  let mut t := 14806
  for _ in [0:300000] do
    let (e, t') := gen 2 t
    t := t'
    let h := (toLean e).hash
    match seen.get? h with
    | some e' =>
      if !sameB false e e' && coll < 50 then
        pairs := pairs.push ("hash-collision", e, e')
        coll := coll + 1
    | none => seen := seen.insert h e
  runEq pairs
  runClosure terms

#eval runAll
