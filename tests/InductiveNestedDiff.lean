/-
Differential test: the nested-inductive round trip (Formalization/Kernel/InductiveNested.lean,
`restore_eliminateCtor`) against the compiled kernel.

Every declaration `T (α₁ … αₚ : Type) : Type` (p = 0, 1, 2) with one or two constructors, each
taking zero to two fields from a pool of field shapes, is enumerated: `αᵢ`, `T αs`, `Nat`, and
nested occurrences `List (T αs)`, `Option (T αs)`, `Prod α₁ (T αs)`, `List (List (T αs))`,
`Prod (T αs) (List (T αs))`, `Array (Option (T αs))`, `Nat → List (T αs)`, and `List αᵢ` (not
nested). Each goes straight to the kernel (`Kernel.Environment.addDecl`), which eliminates the
nested occurrences, checks the auxiliary declaration and restores.

Observed, and compared:
* kernel: on acceptance, the constructor type the environment holds is the one submitted (the
  kernel's own round trip, auxiliary-free);
* mirror: on the same constructor type, converted to the term mirror, `eliminateCtor` over the
  parameters `As` against the table its nested occurrences need, then `restoreNested` over fresh
  `As'`, gives the submitted type back; and elimination does rewrite (the eliminated type differs
  whenever a nested occurrence is present).
The hypotheses of the theorem are checked on each case (closed, no `_nested` name).

Two wrong mirrors show the test can see: restoration abstracting the parameters in reverse order,
and elimination that skips `replace_params` (stores keys over the constructor's own `As`).

Probes: a nested constructor type with a loose bound variable is rejected by the kernel (so the
`hbv` hypothesis costs nothing), while the mirror's round trip breaks on it (`loose_breaks`); a
parameterless `T | node : List T → T`, the shape of `recMap_breaks`, is accepted and comes back
exactly (the kernel restores constructor types with the empty recursor-name map).

Run: `lake env lean tests/InductiveNestedDiff.lean`.
-/
import Lean
import Formalization
open Lean
open Formalization.Kernel.InductiveNested

set_option maxHeartbeats 0

abbrev KE := Formalization.Kernel.Expr.Expr
abbrev KL := Formalization.Kernel.Level.Level

/-! ## Conversion to the mirror -/

def nameToList : Name → List String
  | .anonymous => []
  | .str p s => nameToList p ++ [s]
  | .num p n => nameToList p ++ [toString n]

def toKL (ps : List Name) : Lean.Level → KL
  | .zero => .zero
  | .succ l => .succ (toKL ps l)
  | .max a b => .max (toKL ps a) (toKL ps b)
  | .imax a b => .imax (toKL ps a) (toKL ps b)
  | .param n => .param (ps.idxOf n)
  | .mvar _ => .zero

def toKE (ps : List Name) : Lean.Expr → KE
  | .bvar i => .bvar i
  | .fvar _ => .fvar 999999
  | .mvar _ => .sort .zero
  | .sort l => .sort (toKL ps l)
  | .const n ls => .const (nameToList n) (ls.map (toKL ps))
  | .app f a => .app (toKE ps f) (toKE ps a)
  | .lam _ t b _ => .lam (toKE ps t) (toKE ps b)
  | .forallE _ t b _ => .pi (toKE ps t) (toKE ps b)
  | .letE _ t v b _ => .letE (toKE ps t) (toKE ps v) (toKE ps b)
  | .lit (.natVal v) => .lit v
  | .lit (.strVal _) => .lit 0
  | .mdata _ e => .mdata (toKE ps e)
  | .proj s i e => .proj (nameToList s) i (toKE ps e)

/-! ## The table the elimination loop ends with, for these constructors -/

/-- Top down, like `replace`: record the key of every nested occurrence not yet in the table, and
do not descend into it. -/
partial def collect (ctx : NestedCtx) (As : List Nat) (tbl : Array (KE × List String)) (e : KE) :
    Array (KE × List String) :=
  match isNestedApp ctx e with
  | .ok (some np) =>
    let key := replaceParams ctx As (Formalization.Kernel.Expr.Expr.mkAppN (Formalization.Kernel.Expr.Expr.getAppFn e) ((Formalization.Kernel.Expr.Expr.getAppArgs e).take np))
    if tbl.any (fun p => exprEq p.1 key) then tbl
    else
      let I : List String := match Formalization.Kernel.Expr.Expr.getAppFn e with | .const n _ => n | _ => []
      tbl.push (key, ["_nested"] ++ I.dropLast ++ [I.getLastD "" ++ "_" ++ toString (tbl.size + 1)])
  | _ =>
    match e with
    | .app f a => collect ctx As (collect ctx As tbl f) a
    | .lam t b | .pi t b => collect ctx As (collect ctx As tbl t) b
    | .letE t v b => collect ctx As (collect ctx As (collect ctx As tbl t) v) b
    | .mdata x | .proj _ _ x => collect ctx As tbl x
    | _ => tbl

def rcOf (tbl : List (KE × List String)) : RestoreCtx where
  aux2nested n := (tbl.find? (fun p => p.2 == n)).map (·.1)
  auxCtor _ := none
  recMap _ := none

/-- The mirror's round trip on one constructor type: `(eliminated, restored)`. -/
def roundTrip (envNP : List String → Option Nat) (newTypes : List (List String)) (np : Nat)
    (c : KE) (skipReplaceParams reverseRestore : Bool := false) : Option (KE × KE) :=
  let params := (List.range np).map (· + 1000)
  let As := (List.range np).map (· + 2000)
  let As' := (List.range np).map (· + 3000)
  let ctx0 : NestedCtx := ⟨envNP, newTypes, if skipReplaceParams then As else params, [], []⟩
  match openBinders false As c with
  | .error _ => none
  | .ok (_, body) =>
    let tbl := (collect ctx0 As #[] body).toList
    let ctx := { ctx0 with table := tbl }
    match eliminateCtor ctx As c with
    | .error _ => none
    | .ok c' =>
      let rparams := if reverseRestore then params.reverse else params
      let rc := rcOf (tbl.map fun p => (p.1, p.2))
      match restoreNested rparams rc As' c' with
      | .ok c'' => some (c', c'')
      | .error _ => none

/-! ## Declarations -/

/-- Field shapes, given the parameters (as bound variables at the current depth) and `T αs`. -/
inductive FS | param | self | nat | list | option | prodL | listList | prodR | arrayOpt | fn | listParam
  deriving Repr, BEq, Inhabited

def allFS : List FS := [.param, .self, .nat, .list, .option, .prodL, .listList, .prodR, .arrayOpt, .fn, .listParam]

def needsParam : FS → Bool
  | .param | .prodL | .listParam => true
  | _ => false

def nestedFS : FS → Bool
  | .list | .option | .prodL | .listList | .prodR | .arrayOpt | .fn => true
  | _ => false

def c0 (n : Name) : Lean.Expr := .const n []
def c1 (n : Name) : Lean.Expr := .const n [.zero]
def c2 (n : Name) : Lean.Expr := .const n [.zero, .zero]
def natE : Lean.Expr := .const ``Nat []

/-- The field's type at depth `d` (binders above it: `np` parameters, then earlier fields). -/
def fieldType (T : Name) (np d : Nat) : FS → Lean.Expr :=
  fun s =>
    let ps : List Lean.Expr := (List.range np).map fun i => .bvar (d - 1 - i)
    let self := mkAppN (c0 T) ps.toArray
    let p0 := ps.headD natE
    match s with
    | .param => p0
    | .self => self
    | .nat => natE
    | .list => .app (c1 ``List) self
    | .option => .app (c1 ``Option) self
    | .prodL => mkAppN (c2 ``Prod) #[p0, self]
    | .listList => .app (c1 ``List) (.app (c1 ``List) self)
    | .prodR => mkAppN (c2 ``Prod) #[self, .app (c1 ``List) self]
    | .arrayOpt => .app (c1 ``Array) (.app (c1 ``Option) self)
    | .fn => .forallE `n natE (.app (c1 ``List) (mkAppN (c0 T) ((List.range np).map fun i => .bvar (d - i)).toArray)) .default
    | .listParam => .app (c1 ``List) p0

def ctorType (T : Name) (np : Nat) (fs : List FS) : Lean.Expr := Id.run do
  let d := np + fs.length
  let mut e : Lean.Expr := mkAppN (c0 T) ((List.range np).map fun i => .bvar (d - 1 - i)).toArray
  for j in (List.range fs.length).reverse do
    e := .forallE (Name.mkSimple s!"f{j}") (fieldType T np (np + j) fs[j]!) e .default
  for _ in [0:np] do
    e := .forallE `α (.sort (.succ .zero)) e .default
  return e

def typeOf (np : Nat) : Lean.Expr := Id.run do
  let mut e : Lean.Expr := .sort (.succ .zero)
  for _ in [0:np] do
    e := .forallE `α (.sort (.succ .zero)) e .default
  return e

def fieldLists (np : Nat) : List (List FS) :=
  let pool := allFS.filter fun s => np > 0 || !needsParam s
  [[]] ++ pool.map (fun a => [a]) ++ pool.flatMap (fun a => pool.map fun b => [a, b])

def envNP (env : Kernel.Environment) (n : List String) : Option Nat :=
  let nm := n.foldl Name.str .anonymous
  match env.find? nm with
  | some (.inductInfo v) => some v.numParams
  | _ => none

def run : CoreM Unit := do
  let env0 := (← getEnv).toKernelEnv
  let mut n := 0
  let mut accepted := 0
  let mut ctors := 0
  let mut nestedCtors := 0
  let mut kernelBad := 0
  let mut mirrorBad := 0
  let mut notRewritten := 0
  let mut hypBad := 0
  let mut revCaught := 0
  let mut skipCaught := 0
  for np in [0, 1, 2] do
    let fl := fieldLists np
    let shapes : List (List (List FS)) :=
      fl.map (fun a => [a]) ++ (fl.filter (·.length ≤ 1)).flatMap (fun a => (fl.filter (·.length == 2)).map fun b => [a, b])
    for cs in shapes do
      n := n + 1
      let T := Name.mkSimple s!"ND{n}"
      let ctorList : List Constructor := cs.mapIdx fun i fs => { name := T ++ Name.mkSimple s!"c{i}", type := ctorType T np fs }
      let decl := Declaration.inductDecl [] np [{ name := T, type := typeOf np, ctors := ctorList }] false
      match env0.addDecl {} decl with
      | .error _ => pure ()
      | .ok env =>
        accepted := accepted + 1
        for (ct, fs) in ctorList.zip cs do
          ctors := ctors + 1
          let isNested := fs.any nestedFS
          if isNested then nestedCtors := nestedCtors + 1
          -- the kernel's round trip
          match env.find? ct.name with
          | some ci =>
            if ci.type != ct.type then
              kernelBad := kernelBad + 1
              if kernelBad ≤ 5 then IO.println s!"kernel stored a different type for {ct.name}"
          | none => kernelBad := kernelBad + 1
          -- the mirror's
          let c := toKE [] ct.type
          let newTypes := [nameToList T]
          if Formalization.Kernel.Expr.Expr.anyFVar (fun _ => true) c ||
              Formalization.Kernel.Expr.Expr.hasLooseBVars c ||
              Formalization.Kernel.Expr.Expr.anyName (fun m => Formalization.Kernel.NestedGuard.nestedPrefix.isPrefixOf m) c then
            hypBad := hypBad + 1
          match roundTrip (envNP env0) newTypes np c with
          | some (c', c'') =>
            if !exprEq c'' c then
              mirrorBad := mirrorBad + 1
              if mirrorBad ≤ 5 then IO.println s!"mirror round trip differs on {ct.name}: {repr fs}"
            if isNested && exprEq c' c then notRewritten := notRewritten + 1
            if !isNested && !exprEq c' c then notRewritten := notRewritten + 1
          | none =>
            mirrorBad := mirrorBad + 1
            if mirrorBad ≤ 5 then IO.println s!"mirror threw on {ct.name}: {repr fs}"
          match roundTrip (envNP env0) newTypes np c (reverseRestore := true) with
          | some (_, c'') => if !exprEq c'' c then revCaught := revCaught + 1
          | none => revCaught := revCaught + 1
          match roundTrip (envNP env0) newTypes np c (skipReplaceParams := true) with
          | some (_, c'') => if !exprEq c'' c then skipCaught := skipCaught + 1
          | none => skipCaught := skipCaught + 1
  IO.println s!"declarations {n}, accepted {accepted}, constructors {ctors}, with a nested occurrence {nestedCtors}"
  IO.println s!"hypothesis failures {hypBad}, elimination did not rewrite as expected {notRewritten}"
  IO.println s!"wrong mirrors caught: parameters reversed {revCaught}, replace_params skipped {skipCaught}"
  IO.println s!"kernel round-trip failures {kernelBad}, nested round-trip disagreements {mirrorBad}"

def verdict : Except Kernel.Exception Kernel.Environment → String
  | .ok _ => "accepted"
  | .error (.other m) => "rejected: " ++ m
  | .error _ => "rejected"

def probes : CoreM Unit := do
  let env0 := (← getEnv).toKernelEnv
  -- loose bound variable after a nested field: Π (α : Type) (x : List (P α)), #5
  let P := `NDProbeLoose
  let loose : Lean.Expr := .forallE `α (.sort 1) (.forallE `x (.app (c1 ``List) (.app (c0 P) (.bvar 0))) (.bvar 5) .default) .default
  let d1 := Declaration.inductDecl [] 1 [{ name := P, type := typeOf 1, ctors := [{ name := P ++ `mk, type := loose }] }] false
  IO.println s!"probe loose bound variable in a nested constructor type: {verdict (env0.addDecl {} d1)}"
  let lr := roundTrip (envNP env0) [nameToList P] 1 (toKE [] loose)
  IO.println s!"mirror round trip on it gives the input back: {match lr with | some (_, c'') => exprEq c'' (toKE [] loose) | none => false}"
  -- no parameters, no indices: the occurrence becomes a bare auxiliary constant
  let Q := `NDProbeNode
  let node : Lean.Expr := .forallE `x (.app (c1 ``List) (c0 Q)) (c0 Q) .default
  let d2 := Declaration.inductDecl [] 0 [{ name := Q, type := .sort 1, ctors := [{ name := Q ++ `node, type := node }] }] false
  match env0.addDecl {} d2 with
  | .ok env =>
    let same := match env.find? (Q ++ `node) with | some ci => ci.type == node | none => false
    IO.println s!"probe parameterless List-nested node: accepted, constructor type unchanged {same}"
  | .error _ => IO.println "probe parameterless List-nested node: rejected"

#eval run
#eval probes
