/-
Differential test: the `check_no_nested_aux` mirror (Formalization/Kernel/NestedGuard.lean) against
the compiled kernel. The guard runs first in `environment::add_inductive` (inductive.cpp:1236-1247,
after only `check_no_metavar_no_fvar`, which these terms pass), so for every declaration the kernel
either throws "uses the reserved prefix" or gets past the guard, and the error message says which.

For a random term `e` (constants and projection structures drawn from a pool of names near the
reserved prefix, plus every other term former), add one of
* `inductive T_i : e → Type` with no constructors (the guard on the type), or
* `inductive T_i : Type | mk : e → T_i` (the guard on a constructor type),
straight to the kernel, and compare "rejected for the reserved prefix" with `!checkNoNestedAux e`.
Most declarations the guard passes fail later (ill-typed `e`); only the guard's verdict is compared.

Two wrong guards (constants only; `_nested` as a string prefix) are run against the same verdicts
to show the test can tell them apart. Probes then ask what the guard does not cover: declaring a
type, or a constructor, whose own name is under `_nested`, and a mutual block that declares the
very name its own nested occurrence will be given (`_nested.List_1`), with a control.

Run: `lake env lean tests/NestedGuardDiff.lean`.
-/
import Lean
import Formalization
open Lean Meta
open Formalization.Kernel.NestedGuard (checkNoNestedAux)

set_option Elab.async false

abbrev KE := Formalization.Kernel.Expr.Expr
abbrev KL := Formalization.Kernel.Level.Level

def toName (n : List String) : Name := n.foldl Name.str .anonymous

def toLevel : KL → Lean.Level
  | .succ l => .succ (toLevel l)
  | _ => .zero

def toLean : KE → Lean.Expr
  | .bvar i => .bvar i
  | .fvar _ => .sort .zero
  | .sort l => .sort (toLevel l)
  | .const n _ => .const (toName n) []
  | .app f a => .app (toLean f) (toLean a)
  | .lam t b => .lam `x (toLean t) (toLean b) .default
  | .pi t b => .forallE `x (toLean t) (toLean b) .default
  | .letE t v b => .letE `x (toLean t) (toLean v) (toLean b) false
  | .lit v => .lit (.natVal v)
  | .mdata e => .mdata {} (toLean e)
  | .proj s i e => .proj (toName s) i (toLean e)

/-- Names at and around the reserved prefix. Only the first three are reserved. -/
def pool : Array (List String) :=
  #[["_nested"], ["_nested", "List_1"], ["_nested", "Foo", "bar"], ["_nestedX"], ["Foo", "_nested"],
    ["_nested_fresh", "x"], ["Nat"], ["List"], ["X_nested"], ["_Nested"], ["nested", "List_1"]]

def next (s : Nat) : Nat := (s * 6364136223846793005 + 1442695040888963407) % 2^64

def pick (s : Nat) : List String := pool[s / 11 % pool.size]!

/-- Random terms, every former represented; names weighted toward the pool. -/
def genExpr : Nat → Nat → KE × Nat
  | 0, s =>
    let s := next s
    match s % 4 with
    | 0 => (.const (pick s) [], s)
    | 1 => (.bvar (s / 7 % 3), s)
    | 2 => (.sort (.succ .zero), s)
    | _ => (.lit (s / 7 % 5), s)
  | d + 1, s =>
    let s := next s
    match s % 9 with
    | 0 => (.const (pick s) [], s)
    | 1 => let (a, s) := genExpr d s; let (b, s) := genExpr d s; (.app a b, s)
    | 2 => let (a, s) := genExpr d s; let (b, s) := genExpr d s; (.lam a b, s)
    | 3 => let (a, s) := genExpr d s; let (b, s) := genExpr d s; (.pi a b, s)
    | 4 => let (a, s) := genExpr d s; let (b, s) := genExpr d s; let (c, s) := genExpr d s; (.letE a b c, s)
    | 5 => let (a, s) := genExpr d s; (.mdata a, s)
    | 6 | 7 => let (a, s) := genExpr d s; (.proj (pick s) (s / 5 % 2) a, s)
    | _ => (.sort .zero, s)

/-- `some msg` if the kernel rejected the declaration, `none` if it was added. -/
def tryAdd (d : Declaration) : MetaM (Option String) := do
  try addDecl d; pure none
  catch ex => pure (some (← ex.toMessageData.toString))

def reservedMsg (m : Option String) : Bool :=
  match m with
  | some s => (s.splitOn "reserved prefix").length > 1
  | none => false

def onType (i : Nat) (e : KE) : Declaration :=
  let T := Name.mkSimple s!"NGT{i}"
  .inductDecl [] 0 [{ name := T, type := .forallE `x (toLean e) (.sort (.succ .zero)) .default, ctors := [] }] false

def onCtor (i : Nat) (e : KE) : Declaration :=
  let T := Name.mkSimple s!"NGC{i}"
  .inductDecl [] 0 [{ name := T, type := .sort (.succ .zero), ctors := [{ name := T ++ `mk, type := .forallE `x (toLean e) (.const T []) .default }] }] false

/-- Hand-picked: the #14616 shape, its projection variant, and near misses. -/
def fixed : List KE :=
  [.app (.const ["_nested", "List_1"] []) (.sort .zero),
   .proj ["_nested", "List_1"] 0 (.bvar 0),
   .const ["_nested"] [],
   .const ["_nestedX"] [], .const ["Foo", "_nested"] [], .const ["_nested_fresh", "x"] [],
   .mdata (.lam (.sort .zero) (.const ["_nested", "Foo", "bar"] [])),
   .letE (.sort .zero) (.lit 3) (.proj ["Foo", "_nested"] 1 (.bvar 0))]

/-- Two deliberately wrong guards, to show the test can tell: constants only (no projection
clause), and the reserved prefix read as a string prefix of the first component. -/
def mutConstOnly (e : KE) : Bool := !Formalization.Kernel.Expr.Expr.anyConst Formalization.Kernel.NestedGuard.reserved e
def mutString (e : KE) : Bool :=
  !Formalization.Kernel.Expr.Expr.anyName (fun n => match n with | c :: _ => c.startsWith "_nested" | [] => false) e

def runDiff : MetaM Unit := do
  let mut s := 14616
  let mut cases : Array KE := fixed.toArray
  for _ in [0:1200] do
    let (e, s') := genExpr 3 s
    s := s'
    cases := cases.push e
  let mut rejected := 0
  let mut bad := 0
  let mut n := 0
  let mut caught1 := 0
  let mut caught2 := 0
  for i in [0:cases.size] do
    let e := cases[i]!
    for (place, d) in [("type", onType i e), ("constructor", onCtor i e)] do
      n := n + 1
      let k := reservedMsg (← tryAdd d)
      if k then rejected := rejected + 1
      if k != !mutConstOnly e then caught1 := caught1 + 1
      if k != !mutString e then caught2 := caught2 + 1
      if k != !checkNoNestedAux e then
        bad := bad + 1
        if bad ≤ 10 then
          IO.println s!"disagree ({place}) on {toLean e}: kernel reserved-prefix rejection {k}, mirror accepts {checkNoNestedAux e}"
  IO.println s!"wrong guards caught: constants only {caught1}, string prefix {caught2}"
  IO.println s!"declarations {n}, kernel reserved-prefix rejections {rejected}, guard disagreements {bad}"

def verdict : Option String → String
  | none => "accepted"
  | some m => "rejected: " ++ m

/-- What the guard does not read: the declared names themselves. -/
def probes : MetaM Unit := do
  let r1 ← tryAdd (.inductDecl [] 0 [{ name := `_nested.Probe1, type := .sort (.succ .zero), ctors := [] }] false)
  IO.println s!"probe type named _nested.Probe1: {verdict r1}"
  let r2 ← tryAdd (.inductDecl [] 0 [{ name := `NGProbe2, type := .sort (.succ .zero), ctors := [{ name := `_nested.Probe2, type := .const `NGProbe2 [] }] }] false)
  IO.println s!"probe constructor named _nested.Probe2: {verdict r2}"
  let r3 ← tryAdd (.inductDecl [] 0 [{ name := `NGProbe3, type := .sort (.succ .zero), ctors := [{ name := `NGProbe3.mk, type := .forallE `x (.const `_nested.Probe1 []) (.const `NGProbe3 []) .default }] }] false)
  IO.println s!"probe referencing the declared _nested.Probe1: {verdict r3}"

/-- A mutual block declaring a type named like the auxiliary type its own nested occurrence will
get: `_nested.List_1` (no constructors, so nothing mentions it) beside
`NGTree | node : List NGTree → NGTree`. `mk_unique_name` checks only the environment. -/
def probeMutual : MetaM Unit := do
  let tree : Lean.Expr := .const `NGTree []
  let r ← tryAdd (.inductDecl [] 0
    [{ name := `_nested.List_1, type := .sort (.succ .zero), ctors := [] },
     { name := `NGTree, type := .sort (.succ .zero), ctors :=
        [{ name := `NGTree.node, type := .forallE `x (.app (.const `List [.zero]) tree) tree .default }] }] false)
  IO.println s!"probe mutual _nested.List_1 beside a nested occurrence of List: {verdict r}"
  let tree2 : Lean.Expr := .const `NGTree2 []
  let c ← tryAdd (.inductDecl [] 0
    [{ name := `NGOther, type := .sort (.succ .zero), ctors := [] },
     { name := `NGTree2, type := .sort (.succ .zero), ctors :=
        [{ name := `NGTree2.node, type := .forallE `x (.app (.const `List [.zero]) tree2) tree2 .default }] }] false)
  IO.println s!"control, same block with the first type named NGOther: {verdict c}"

#eval runDiff
#eval probes
#eval probeMutual
