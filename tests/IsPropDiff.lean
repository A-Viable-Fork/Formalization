/-
Differential test: the `is_prop` mirror (Formalization/Kernel/IsProp.lean) against the compiled
kernel. For a random level L over u0, u1, u2 and three shapes of a type P whose type is `Sort L`
only up to reduction:

* `sort`:  `axiom P : Sort L` (the type of P is a sort);
* `beta`:  `axiom P : (fun (_ : Nat) => Sort L) 0` (a redex; `ensure_sort` needs `whnf`);
* `delta`: `def S : Sort (L+1) := Sort L` and `axiom P : S` (`whnf` unfolds S),

add `axiom p : P` and `axiom q : P`, then ask the kernel two questions that turn on `is_prop(P)`:
`add_theorem` of `theorem t : P := p` (environment.cpp, `is_prop(type)`) and `Kernel.isDefEq p q`
(proof irrelevance, `is_def_eq_proof_irrel`). A `def d : P := p` is added as a control: it does not
go through `is_prop` and must always be accepted.

The mirror `isProp` runs on an oracle built from the kernel itself (`Kernel.check` for inference,
`Kernel.whnf`, and the `Sort` test), so this tests the body of `is_prop` and `ensure_sort` given
real oracles. The two 2026 bug shapes (`isPropSyntactic`, `isPropNoSort`) run on the same oracle
to show the test can see them. Run: `lake env lean tests/IsPropDiff.lean`.
-/
import Lean
import Formalization
open Lean Meta
open Formalization.Kernel.Level (normalizesToZero)
open Formalization.Kernel.IsProp (Oracle isProp isPropSyntactic isPropNoSort)

set_option Elab.async false

abbrev KL := Formalization.Kernel.Level.Level

def toLean : KL → Lean.Level
  | .zero => .zero
  | .succ l => .succ (toLean l)
  | .max a b => .max (toLean a) (toLean b)
  | .imax a b => .imax (toLean a) (toLean b)
  | .param n => .param (Name.mkSimple s!"u{n}")

def ofLean : Lean.Level → Option KL
  | .zero => some .zero
  | .succ l => (ofLean l).map .succ
  | .max a b => do pure (.max (← ofLean a) (← ofLean b))
  | .imax a b => do pure (.imax (← ofLean a) (← ofLean b))
  | .param n => match n with
    | .str .anonymous s => if s.startsWith "u" then (s.drop 1).toNat?.map .param else none
    | _ => none
  | .mvar _ => none

def next (s : Nat) : Nat := (s * 6364136223846793005 + 1442695040888963407) % 2^64

def genLevel : Nat → Nat → KL × Nat
  | 0, s => let s := next s; (if s % 2 == 0 then .zero else .param (s / 7 % 3), s)
  | d + 1, s =>
    let s := next s
    match s % 7 with
    | 0 => (.zero, s)
    | 1 => (.param (s / 7 % 3), s)
    | 2 => let (a, s) := genLevel d s; (.succ a, s)
    | 3 | 4 => let (a, s) := genLevel d s; let (b, s) := genLevel d s; (.max a b, s)
    | _ => let (a, s) := genLevel d s; let (b, s) := genLevel d s; (.imax a b, s)

def us : List Name := [`u0, `u1, `u2]
def lvls : List Lean.Level := us.map Lean.Level.param

/-- The kernel as the oracle of the mirror. -/
def kernelOracle (env : Environment) : Oracle Expr where
  infer e := match Kernel.check env {} e with | .ok t => some t | .error _ => none
  whnf e := match Kernel.whnf env {} e with | .ok t => some t | .error _ => none
  sortLevel e := match e with | .sort l => ofLean l | _ => none

def shapes : List String := ["sort", "beta", "delta"]

/-- Declares P of the given shape over level L; returns P. -/
def declP (i : Nat) (shape : String) (L : KL) : MetaM Expr := do
  let P := Name.mkSimple s!"IPP{i}{shape}"
  let s := mkSort (toLean L)
  let ty ← match shape with
    | "sort" => pure s
    | "beta" => pure (mkApp (mkLambda `x .default (mkConst ``Nat) s) (mkNatLit 0))
    | _ =>
      let S := Name.mkSimple s!"IPS{i}"
      addDecl <| .defnDecl
        { name := S, levelParams := us, type := mkSort (.succ (toLean L)), value := s
          hints := .abbrev, safety := .safe }
      pure (mkConst S lvls)
  addDecl (.axiomDecl { name := P, levelParams := us, type := ty, isUnsafe := false })
  pure (mkConst P lvls)

def fixed : List KL :=
  let one : KL := .succ .zero
  let u : KL := .param 0
  [.zero, one, u, .imax one .zero, .imax u .zero, .imax .zero u, .max .zero (.imax u .zero),
   .max u .zero, .imax (.max u one) (.max .zero .zero), .max (.imax u .zero) (.imax one .zero)]

def runDiff : MetaM Unit := do
  let mut s := 1717
  let mut cases : Array KL := fixed.toArray
  for _ in [0:500] do
    let (L, s') := genLevel 4 s
    s := s'
    cases := cases.push L
  let mut n := 0
  let mut thmYes := 0
  let mut bad := 0
  let mut ctrlBad := 0
  let mut synCaught := 0
  let mut noSortCaught := 0
  for i in [0:cases.size] do
    let L := cases[i]!
    for shape in shapes do
      n := n + 1
      let P ← declP i shape L
      let p := Name.mkSimple s!"IPp{i}{shape}"
      let q := Name.mkSimple s!"IPq{i}{shape}"
      addDecl (.axiomDecl { name := p, levelParams := us, type := P, isUnsafe := false })
      addDecl (.axiomDecl { name := q, levelParams := us, type := P, isUnsafe := false })
      -- Control: a definition does not go through is_prop.
      try
        addDecl <| .defnDecl
          { name := Name.mkSimple s!"IPd{i}{shape}", levelParams := us, type := P
            value := mkConst p lvls, hints := .opaque, safety := .safe }
      catch _ => ctrlBad := ctrlBad + 1
      let kThm ← try
          addDecl <| .thmDecl
            { name := Name.mkSimple s!"IPt{i}{shape}", levelParams := us, type := P
              value := mkConst p lvls }
          pure true
        catch _ => pure false
      let kIrr := Kernel.isDefEqGuarded (← getEnv) {} (mkConst p lvls) (mkConst q lvls)
      let O := kernelOracle (← getEnv)
      -- is_prop(P): P's type, through ensure_sort.
      let m := isProp O P
      if kThm then thmYes := thmYes + 1
      if m != some kThm || kIrr != kThm || kThm != normalizesToZero L then
        bad := bad + 1
        if bad ≤ 10 then
          IO.println s!"disagree on {toLean L} ({shape}): theorem {kThm}, proof irrelevance {kIrr}, mirror {m}, normalizes_to_zero {normalizesToZero L}"
      if isPropSyntactic O P != some kThm then synCaught := synCaught + 1
      if isPropNoSort O P != some kThm then noSortCaught := noSortCaught + 1
  IO.println s!"types {n} ({cases.size} levels x 3 shapes), kernel Prop {thmYes}, def control failures {ctrlBad}"
  IO.println s!"bug shapes caught: syntactic zero (#14613) {synCaught}, no ensure_sort (#14807) {noSortCaught}"
  IO.println s!"is_prop disagreements {bad}"

#eval runDiff
