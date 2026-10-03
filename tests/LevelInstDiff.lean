/-
Differential test: the `instantiate` mirror (Formalization/Kernel/LevelInst.lean) against the
compiled kernel. For a random level L over u0, u1, u2, add `axiom C.{u0,u1,u2} : Sort L`, pick
random levels A0, A1, A2 over u3, u4, and ask the kernel to infer the type of `C.{A0,A1,A2}`
(`Kernel.check`, which runs `infer_constant`, then `instantiate_type_lparams`, then
`instantiate` on the level). The kernel's answer `Sort X` is compared structurally with
`Sort (instantiateK [0,1,2] [A0,A1,A2] L)`, and X is checked to evaluate as the substitution
lemma says on random assignments.

Two wrong mirrors measure what the test can see: plain substitution with no smart constructors,
and the oracle mirror with `has_param` always true and pointer equality always false (every node
rebuilt with `mk_max`/`mk_imax`). Run: `lake env lean tests/LevelInstDiff.lean`.
-/
import Lean
import Formalization
open Lean Meta
open Formalization.Kernel.Level (eval)
open Formalization.Kernel.LevelInst (instantiateK instantiate substAssign)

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

/-- Random levels over parameters `base .. base + k - 1`, weighted toward `max` and `imax`. -/
def genLevel (base k : Nat) : Nat → Nat → KL × Nat
  | 0, s => let s := next s; (if s % 3 == 0 then .zero else .param (base + s / 7 % k), s)
  | d + 1, s =>
    let s := next s
    match s % 8 with
    | 0 => (.zero, s)
    | 1 => (.param (base + s / 7 % k), s)
    | 2 => let (a, s) := genLevel base k d s; (.succ a, s)
    | 3 | 4 | 5 => let (a, s) := genLevel base k d s; let (b, s) := genLevel base k d s; (.max a b, s)
    | _ => let (a, s) := genLevel base k d s; let (b, s) := genLevel base k d s; (.imax a b, s)

/-- Substitution with no smart constructors (wrong on purpose). -/
def naive (ls : List KL) : KL → KL
  | .zero => .zero
  | .succ a => .succ (naive ls a)
  | .max a b => .max (naive ls a) (naive ls b)
  | .imax a b => .imax (naive ls a) (naive ls b)
  | .param n => (ls[n]?).getD (.param n)

def us : List Name := [`u0, `u1, `u2]
def ps : List Nat := [0, 1, 2]

/-- Hand-picked cases: smart constructors firing (`max u u`, `imax _ 0`, `imax _ 1`), a
parameter-free unsimplified level kept by the `has_param` shortcut, an untouched branch. -/
def fixed : List (KL × List KL) :=
  let one : KL := .succ .zero
  let two : KL := .succ one
  let v : KL := .param 3
  [(.max (.param 0) (.param 1), [v, v, v]),
   (.imax (.param 0) (.param 1), [v, .zero, v]),
   (.imax (.param 0) (.param 1), [v, one, v]),
   (.max (.max one two) (.param 0), [v, v, v]),
   (.max (.max one two) (.param 0), [.zero, v, v]),
   (.max (.max (.param 1) (.param 1)) (.param 0), [v, .param 4, v]),
   (.imax (.param 2) (.max (.param 0) .zero), [.succ v, v, .zero]),
   (.succ (.max (.param 0) (.param 0)), [one, one, one])]

def runDiff : MetaM Unit := do
  let mut s := 9091
  let mut cases : Array (KL × List KL) := fixed.toArray
  for _ in [0:1500] do
    let (L, s1) := genLevel 0 3 4 s
    let (a0, s2) := genLevel 3 2 2 s1
    let (a1, s3) := genLevel 3 2 2 s2
    let (a2, s4) := genLevel 3 2 2 s3
    s := s4
    cases := cases.push (L, [a0, a1, a2])
  let mut bad := 0
  let mut semBad := 0
  let mut naiveCaught := 0
  let mut rebuildCaught := 0
  let mut changed := 0
  for i in [0:cases.size] do
    let (L, ls) := cases[i]!
    let c := Name.mkSimple s!"InstC{i}"
    addDecl (.axiomDecl { name := c, levelParams := us, type := mkSort (toLean L), isUnsafe := false })
    let e := mkConst c (ls.map toLean)
    let ty ← match Kernel.check (← getEnv) {} e with
      | .ok ty => pure ty
      | .error _ => throwError "kernel rejected {e}"
    let .sort X := ty | throwError "not a sort: {ty}"
    let mirror := instantiateK ps ls L
    if X != toLean mirror then
      bad := bad + 1
      if bad ≤ 10 then
        IO.println s!"disagree on {toLean L} with {ls.map toLean}: kernel {X}, mirror {toLean mirror}"
    if X != toLean L then changed := changed + 1
    if X != toLean (naive ls L) then naiveCaught := naiveCaught + 1
    if X != toLean (instantiate (fun _ => true) (fun _ _ => false) ps ls L) then
      rebuildCaught := rebuildCaught + 1
    -- The substitution lemma, on the kernel's own answer.
    match ofLean X with
    | none => semBad := semBad + 1
    | some kx =>
      for j in [0:4] do
        let σ : Nat → Nat := fun n => (n * 7 + j * 3 + i) % 4
        if eval σ kx != eval (substAssign σ ps ls) L then semBad := semBad + 1
  IO.println s!"instances {cases.size}, changed by instantiation {changed}, wrong mirrors caught: naive {naiveCaught}, always-rebuild {rebuildCaught}"
  IO.println s!"semantic failures {semBad}, instantiate disagreements {bad}"

#eval runDiff
