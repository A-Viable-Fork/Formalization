/-
The proposed `normalize` patch (reports/normalize/normalize-compiled.patch), compiled: does the
real kernel built with it agree with the Lean mirror `normalizePatched`?
Report: reports/2026-10-03-patch-compiled.md.

Run against any `lean` binary with `tests/level-patched-kernel.sh <lean>`, which needs the
repository built (`lake build Formalization Blueprint`) and sets `LEAN_PATH` to its oleans. The
binary is whatever kernel is to be judged: the pinned toolchain's, or one built from source at
470d5ce with or without the patch. Nothing here asserts which kernel it is: it prints the kernel's
answer on every pair next to both mirrors' predictions, and the count of disagreements with each.
On the pinned kernel `pin disagreements` is 0; on a correctly patched kernel `patched
disagreements` is 0.

Pairs go to the kernel as `fun (f : Sort l2 → Prop) (X : Sort l1) => f X`, which type-checks iff
`is_def_eq(Sort l1, Sort l2)`, which is `is_equivalent(l1, l2)` (type_checker.cpp).

Sections:
1. Gap probe: `Sort (imax u 3)` against `Sort (max u 3)` (tests/LevelEquivGap.lean), both ways.
2. Class probes P1 to P5 (closed by the patch) and R1 to R6 (the second gap, not closed), from
   tests/LevelNormalizeComplete.lean.
3. Differential: equal pairs sampled from every semantic class of the levels over two parameters
   up to size 6 and over three parameters up to size 5; every level over two parameters up to
   size 5 against its patched and its pinned normal form; and random pairs, mostly unequal (soundness control).
-/
import Lean
import Std.Data.HashMap
import Formalization
import Blueprint.Kernel.LevelNormalizeComplete
open Lean Meta

set_option Elab.async false
set_option maxRecDepth 4000

open Formalization.Kernel.LevelGeq
open Formalization.Kernel.Level (eval)
open Blueprint.Kernel.LevelNormalizeComplete (normalizePatched)

abbrev KL := Formalization.Kernel.Level.Level
deriving instance Hashable for Formalization.Kernel.Level.Level

def isort (xs : List KL) : List KL :=
  xs.foldr (fun x acc => ins x acc) []
where ins (x : KL) : List KL → List KL
  | [] => [x]
  | y :: ys => if normLt y x then y :: ins x ys else x :: y :: ys

def pinNF (l : KL) : KL := normalize isort l
def patNF (l : KL) : KL := normalizePatched isort l
def equivBy (nf : KL → KL) (a b : KL) : Bool := a == b || nf a == nf b

def succs : KL → Nat
  | .zero | .param _ => 0
  | .succ l => succs l + 1
  | .max a b | .imax a b => succs a + succs b

def valuesOn (vals : List Nat) (np : Nat) (l : KL) : List Nat := Id.run do
  let mut asgs : List (List Nat) := [[]]
  for _ in [0:np] do
    asgs := asgs.flatMap (fun a => vals.map (· :: a))
  return asgs.map (fun a => eval (fun i => a.getD i 0) l)

/-- The oracle of tests/LevelNormalizeComplete.lean: values on `{0, 1, B}^np`. -/
def fp (np B : Nat) (l : KL) : List Nat := valuesOn [0, 1, B] np l

def semEq (np : Nat) (a b : KL) : Bool :=
  let B := succs a + succs b + 2
  fp np B a == fp np B b

partial def toS : KL → String
  | .zero => "0"
  | .param i => s!"u{i}"
  | l@(.succ _) =>
    match toOffset l with
    | (.zero, k) => s!"{k}"
    | (b, k) => s!"{toS b}+{k}"
  | .max a b => s!"(max {toS a} {toS b})"
  | .imax a b => s!"(imax {toS a} {toS b})"

def enumAll (np maxN : Nat) : Array KL := Id.run do
  let mut t : Array (Array KL) := #[#[], #[.zero] ++ (List.range np).toArray.map .param]
  for n in [2:maxN+1] do
    let mut cur : Array KL := t[n-1]!.map .succ
    for i in [1:n-1] do
      for a in t[i]! do
        for b in t[n - 1 - i]! do
          cur := (cur.push (.max a b)).push (.imax a b)
    t := t.push cur
  return t.foldl (· ++ ·) #[]

def toLean : KL → Lean.Level
  | .zero => .zero
  | .succ l => .succ (toLean l)
  | .max a b => .max (toLean a) (toLean b)
  | .imax a b => .imax (toLean a) (toLean b)
  | .param n => .param (Name.mkSimple s!"u{n}")

/-- `fun (f : Sort dom → Prop) (X : Sort arg) => f X`, straight to the kernel. -/
def kernelEquiv (nm : Name) (arg dom : KL) : MetaM Bool := do
  let fTy := mkForall `_ .default (mkSort (toLean dom)) (mkSort .zero)
  let ty := mkForall `f .default fTy (mkForall `X .default (mkSort (toLean arg)) (mkSort .zero))
  let val := mkLambda `f .default fTy
    (mkLambda `X .default (mkSort (toLean arg)) (mkApp (.bvar 1) (.bvar 0)))
  try
    addDecl (.defnDecl (mkDefinitionValEx nm [`u0, `u1, `u2] ty val .opaque .safe [nm]))
    pure true
  catch _ => pure false

def u : KL := .param 0
def v : KL := .param 1
def w : KL := .param 2
def lit : Nat → KL
  | 0 => .zero
  | k + 1 => .succ (lit k)

def verdict (b : Bool) : String := if b then "accepted" else "rejected"

/-- Running counts: pairs sent, kernel accepted, disagreements with each mirror. -/
structure Tally where
  sent : Nat := 0
  acc : Nat := 0
  pinBad : Nat := 0
  patBad : Nat := 0
  unsound : Nat := 0

def Tally.add (t : Tally) (k pin pat sem : Bool) : Tally :=
  { sent := t.sent + 1, acc := t.acc + (if k then 1 else 0),
    pinBad := t.pinBad + (if k != pin then 1 else 0),
    patBad := t.patBad + (if k != pat then 1 else 0),
    unsound := t.unsound + (if k && !sem then 1 else 0) }

def Tally.show (t : Tally) : String :=
  s!"sent {t.sent}, kernel accepted {t.acc}, rejected {t.sent - t.acc}, pin disagreements {t.pinBad}, patched disagreements {t.patBad}, accepted unequal {t.unsound}"

def send (t : Tally) (nm : Name) (np : Nat) (a b : KL) (loud : Bool := false) : MetaM Tally := do
  let k ← kernelEquiv nm a b
  let pin := equivBy pinNF a b
  let pat := equivBy patNF a b
  let sem := semEq np a b
  if loud || (k != pat && k != pin) || (k && !sem) then
    IO.println s!"  {toS a} = {toS b}: equal {sem}, pin {pin}, patched {pat}, kernel {verdict k}"
  return t.add k pin pat sem

/-! ## 1. Gap probe -/

#eval show MetaM Unit from do
  let mut t : Tally := {}
  IO.println "gap probe (tests/LevelEquivGap.lean):"
  t ← send t `gap1 1 (.imax u (lit 3)) (.max u (lit 3)) true
  t ← send t `gap2 1 (.max u (lit 3)) (.imax u (lit 3)) true
  t ← send t `gapControl 1 (.max u (lit 3)) (.max (lit 3) u) true
  IO.println s!"gap probe: {t.show}"

/-! ## 2. Class probes -/

def probes : List (String × KL × KL) := [
  ("P1-unsorted", .imax u (lit 1), .max u (lit 1)),
  ("P1-gap-3", .imax u (lit 3), .max u (lit 3)),
  ("P2-unsubsumed", .imax (.succ u) (lit 1), .succ u),
  ("P3-unflattened", .imax u (.max v (lit 1)), .max u (.max v (lit 1))),
  ("P4-offset", .succ (.imax u (lit 1)), .succ (.max u (lit 1))),
  ("P5-offset-zero-branch", .succ (.imax (lit 1) (.max u v)), .succ (.max u v)),
  ("R1-guard-implied", .imax u (.max u v), .max u v),
  ("R2-first-arg-under-guard", .imax (.max u (lit 1)) u, u),
  ("R3-nested-guard", .imax u (.imax v w), .imax (.max u v) w),
  ("R4-cross-base-subsumption", .max v (.imax u v), .imax u v),
  ("R5-distributivity", .imax u (.max v w), .max (.imax u v) (.imax u w)),
  ("R6-piece-merge", .max (lit 1) (.imax (.succ u) u), .succ u)
]

#eval show MetaM Unit from do
  let mut t : Tally := {}
  let mut i := 0
  for (id, a, b) in probes do
    for (x, y, dir) in [(a, b, "->"), (b, a, "<-")] do
      i := i + 1
      let k ← kernelEquiv (Name.mkSimple s!"probe{i}") x y
      let pin := equivBy pinNF x y
      let pat := equivBy patNF x y
      let sem := semEq 3 x y
      t := t.add k pin pat sem
      IO.println s!"probe {id} {dir}: equal {sem}, pin {pin}, patched {pat}, kernel {verdict k}"
  let k1 ← kernelEquiv `control1 (.max u (lit 3)) (.max (lit 3) u)
  let k2 ← kernelEquiv `control2 (.imax u v) (.max u v)
  IO.println s!"control max u 3 = max 3 u: kernel {verdict k1}; control imax u v vs max u v (not equal): kernel {verdict k2}"
  IO.println s!"probes: {t.show}"

/-! ## 3. Differential -/

def equalPairs (np maxN perClass : Nat) (seed : Nat) : Array (KL × KL) := Id.run do
  let ls := enumAll np maxN
  let B := maxN + 2
  let mut classes : Std.HashMap (List Nat) (Array KL) := {}
  for l in ls do
    let f := fp np B l
    classes := classes.insert f ((classes.getD f #[]).push l)
  let mut out := #[]
  let mut s := seed
  for (_, c) in classes do
    if c.size < 2 then continue
    for _ in [0:perClass] do
      s := (s * 6364136223846793005 + 1442695040888963407) % 2^64
      out := out.push (c[s / 7 % c.size]!, c[s / 7919 % c.size]!)
  return out

#eval show MetaM Unit from do
  let mut n := 0
  let mut total : Tally := {}
  -- (a) equal pairs, sampled per semantic class
  for (np, maxN, per, seed) in [(2, 6, 12, 4242), (3, 5, 8, 977)] do
    let mut t : Tally := {}
    for (a, b) in equalPairs np maxN per seed do
      n := n + 1
      t ← send t (Name.mkSimple s!"eq{n}") np a b
    IO.println s!"equal pairs, {np} params, size ≤ {maxN}: {t.show}"
    total := { sent := total.sent + t.sent, acc := total.acc + t.acc, pinBad := total.pinBad + t.pinBad,
               patBad := total.patBad + t.patBad, unsound := total.unsound + t.unsound }
  -- (b) every level against its own normal forms
  let mut tb : Tally := {}
  for l in enumAll 2 5 do
    for nf in [patNF l, pinNF l] do
      if nf == l then continue
      n := n + 1
      tb ← send tb (Name.mkSimple s!"nf{n}") 2 l nf
  IO.println s!"level vs its normal forms, 2 params, size ≤ 5: {tb.show}"
  total := { sent := total.sent + tb.sent, acc := total.acc + tb.acc, pinBad := total.pinBad + tb.pinBad,
             patBad := total.patBad + tb.patBad, unsound := total.unsound + tb.unsound }
  -- (c) random pairs (mostly unequal: a soundness control)
  let mut tc : Tally := {}
  let ls := enumAll 2 5
  let mut s := 31337
  for _ in [0:600] do
    s := (s * 6364136223846793005 + 1442695040888963407) % 2^64
    let a := ls[s / 7 % ls.size]!
    let b := ls[s / 7919 % ls.size]!
    n := n + 1
    tc ← send tc (Name.mkSimple s!"rnd{n}") 2 a b
  IO.println s!"random pairs, 2 params, size ≤ 5: {tc.show}"
  total := { sent := total.sent + tc.sent, acc := total.acc + tc.acc, pinBad := total.pinBad + tc.pinBad,
             patBad := total.patBad + tc.patBad, unsound := total.unsound + tc.unsound }
  IO.println s!"differential total: {total.show}"
