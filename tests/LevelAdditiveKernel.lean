/-
The additive form of the #12747 patch (reports/normalize/normalize-additive.patch), checked against
its Lean mirror (Formalization/Kernel/LevelAdditive.lean) and against the pin.
Report: reports/2026-10-03-patch-additive.md.

Run against any `lean` binary with `tests/level-patched-kernel.sh <lean> tests/LevelAdditiveKernel.lean`
(needs `lake build Formalization`). Nothing here asserts which kernel it is: every kernel answer is
compared with three mirrors, the pin (`pin`), the first patch (`patched`) and the additive patch
(`additive`), and the disagreements with each are counted. On the pinned kernel `pin
disagreements` is 0; on a kernel built with the additive patch `additive disagreements` is 0.

Sections:
1. Mirrors only. `is_equivalent`: over every pair of levels in two parameters up to size 5, pairs
   the pin accepts and the additive patch rejects (0 by `isEquivalentAdd_of_pin`), and the gains.
   `normalizePatched (normalize l) = normalizePatched l`, the unproved fact that would make the
   additive `is_equivalent`'s middle disjunct redundant, on every level in two parameters up to
   size 7 and three up to size 6. `is_geq`: additive against pin over the 64,116 pairs of
   tests/LevelGeqPatched.lean (0 by `isGeqAdd_eq`).
2. Kernel, `is_equivalent`: the gap, P1 to P5 and R1 to R6 both ways, and the differential of
   tests/LevelPatchedKernel.lean (equal pairs per semantic class, every level against its normal
   forms, random pairs).
3. Kernel, `is_geq`: `inductive T (X : Sort F) : Sort R | mk : X → T X` on every one of the
   64,116 pairs (two parameters, size ≤ 5, `R` never zero), and on tests/LevelGeqDiff.lean's 3000
   random pairs. `LEVEL_ADDITIVE_OUT=<file>` saves the per-pair verdicts for comparing binaries.
-/
import Lean
import Std.Data.HashMap
import Formalization

open Lean Meta

set_option Elab.async false
set_option maxRecDepth 4000

open Formalization.Kernel.LevelGeq
open Formalization.Kernel.Level (eval isNotZero)
open Formalization.Kernel.LevelEquivDecide (normalizePatched)
open Formalization.Kernel.LevelAdditive (isGeqWith isGeqAddK isEquivalentAddK)

abbrev KL := Formalization.Kernel.Level.Level
deriving instance Hashable for Formalization.Kernel.Level.Level

def pinNF (l : KL) : KL := normalize Formalization.Kernel.LevelNormalize.isort l
def patNF (l : KL) : KL := normalizePatched Formalization.Kernel.LevelNormalize.isort l
def equivBy (nf : KL → KL) (a b : KL) : Bool := a == b || nf a == nf b
def addEquiv (a b : KL) : Bool := isEquivalentAddK a b
def pinGeq (R F : KL) : Bool := isGeq Formalization.Kernel.LevelNormalize.isort 64 R F
def patGeq (R F : KL) : Bool := isGeqWith patNF 64 R F
def addGeq (R F : KL) : Bool := isGeqAddK 64 R F

def succs : KL → Nat
  | .zero | .param _ => 0
  | .succ l => succs l + 1
  | .max a b | .imax a b => succs a + succs b

def valuesOn (vals : List Nat) (np : Nat) (l : KL) : List Nat := Id.run do
  let mut asgs : List (List Nat) := [[]]
  for _ in [0:np] do
    asgs := asgs.flatMap (fun a => vals.map (· :: a))
  return asgs.map (fun a => eval (fun i => a.getD i 0) l)

def fp (np B : Nat) (l : KL) : List Nat := valuesOn [0, 1, B] np l

def semEq (np : Nat) (a b : KL) : Bool :=
  let B := succs a + succs b + 2
  fp np B a == fp np B b

def semGeq (np : Nat) (R F : KL) : Bool :=
  let B := succs R + succs F + 2
  let vs := List.range (B + 1)
  (valuesOn vs np R).zip (valuesOn vs np F) |>.all (fun (a, b) => a ≥ b)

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

def verdict (b : Bool) : String := if b then "accepted" else "rejected"

/-! ## 1. Mirrors -/

#eval show IO Unit from do
  let ls := enumAll 2 5
  let mut lost := 0
  let mut gained := 0
  let mut pinAcc := 0
  let mut addAcc := 0
  let mut unsound := 0
  let mut patOnlyMissed := 0
  for a in ls do
    for b in ls do
      let p := equivBy pinNF a b
      let q := addEquiv a b
      let r := equivBy patNF a b
      if p then pinAcc := pinAcc + 1
      if q then addAcc := addAcc + 1
      if p && !q then lost := lost + 1
      if q && !p then gained := gained + 1
      if r && !q then patOnlyMissed := patOnlyMissed + 1
      if q && !p && !semEq 2 a b then unsound := unsound + 1
  IO.println s!"is_equivalent mirrors, all {ls.size}^2 pairs (2 params, size ≤ 5): pin accepts {pinAcc}, additive accepts {addAcc}; pin-accepted pairs lost {lost}, gained {gained} (gains unequal {unsound}); first-patch pairs missed {patOnlyMissed}"
  for (np, n) in [(2, 7), (3, 6)] do
    let ls := enumAll np n
    let bad := (ls.filter (fun l => patNF (pinNF l) != patNF l)).size
    IO.println s!"normalizePatched (normalize l) = normalizePatched l, {np} params, size ≤ {n}: {ls.size} levels, failures {bad}"

/-- The 64,116 pairs of tests/LevelGeqPatched.lean. -/
def geqPairs : Array (KL × KL) := Id.run do
  let ls := enumAll 2 5
  let mut out := #[]
  for R in ls do
    unless isNotZero R do continue
    for F in ls do
      out := out.push (R, F)
  return out

#eval show IO Unit from do
  let ps := geqPairs
  let mut pinT := 0
  let mut addT := 0
  let mut patT := 0
  let mut diff := 0
  let mut lostPat := 0
  let mut unsound := 0
  for (R, F) in ps do
    let a := pinGeq R F
    let b := addGeq R F
    let c := patGeq R F
    if a then pinT := pinT + 1
    if b then addT := addT + 1
    if c then patT := patT + 1
    if a != b then diff := diff + 1
    if a && !c then lostPat := lostPat + 1
    if b && !semGeq 2 R F then unsound := unsound + 1
  IO.println s!"is_geq mirrors, {ps.size} pairs: pin true {pinT}, additive true {addT}, first patch true {patT}; additive differs from pin on {diff}; first patch loses {lostPat}; additive true but not ≥ {unsound}"

/-! ## 2. Kernel, `is_equivalent` -/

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

structure Tally where
  sent : Nat := 0
  acc : Nat := 0
  pinBad : Nat := 0
  patBad : Nat := 0
  addBad : Nat := 0
  unsound : Nat := 0

def Tally.add (t : Tally) (k pin pat add sem : Bool) : Tally :=
  { sent := t.sent + 1, acc := t.acc + (if k then 1 else 0),
    pinBad := t.pinBad + (if k != pin then 1 else 0),
    patBad := t.patBad + (if k != pat then 1 else 0),
    addBad := t.addBad + (if k != add then 1 else 0),
    unsound := t.unsound + (if k && !sem then 1 else 0) }

def Tally.plus (t s : Tally) : Tally :=
  { sent := t.sent + s.sent, acc := t.acc + s.acc, pinBad := t.pinBad + s.pinBad,
    patBad := t.patBad + s.patBad, addBad := t.addBad + s.addBad, unsound := t.unsound + s.unsound }

def Tally.show (t : Tally) : String :=
  s!"sent {t.sent}, kernel accepted {t.acc}, pin disagreements {t.pinBad}, patched disagreements {t.patBad}, additive disagreements {t.addBad}, accepted unequal {t.unsound}"

def send (t : Tally) (nm : Name) (np : Nat) (a b : KL) (loud : Bool := false) : MetaM Tally := do
  let k ← kernelEquiv nm a b
  let pin := equivBy pinNF a b
  let pat := equivBy patNF a b
  let add := addEquiv a b
  let sem := semEq np a b
  if loud || k != add || (k && !sem) then
    IO.println s!"  {toS a} = {toS b}: equal {sem}, pin {pin}, patched {pat}, additive {add}, kernel {verdict k}"
  return t.add k pin pat add sem

def probes : List (String × KL × KL) := [
  ("gap", .imax u (lit 3), .max u (lit 3)),
  ("P1-unsorted", .imax u (lit 1), .max u (lit 1)),
  ("P2-unsubsumed", .imax (.succ u) (lit 1), .succ u),
  ("P3-unflattened", .imax u (.max v (lit 1)), .max u (.max v (lit 1))),
  ("P4-offset", .succ (.imax u (lit 1)), .succ (.max u (lit 1))),
  ("P5-offset-zero-branch", .succ (.imax (lit 1) (.max u v)), .succ (.max u v)),
  ("R1-guard-implied", .imax u (.max u v), .max u v),
  ("R2-first-arg-under-guard", .imax (.max u (lit 1)) u, u),
  ("R3-nested-guard", .imax u (.imax v w), .imax (.max u v) w),
  ("R4-cross-base-subsumption", .max v (.imax u v), .imax u v),
  ("R5-distributivity", .imax u (.max v w), .max (.imax u v) (.imax u w)),
  ("R6-piece-merge", .max (lit 1) (.imax (.succ u) u), .succ u),
  ("control-max-max", .max u (lit 3), .max (lit 3) u),
  ("control-imax-max-unequal", .imax u v, .max u v)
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
      let add := addEquiv x y
      let sem := semEq 3 x y
      t := t.add k pin pat add sem
      IO.println s!"probe {id} {dir}: equal {sem}, pin {pin}, patched {pat}, additive {add}, kernel {verdict k}"
  IO.println s!"probes: {t.show}"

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
  for (np, maxN, per, seed) in [(2, 6, 12, 4242), (3, 5, 8, 977)] do
    let mut t : Tally := {}
    for (a, b) in equalPairs np maxN per seed do
      n := n + 1
      t ← send t (Name.mkSimple s!"eq{n}") np a b
    IO.println s!"equal pairs, {np} params, size ≤ {maxN}: {t.show}"
    total := total.plus t
  let mut tb : Tally := {}
  for l in enumAll 2 5 do
    for nf in [patNF l, pinNF l] do
      if nf == l then continue
      n := n + 1
      tb ← send tb (Name.mkSimple s!"nf{n}") 2 l nf
  IO.println s!"level vs its normal forms, 2 params, size ≤ 5: {tb.show}"
  total := total.plus tb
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
  total := total.plus tc
  IO.println s!"is_equivalent differential total: {total.show}"

/-! ## 3. Kernel, `is_geq` -/

/-- `inductive T (X : Sort F) : Sort R | mk : X → T X`; (accepted, rejected with "too big"). -/
def kernelGeq (nm : Name) (R F : KL) : MetaM (Bool × Bool) := do
  let us := [`u0, `u1, `u2]
  let X := mkSort (toLean F)
  let ty := mkForall `X .default X (mkSort (toLean R))
  let lvls := us.map Lean.Level.param
  let ctorTy := mkForall `X .default X
    (mkForall `x .default (.bvar 0) (mkApp (mkConst nm lvls) (.bvar 1)))
  let decl := Declaration.inductDecl us 1
    [{ name := nm, type := ty, ctors := [{ name := nm ++ `mk, type := ctorTy }] }] false
  try
    addDecl decl
    pure (true, false)
  catch e =>
    let msg := toString (← e.toMessageData.toString)
    pure (false, (msg.splitOn "too big").length > 1)

structure GTally where
  sent : Nat := 0
  acc : Nat := 0
  early : Nat := 0
  pinBad : Nat := 0
  patBad : Nat := 0
  addBad : Nat := 0
  pinLost : Nat := 0
  unsound : Nat := 0

def GTally.show (t : GTally) : String :=
  s!"sent {t.sent}, kernel accepted {t.acc}, rejected before is_geq {t.early}, pin disagreements {t.pinBad}, patched disagreements {t.patBad}, additive disagreements {t.addBad}, pin-true pairs rejected {t.pinLost}, accepted but not ≥ {t.unsound}"

def probeGeq (t : GTally) (nm : Name) (R F : KL) : MetaM GTally := do
  let (k, tooBig) ← kernelGeq nm R F
  let mut t := { t with sent := t.sent + 1, acc := t.acc + (if k then 1 else 0) }
  if k && !semGeq 2 R F then t := { t with unsound := t.unsound + 1 }
  if !k && !tooBig then return { t with early := t.early + 1 }
  let a := pinGeq R F
  let b := patGeq R F
  let c := addGeq R F
  if k != a then t := { t with pinBad := t.pinBad + 1 }
  if k != b then t := { t with patBad := t.patBad + 1 }
  if a && !k then t := { t with pinLost := t.pinLost + 1 }
  if k != c then
    t := { t with addBad := t.addBad + 1 }
    IO.println s!"  additive mirror disagrees: {toS R} ≥ {toS F}: kernel {k}, pin {a}, patched {b}, additive {c}"
  return t

-- With `LEVEL_ADDITIVE_OUT` set, the kernel's verdict on each of the 64,116 pairs is written
-- there, one character per pair (`1` accepted, `0` rejected), so that two binaries can be compared
-- pair by pair.
#eval show MetaM Unit from do
  let mut t : GTally := {}
  let mut i := 0
  let mut bits : Array Char := #[]
  for (R, F) in geqPairs do
    i := i + 1
    let acc0 := t.acc
    t ← probeGeq t (Name.mkSimple s!"GeqX{i}") R F
    bits := bits.push (if t.acc > acc0 then '1' else '0')
  IO.println s!"kernel is_geq, all pairs (2 params, size ≤ 5, R never zero): {t.show}"
  if let some out ← IO.getEnv "LEVEL_ADDITIVE_OUT" then
    IO.FS.writeFile out (String.ofList bits.toList ++ "\n")
    IO.println s!"verdicts written to {out}"

def next (s : Nat) : Nat := (s * 6364136223846793005 + 1442695040888963407) % 2^64

def genLevel : Nat → Nat → KL × Nat
  | 0, s => let s := next s; (if s % 3 == 0 then .zero else .param (s / 7 % 3), s)
  | d + 1, s =>
    let s := next s
    match s % 6 with
    | 0 => (.zero, s)
    | 1 => (.param (s / 7 % 3), s)
    | 2 => let (a, s) := genLevel d s; (.succ a, s)
    | 3 => let (a, s) := genLevel d s; let (b, s) := genLevel d s; (.max a b, s)
    | 4 => let (a, s) := genLevel d s; let (b, s) := genLevel d s; (.imax a b, s)
    | _ => let (a, s) := genLevel d s; (.succ (.succ a), s)

#eval show MetaM Unit from do
  let mut t : GTally := {}
  let mut s := 777
  for i in [0:3000] do
    let (R, s1) := genLevel 3 s
    let (F, s2) := genLevel 3 s1
    s := s2
    unless isNotZero R do continue
    t ← probeGeq t (Name.mkSimple s!"GeqR{i}") R F
  IO.println s!"kernel is_geq, LevelGeqDiff's random pairs: {t.show}"
