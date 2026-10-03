/-
`is_geq` under the proposed `normalize` patch (reports/2026-10-03-patch-compiled.md).

`is_geq(l1, l2) = is_geq_core(normalize(l1), normalize(l2))` (level.cpp at 470d5ce), and the
kernel uses it once: an inductive type's field universe must be at most its result universe
(inductive.cpp, `is_geq(m_result_level, sort_level(s)) || normalizes_to_zero(m_result_level)`).
`is_geq_core` is incomplete and shape-sensitive: its offset rule (`succ^k a ≥ succ^k b` if
`a ≥ b`) fires only when both normal forms carry the same outer offset. The patch distributes an
outer offset over a `max` that `mk_imax` returns, so it changes which pairs `is_geq` decides.

`isGeqWith nf` below is `Formalization.Kernel.LevelGeq.isGeq` with `normalize` replaced by a
given normalizer; with `pinNF` it is that mirror, with `patNF` the patched one.

1. Mirror comparison, exhaustive: all pairs (R, F) of levels over two parameters up to size 5
   with `isNotZero R`; counts of pairs each normalizer decides `true`, and a semantic check
   (values on `{0, ..., B}^2`) of every `true`.
2. Kernel: the same inductive probe as tests/LevelGeqDiff.lean,
   `inductive T (X : Sort F) : Sort R | mk : X → T X`, on (a) LevelGeqDiff's 3000 random pairs
   and (b) every pair from 1 where the two mirrors differ (capped). Reports disagreements with
   each mirror.

Run against any binary with `tests/level-patched-kernel.sh <lean> tests/LevelGeqPatched.lean`.
-/
import Lean
import Formalization
open Lean Meta

set_option Elab.async false

open Formalization.Kernel.LevelGeq
open Formalization.Kernel.Level (eval isNotZero)
open Formalization.Kernel.LevelEquivDecide (normalizePatched)

abbrev KL := Formalization.Kernel.Level.Level

def isort (xs : List KL) : List KL :=
  xs.foldr (fun x acc => ins x acc) []
where ins (x : KL) : List KL → List KL
  | [] => [x]
  | y :: ys => if normLt y x then y :: ins x ys else x :: y :: ys

def pinNF (l : KL) : KL := normalize isort l
def patNF (l : KL) : KL := normalizePatched isort l

/-- `Formalization.Kernel.LevelGeq.isGeq` with the normalizer as a parameter. -/
def isGeqWith (nf : KL → KL) : Nat → KL → KL → Bool
  | 0, _, _ => false
  | n + 1, l1, l2 => core n (nf l1) (nf l2)
where
  core (n : Nat) (l1 l2 : KL) : Bool :=
    if l1 == l2 || l2 == .zero then true
    else match l2 with
    | .max a b => isGeqWith nf n l1 a && isGeqWith nf n l1 b
    | _ =>
      if (match l1 with
          | .max a b => isGeqWith nf n a l2 || isGeqWith nf n b l2
          | _ => false) then true
      else match l2, l1 with
      | .imax a b, _ => isGeqWith nf n l1 a && isGeqWith nf n l1 b
      | _, .imax _ b => isGeqWith nf n b l2
      | _, _ =>
        let p1 := toOffset l1
        let p2 := toOffset l2
        if p1.1 == p2.1 || p2.1 == .zero then p1.2 ≥ p2.2
        else if p1.2 == p2.2 && p1.2 > 0 then isGeqWith nf n p1.1 p2.1
        else false

def succs : KL → Nat
  | .zero | .param _ => 0
  | .succ l => succs l + 1
  | .max a b | .imax a b => succs a + succs b

def valuesOn (vals : List Nat) (np : Nat) (l : KL) : List Nat := Id.run do
  let mut asgs : List (List Nat) := [[]]
  for _ in [0:np] do
    asgs := asgs.flatMap (fun a => vals.map (· :: a))
  return asgs.map (fun a => eval (fun i => a.getD i 0) l)

/-- `R ≥ F` at every point of `{0, ..., B}^np`. -/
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

def next (s : Nat) : Nat := (s * 6364136223846793005 + 1442695040888963407) % 2^64

/-- tests/LevelGeqDiff.lean's generator. -/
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

/-- `inductive T (X : Sort F) : Sort R | mk : X → T X`; (accepted, rejected with "too big"). -/
def kernelAccepts (nm : Name) (R F : KL) : MetaM (Bool × Bool) := do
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

/-! ## 1. Mirrors -/

def mirrorPairs : Array (KL × KL × Bool × Bool) := Id.run do
  let ls := enumAll 2 5
  let mut out := #[]
  for R in ls do
    unless isNotZero R do continue
    for F in ls do
      out := out.push (R, F, isGeqWith pinNF 64 R F, isGeqWith patNF 64 R F)
  return out

#eval show IO Unit from do
  let ps := mirrorPairs
  let mut both := 0
  let mut pinOnly := 0
  let mut patOnly := 0
  let mut neither := 0
  let mut unsound := 0
  let mut semTrue := 0
  for (R, F, a, b) in ps do
    let sem := semGeq 2 R F
    if sem then semTrue := semTrue + 1
    if (a || b) && !sem then unsound := unsound + 1
    match a, b with
    | true, true => both := both + 1
    | true, false => pinOnly := pinOnly + 1
    | false, true => patOnly := patOnly + 1
    | false, false => neither := neither + 1
  let copyBad := (ps.filter (fun (R, F, a, _) => a != isGeq isort 64 R F)).size
  IO.println s!"isGeqWith pinNF against the closed library's isGeq on these pairs: {copyBad} differences"
  IO.println s!"mirror pairs (2 params, size ≤ 5, R never zero): {ps.size}; R ≥ F semantically {semTrue}; is_geq true under both {both}, pin only {pinOnly}, patched only {patOnly}, neither {neither}; true but not ≥ {unsound}"
  let small := (ps.filter (fun (_, _, a, b) => a && !b)).qsort
    (fun x y => (toS x.1).length + (toS x.2.1).length < (toS y.1).length + (toS y.2.1).length)
  for (R, F, _, _) in small[0:5] do
    IO.println s!"  pin only: {toS R} ≥ {toS F}; pin NFs {toS (pinNF R)} / {toS (pinNF F)}; patched NFs {toS (patNF R)} / {toS (patNF F)}"
  -- The elaborator's own check, `Lean.Level.geq`, on the pairs where the mirrors differ.
  let elabGeq (R F : KL) : Bool := (toLean R).geq (toLean F)
  let pinOnlyElab := (ps.filter (fun (R, F, a, b) => a && !b && elabGeq R F)).size
  let patOnlyElab := (ps.filter (fun (R, F, a, b) => !a && b && elabGeq R F)).size
  let elabPin := (ps.filter (fun (R, F, a, _) => elabGeq R F != a)).size
  let elabPat := (ps.filter (fun (R, F, _, b) => elabGeq R F != b)).size
  IO.println s!"Lean.Level.geq (elaborator) true on pin-only pairs {pinOnlyElab} of {pinOnly}, on patched-only pairs {patOnlyElab} of {patOnly}; differs from the pin mirror on {elabPin} pairs, from the patched mirror on {elabPat}"

/-! ## 2. Kernel -/

structure GTally where
  sent : Nat := 0
  acc : Nat := 0
  early : Nat := 0
  pinBad : Nat := 0
  patBad : Nat := 0

def GTally.show (t : GTally) : String :=
  s!"sent {t.sent}, kernel accepted {t.acc}, rejected before is_geq {t.early}, pin disagreements {t.pinBad}, patched disagreements {t.patBad}"

def probe (t : GTally) (nm : Name) (R F : KL) (loud : Bool) : MetaM GTally := do
  let (k, tooBig) ← kernelAccepts nm R F
  let mut t := { t with sent := t.sent + 1, acc := t.acc + (if k then 1 else 0) }
  if !k && !tooBig then return { t with early := t.early + 1 }
  let a := isGeqWith pinNF 64 R F
  let b := isGeqWith patNF 64 R F
  if k != a then t := { t with pinBad := t.pinBad + 1 }
  if k != b then
    t := { t with patBad := t.patBad + 1 }
    IO.println s!"  patched mirror disagrees: {toS R} ≥ {toS F}: kernel {k}, pin {a}, patched {b}"
  if loud && k != a && t.pinBad ≤ 3 then
    IO.println s!"  {toS R} ≥ {toS F}: kernel {k}, pin {a}, patched {b}"
  return t

#eval show MetaM Unit from do
  let mut t : GTally := {}
  let mut s := 777
  for i in [0:3000] do
    let (R, s1) := genLevel 3 s
    let (F, s2) := genLevel 3 s1
    s := s2
    unless isNotZero R do continue
    t ← probe t (Name.mkSimple s!"GeqR{i}") R F false
  IO.println s!"kernel, LevelGeqDiff's random pairs: {t.show}"
  let mut t2 : GTally := {}
  -- pairs only the pin decides true first, then pairs only the patch decides true
  let diff := mirrorPairs.filter (fun (_, _, a, b) => a && !b) ++ mirrorPairs.filter (fun (_, _, a, b) => !a && b)
  let mut i := 0
  for (R, F, _, _) in diff[0:400] do
    i := i + 1
    t2 ← probe t2 (Name.mkSimple s!"GeqM{i}") R F true
  IO.println s!"kernel, pairs where the mirrors differ ({diff.size}, first 400 sent): {t2.show}"
