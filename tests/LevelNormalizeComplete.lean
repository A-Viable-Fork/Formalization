/-
Completeness search for level equivalence (reports/2026-10-02-normalize-completeness.md).

`is_equivalent l1 l2 = (l1 == l2 || normalize l1 == normalize l2)` (level.cpp at 470d5ce, receipt
K095). It is sound; this file looks for pairs it misses: levels equal under every assignment
whose normal forms differ. Three normalizers are compared:

* `pin`: the mirror of the pinned C++ (`Formalization.Kernel.LevelGeq.normalize`);
* `patched`: the proposed fix (`Blueprint.Kernel.LevelNormalizeComplete.normalizePatched`), which
  sends a `max` returned by `mk_imax` back through the max case;
* `split`: the patched normal forms of `l[z]` for every zero pattern `z` (parameters marked by
  `z` replaced by `0`, the others by `succ p`).

Semantic oracle. Two levels over parameters `P` are equal under every assignment iff they agree
on every assignment in `{0, 1, B}^P`, where `B ≥ N + 2` and `N` bounds every succ count in either
level. Reason: zero-ness of a level depends only on which parameters are zero, so on each region
"the parameters in Z are 0, the others ≥ 1" every `imax` is decided and the level is a max-plus
function `max(c, max_i (x_i + a_i))` with `c, a_i ≤ N`. Two such functions on `x ≥ 1` are equal iff
they agree at the all-ones point and at each point with one coordinate raised to `B` (that point
reads off whether `x_i` occurs and its offset `a_i`, since `B + a_i > N + 1` exceeds every other
term; the all-ones point then fixes the constant when it matters). Those points lie in
`{0, 1, B}^P`. The oracle is cross-checked here against the full grid `{0, ..., B}^P`.

Then a handful of named probes, one per counterexample class, go straight to the compiled kernel
as `fun (f : Sort l2 → Prop) (X : Sort l1) => f X`, which type-checks iff
`is_def_eq(Sort l1, Sort l2)`, which is `is_equivalent(l1, l2)` (type_checker.cpp). Finally a
differential test of the `is_equivalent` mirror against the kernel on pairs of equal levels.

Run: `lake build Blueprint && lake env lean tests/LevelNormalizeComplete.lean`. CI asserts
`patched failures 0`, `probe disagreements 0` and `equivalence disagreements 0`.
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
open Blueprint.Kernel.LevelNormalizeComplete (normalizePatched substZ imaxFree)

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

def splitSig (np : Nat) (l : KL) : List KL :=
  (List.range (2 ^ np)).map (fun m => patNF (substZ (fun p => (m >>> p) % 2 == 1) l))

def size : KL → Nat
  | .zero | .param _ => 1
  | .succ l => size l + 1
  | .max a b | .imax a b => size a + size b + 1

def succs : KL → Nat
  | .zero | .param _ => 0
  | .succ l => succs l + 1
  | .max a b | .imax a b => succs a + succs b

/-- Values on `vals^np`. -/
def valuesOn (vals : List Nat) (np : Nat) (l : KL) : List Nat := Id.run do
  let mut asgs : List (List Nat) := [[]]
  for _ in [0:np] do
    asgs := asgs.flatMap (fun a => vals.map (· :: a))
  return asgs.map (fun a => eval (fun i => a.getD i 0) l)

/-- The oracle's fingerprint. -/
def fp (np B : Nat) (l : KL) : List Nat := valuesOn [0, 1, B] np l

def semEq (np : Nat) (a b : KL) : Bool :=
  let B := succs a + succs b + 2
  fp np B a == fp np B b

/-- `Canon` (blueprint floor 2a) as a check. -/
def canonB (xs : List KL) : Bool :=
  let atom (x : KL) := match (toOffset x).1 with | .zero | .param _ => true | _ => false
  let rec pw (r : KL → KL → Bool) : List KL → Bool
    | [] => true
    | a :: as => as.all (r a) && pw r as
  !xs.isEmpty && xs.all atom && pw (fun a b => normLt a b) xs
    && pw (fun a b => (toOffset a).1 != (toOffset b).1) xs
    && xs.all (fun x => !isExplicit x || xs.all (fun y => x == y || (toOffset y).2 < (toOffset x).2))

partial def toS : KL → String
  | .zero => "0"
  | .param i => s!"u{i}"
  | l@(.succ _) =>
    match toOffset l with
    | (.zero, k) => s!"{k}"
    | (b, k) => s!"{toS b}+{k}"
  | .max a b => s!"(max {toS a} {toS b})"
  | .imax a b => s!"(imax {toS a} {toS b})"

/-- All levels of each size up to `maxN`, over `np` parameters. -/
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

/-! ## Exhaustive search -/

def search (np maxN : Nat) : IO Nat := do
  let ls := enumAll np maxN
  let B := maxN + 2
  -- fingerprint ↦ (normal form ↦ smallest level with it), for pin and patched
  let mut pin : Std.HashMap (List Nat) (Std.HashMap KL KL) := {}
  let mut pat : Std.HashMap (List Nat) (Std.HashMap KL KL) := {}
  let mut sig : Std.HashMap (List Nat) (List KL) := {}
  let mut sigBack : Std.HashMap (List KL) (List Nat) := {}
  let mut full : Std.HashMap (List Nat) (List Nat) := {}
  let mut fullBack : Std.HashMap (List Nat) (List Nat) := {}
  let mut nonIdemPin := 0
  let mut nonIdemPat := 0
  let mut splitBad := 0
  let mut oracleBad := 0
  let mut canonBad := 0
  for l in ls do
    let f := fp np B l
    let g := valuesOn (List.range (B + 1)) np l
    if (full.getD f g) != g || (fullBack.getD g f) != f then oracleBad := oracleBad + 1
    full := full.insert f g
    fullBack := fullBack.insert g f
    let v := pinNF l
    let w := patNF l
    if pinNF v != v then nonIdemPin := nonIdemPin + 1
    if patNF w != w then nonIdemPat := nonIdemPat + 1
    if imaxFree w && !(canonB (maxArgs w) && mkMaxList (maxArgs w) == w) then
      canonBad := canonBad + 1
    let i := pin.getD f {}
    unless i.contains v do pin := pin.insert f (i.insert v l)
    let i := pat.getD f {}
    unless i.contains w do pat := pat.insert f (i.insert w l)
    let s := splitSig np l
    if (sig.getD f s) != s || (sigBack.getD s f) != f then splitBad := splitBad + 1
    sig := sig.insert f s
    sigBack := sigBack.insert s f
  let count (m : Std.HashMap (List Nat) (Std.HashMap KL KL)) := m.fold (fun n _ i => if i.size > 1 then n + 1 else n) 0
  -- classes in which two different imax-free patched normal forms occur
  let freeBad := pat.fold (fun n _ i =>
    if (i.toList.filter (fun (nf, _) => imaxFree nf)).length > 1 then n + 1 else n) 0
  let closed := pin.fold (fun n f i => if i.size > 1 && (pat.getD f {}).size == 1 then n + 1 else n) 0
  IO.println s!"search np={np} size≤{maxN}: levels {ls.size}, semantic classes {pin.size}, oracle cross-check mismatches {oracleBad}"
  IO.println s!"  pin: incomplete classes {count pin}, non-idempotent levels {nonIdemPin}"
  IO.println s!"  patched: incomplete classes {count pat} (closed by the patch {closed}), classes with two imax-free normal forms {freeBad}, non-idempotent levels {nonIdemPat}, imax-free normal forms off the canonical shape {canonBad}"
  IO.println s!"  split: disagreements with the oracle {splitBad}"
  -- smallest residual examples under the patch
  let mut res : Array (KL × KL) := #[]
  for (_, i) in pat do
    if i.size > 1 then
      let reps := (i.toArray.map (·.2)).qsort (fun x y => size x < size y)
      res := res.push (reps[0]!, reps[1]!)
  let sorted := res.qsort (fun x y => size x.1 + size x.2 < size y.1 + size y.2)
  for (a, b) in sorted[0:4] do
    IO.println s!"  residual: {toS a} = {toS b}"
  return oracleBad + nonIdemPat + freeBad + splitBad + canonBad

/-! ## Kernel -/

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

/-- One probe per class: (id, left, right, patched expected to identify them). -/
def probes : List (String × KL × KL × Bool) := [
  -- closed by the patch: mk_imax returns a max that is never normalized again
  ("P1-unsorted", .imax u (lit 1), .max u (lit 1), true),
  ("P1-gap-3", .imax u (lit 3), .max u (lit 3), true),
  ("P2-unsubsumed", .imax (.succ u) (lit 1), .succ u, true),
  ("P3-unflattened", .imax u (.max v (lit 1)), .max u (.max v (lit 1)), true),
  ("P4-offset", .succ (.imax u (lit 1)), .succ (.max u (lit 1)), true),
  ("P5-offset-zero-branch", .succ (.imax (lit 1) (.max u v)), .succ (.max u v), true),
  -- residual: imax guards (right sides that can be zero)
  ("R1-guard-implied", .imax u (.max u v), .max u v, false),
  ("R2-first-arg-under-guard", .imax (.max u (lit 1)) u, u, false),
  ("R3-nested-guard", .imax u (.imax v w), .imax (.max u v) w, false),
  ("R4-cross-base-subsumption", .max v (.imax u v), .imax u v, false),
  ("R5-distributivity", .imax u (.max v w), .max (.imax u v) (.imax u w), false),
  ("R6-piece-merge", .max (lit 1) (.imax (.succ u) u), .succ u, false)
]

def runProbes : MetaM Nat := do
  let mut bad := 0
  let mut i := 0
  for (id, a, b, expPat) in probes do
    i := i + 1
    let sem := semEq 3 a b
    let p0 := equivBy pinNF a b
    let p1 := equivBy patNF a b
    let sp := splitSig 3 a == splitSig 3 b
    let k ← kernelEquiv (Name.mkSimple s!"probe{i}") a b
    let ok := sem && !p0 && p1 == expPat && sp && k == p0
    unless ok do bad := bad + 1
    IO.println s!"probe {id}: {toS a} = {toS b}; equal {sem}, pin {p0}, patched {p1}, split {sp}, kernel {if k then "accepted" else "rejected"}"
  -- controls: a pair the pin identifies, and a pair that is not equal
  let k1 ← kernelEquiv `control1 (.max u (lit 3)) (.max (lit 3) u)
  let k2 ← kernelEquiv `control2 (.imax u v) (.max u v)
  unless k1 && !k2 && !(semEq 3 (.imax u v) (.max u v)) do bad := bad + 1
  IO.println s!"control max u 3 = max 3 u: kernel {if k1 then "accepted" else "rejected"}; control imax u v vs max u v (not equal): kernel {if k2 then "accepted" else "rejected"}"
  IO.println s!"probe disagreements {bad}"
  return bad

/-- Differential test: the pinned `is_equivalent` mirror against the kernel, on pairs of levels
that are equal under every assignment (where the two outcomes both occur). -/
def runDiff : MetaM Unit := do
  let ls := enumAll 2 6
  let B := 8
  let mut classes : Std.HashMap (List Nat) (Array KL) := {}
  for l in ls do
    let f := fp 2 B l
    classes := classes.insert f ((classes.getD f #[]).push l)
  let mut tested := 0
  let mut acc := 0
  let mut bad := 0
  let mut s := 4242
  for (_, c) in classes do
    if c.size < 2 then continue
    for _ in [0:12] do
      s := (s * 6364136223846793005 + 1442695040888963407) % 2^64
      let a := c[s / 7 % c.size]!
      let b := c[s / 7919 % c.size]!
      let m := equivBy pinNF a b
      let k ← kernelEquiv (Name.mkSimple s!"diff{tested}") a b
      tested := tested + 1
      if k then acc := acc + 1
      if k != m then
        bad := bad + 1
        if bad ≤ 5 then IO.println s!"disagree: {toS a} vs {toS b}: kernel {k}, mirror {m}"
  IO.println s!"equal pairs sent {tested}, kernel accepted {acc}, rejected {tested - acc}, equivalence disagreements {bad}"

#eval do
  let a ← search 1 9
  let b ← search 2 7
  let c ← search 3 6
  IO.println s!"patched failures {a + b + c}"

#eval runProbes
#eval runDiff
