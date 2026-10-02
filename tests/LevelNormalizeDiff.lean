/-
Differential test: the `is_equivalent` mirror (Formalization/Kernel/LevelNormalize.lean) against
the compiled kernel. For a pair of levels A, B over parameters u0, u1, u2 it sends the kernel,
without the elaborator and with asynchronous checking off,

  def T.{u0,u1,u2} : (Sort A → Prop) → Sort B → Prop := fun f X => f X

The application `f X` needs `Sort B =?= Sort A`. The kernel's `quick_is_def_eq` answers that
with `is_equivalent(B, A)` (after a structural-equality check that `is_equivalent` includes), so
the definition is accepted iff `is_equivalent` answers true. Pairs come from three sources:
hand-picked cases, including the known gap `imax u 3` against `max u 3` (leanprover/lean4#12747)
that the mirror must reproduce; a random level against a random rewrite of it that preserves
meaning (commuting or reassociating `max`, adding `zero`, duplicating, pushing `succ` into `max`,
turning `imax a (succ b)` into `max`), so that many pairs are equivalent; and independent random
pairs. For each accepted pair it also checks the two levels agree under every assignment of
0..3 to the parameters, which is what `isEquivalentK_sound` proves.
Run: `lake env lean tests/LevelNormalizeDiff.lean`.
-/
import Lean
import Formalization
open Lean Meta
open Formalization.Kernel.LevelNormalize (isEquivalentK normalizeK)

set_option Elab.async false

abbrev KL := Formalization.Kernel.Level.Level

def toLean : KL → Lean.Level
  | .zero => .zero
  | .succ l => .succ (toLean l)
  | .max a b => .max (toLean a) (toLean b)
  | .imax a b => .imax (toLean a) (toLean b)
  | .param n => .param (Name.mkSimple s!"u{n}")

def next (s : Nat) : Nat := (s * 6364136223846793005 + 1442695040888963407) % 2^64

def genLevel : Nat → Nat → KL × Nat
  | 0, s => let s := next s; (if s % 3 == 0 then .zero else .param (s / 7 % 3), s)
  | d + 1, s =>
    let s := next s
    match s % 7 with
    | 0 => (.zero, s)
    | 1 => (.param (s / 7 % 3), s)
    | 2 => let (a, s) := genLevel d s; (.succ a, s)
    | 3 | 4 => let (a, s) := genLevel d s; let (b, s) := genLevel d s; (.max a b, s)
    | 5 => let (a, s) := genLevel d s; let (b, s) := genLevel d s; (.imax a b, s)
    | _ => let (a, s) := genLevel d s; (.succ (.succ a), s)

/-- One meaning-preserving rewrite at the root, chosen by `k`. -/
def rewriteRoot (k : Nat) (l : KL) : KL :=
  match k % 6, l with
  | 0, .max a b => .max b a
  | 1, .max a (.max b c) => .max (.max a b) c
  | 2, .succ (.max a b) => .max (.succ a) (.succ b)
  | 3, .imax a (.succ b) => .max a (.succ b)
  | 4, l => .max l .zero
  | _, l => .max l l

/-- Apply a rewrite at a random position. -/
def rewrite : KL → Nat → KL × Nat
  | l, s =>
    let s := next s
    if s % 3 == 0 then (rewriteRoot (s / 5) l, s)
    else match l with
      | .succ a => let (a, s) := rewrite a s; (.succ a, s)
      | .max a b =>
        if s / 11 % 2 == 0 then let (a, s) := rewrite a s; (.max a b, s)
        else let (b, s) := rewrite b s; (.max a b, s)
      | .imax a b =>
        if s / 11 % 2 == 0 then let (a, s) := rewrite a s; (.imax a b, s)
        else let (b, s) := rewrite b s; (.imax a b, s)
      | l => (rewriteRoot (s / 5) l, s)

def eval (σ : Nat → Nat) : KL → Nat := Formalization.Kernel.Level.eval σ

/-- Equal under every assignment of 0..3 to u0, u1, u2. -/
def agreeSmall (a b : KL) : Bool := Id.run do
  for i in [0:4] do
    for j in [0:4] do
      for k in [0:4] do
        let σ : Nat → Nat := fun n => if n == 0 then i else if n == 1 then j else k
        if eval σ a != eval σ b then return false
  return true

def us : List Name := [`u0, `u1, `u2]

/-- The kernel's `is_equivalent(B, A)`, read off the definition `fun f X => f X`. -/
def kernelEquiv (i : Nat) (A B : KL) : MetaM Bool := do
  let nm := Name.mkSimple s!"DiffEq{i}"
  let fTy := mkForall `_ .default (mkSort (toLean A)) (mkSort .zero)
  let ty := mkForall `f .default fTy (mkForall `X .default (mkSort (toLean B)) (mkSort .zero))
  let val := mkLambda `f .default fTy
    (mkLambda `X .default (mkSort (toLean B)) (mkApp (.bvar 1) (.bvar 0)))
  try
    addDecl (.defnDecl (mkDefinitionValEx nm us ty val .opaque .safe [nm]))
    pure true
  catch _ => pure false

def three : KL := .succ (.succ (.succ .zero))

/-- Hand-picked pairs. The first two are the known gap and must be rejected by both. -/
def fixed : List (KL × KL) :=
  let u : KL := .param 0
  let v : KL := .param 1
  let one : KL := .succ .zero
  [(.imax u three, .max u three), (.max u three, .imax u three),
   (.max u three, .max three u), (.max u .zero, u), (.max three (.max one u), .max u three),
   (.imax u .zero, .zero), (.imax one u, u), (.imax u u, u), (.max u (.succ u), .succ u),
   (.succ (.max u v), .max (.succ v) (.succ u)), (.max (.max u v) u, .max v u),
   (.imax u (.succ v), .max u (.succ v)), (.imax u v, .max u v), (u, v)]

def runDiff : MetaM Unit := do
  let mut pairs : Array (KL × KL) := fixed.toArray
  let mut s := 2026
  for _ in [0:1500] do
    let (A, s1) := genLevel 4 s
    let (B, s2) := rewrite A s1
    let (B, s3) := rewrite B s2
    pairs := pairs.push (A, B)
    s := s3
  for _ in [0:500] do
    let (A, s1) := genLevel 3 s
    let (B, s2) := genLevel 3 s1
    pairs := pairs.push (A, B)
    s := s2
  let mut accepted := 0
  let mut bad := 0
  let mut unsound := 0
  let mut gapsMissed := 0
  for i in [0:pairs.size] do
    let (A, B) := pairs[i]!
    let k ← kernelEquiv i A B
    let m := isEquivalentK B A
    if k then
      accepted := accepted + 1
      if !agreeSmall A B then
        unsound := unsound + 1
        IO.println s!"UNSOUND: kernel identifies {toLean A} and {toLean B}"
    else if agreeSmall A B then
      gapsMissed := gapsMissed + 1
    if k != m then
      bad := bad + 1
      if bad ≤ 10 then
        IO.println s!"disagree on {toLean A} vs {toLean B}: kernel {k}, mirror {m}"
  let gap ← kernelEquiv 100000 (.max (.param 0) three) (.imax (.param 0) three)
  IO.println s!"gap imax u 3 vs max u 3: kernel {gap}, mirror {isEquivalentK (.imax (.param 0) three) (.max (.param 0) three)}"
  IO.println s!"pairs {pairs.size}, kernel equivalent {accepted}, rejected but equal on 0..3 {gapsMissed}, unsound {unsound}, equivalence disagreements {bad}"

#eval runDiff
