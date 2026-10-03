/-
Differential test: the `reduce_nat` mirror (Formalization/Kernel/NatLit.lean, with the reference
GMP `refGmp 63`, 8-byte words) against the compiled kernel.

Each case is a theorem `op a b = c` (or `Nat.succ a = c`, or `Nat.beq a b = true`) with the proof
`Eq.refl c`, sent straight to the kernel with `addDecl`: no `decide`, no `native_decide`, no
elaborator. The kernel can only accept by reducing the left side, which is `reduce_nat` (in
`lazy_delta_reduction`), and it rejects either because the values differ or because a guard
raised ("the kernel refused ..."). The mirror predicts the verdict from `inferLit` on every
literal in the statement, then `isDefEqOffset` (which `lazy_delta_reduction` tries first), then
`reduceNat` on the left side, with `whnf` mirrored by `reduceNat` itself for nested arguments. For each case two statements are sent: `c` the mirror's value, and
`c + 1` (or the other Boolean).

Operands: the boundaries 2^32, 2^63 and 2^64 and their neighbours, multi-limb values, `Nat.zero`
as an argument, nested applications, and random values; exponents and shifts around `UINT_MAX`
and the size guards. The limit `M` is read from `LEAN_NAT_MAX_SIZE` as the kernel reads it
(type_checker.cpp `read_nat_size_env`), so a second run with a small limit crosses the guards
cheaply. CI runs it with the default and with `LEAN_NAT_MAX_SIZE=17`, where
`shiftLeft_overshoot` predicts that `(2^127 <<< 1) >>> 1 = 2^127` is accepted although its
intermediate numeral has 24 bytes, while `(2^127 * 2) / 2 = 2^127` is refused.

The v4.33.0 mirror (`reduceNatPre`, no `infer_lit` bound) is scored against the same verdicts, to
show the test separates the fixed extension from the pre-fix one.

Run: `lake env lean tests/NatLitDiff.lean`, and `LEAN_NAT_MAX_SIZE=17 lake env lean ...`.
-/
import Lean
import Formalization
open Lean Meta
open Formalization.Kernel.NatLit

set_option Elab.async false
set_option maxRecDepth 4096

abbrev KE := Formalization.Kernel.Expr.Expr

/-- `read_nat_size_env("LEAN_NAT_MAX_SIZE", 128 MB)`: a decimal string, else the default. -/
def readMax : IO Nat := do
  match ← IO.getEnv "LEAN_NAT_MAX_SIZE" with
  | some s => if !s.isEmpty && s.all Char.isDigit then pure s.toNat! else pure (128 * 1024 * 1024)
  | none => pure (128 * 1024 * 1024)

def K : Nat := 63
def WB : Nat := 8
def G : Gmp := refGmp K

/-- A mirror: `reduce_nat` with its `whnf` oracle, and the `infer_lit` bound. -/
structure Mirror where
  red : (KE → KE) → KE → Out
  inferBad : Nat → Bool

/-- The pin (470d5ce). -/
def fixedM (M : Nat) : Mirror :=
  ⟨reduceNat K G WB M, fun v => match inferLit K G WB M v with | .exc => true | _ => false⟩

/-- v4.33.0, before #14849: no size checks, no literal bound. -/
def preFixM : Mirror := ⟨reduceNatPre K G, fun _ => false⟩

/-- Mirror-side `whnf`: a nested literal application is reduced by the mirror itself. -/
partial def whnfM (m : Mirror) (e : KE) : KE :=
  match m.red (whnfM m) e with
  | .val r => r
  | _ => e

def toName (n : List String) : Name := n.foldl Name.str .anonymous

def toLean : KE → Lean.Expr
  | .const n _ => .const (toName n) []
  | .app f a => .app (toLean f) (toLean a)
  | .lit v => .lit (.natVal v)
  | _ => .sort .zero

inductive Verdict where
  | accept | refused | mismatch | abort
  deriving BEq, Repr

def Verdict.str : Verdict → String
  | .accept => "accept" | .refused => "refused" | .mismatch => "mismatch" | .abort => "abort"

/-- Literals in a mirror term. -/
def lits : KE → List Nat
  | .lit v => [v]
  | .app f a => lits f ++ lits a
  | _ => []

/-- Mirror verdict for `lhs = rhs`. -/
def predict (m : Mirror) (lhs rhs : KE) : Verdict :=
  if (lits lhs ++ lits rhs).any m.inferBad then .refused
  else
  -- `lazy_delta_reduction` tries `is_def_eq_offset` before `reduce_nat`: `Nat.succ a = c` is
  -- decided as `a = c - 1` without computing `a + 1`, so the `Nat.succ` size guard is not reached
  match isDefEqOffset (fun p q => p == q) lhs rhs with
  | some true => .accept
  | some false => .mismatch
  | none =>
    -- every nested argument reaches `reduce_nat` through `whnf` first
    let rec inner : KE → Option Verdict
      | .app f a => (inner f).or (inner a) |>.or (match m.red (whnfM m) (.app f a) with
          | .exc => some .refused | .abort => some .abort | _ => none)
      | _ => none
    match lhs with
    | .app f a =>
      match (inner f).or (inner a) with
      | some v => v
      | none =>
        match m.red (whnfM m) lhs with
        | .val r => if r == rhs then .accept else .mismatch
        | .exc => .refused
        | .abort => .abort
        | .none => .mismatch
    | _ => .mismatch

def isBoolOp (n : List String) : Bool := n == natBeqN || n == natBleN

def tryAdd (d : Declaration) : CoreM (Option String) := do
  try addDecl d; pure none
  catch ex => pure (some (← ex.toMessageData.toString))

def kernelVerdict (m : Option String) : Verdict :=
  match m with
  | none => .accept
  | some s => if (s.splitOn "the kernel refused").length > 1 then .refused else .mismatch

def next (s : Nat) : Nat := (s * 6364136223846793005 + 1442695040888963407) % 2 ^ 64

def bits (s n : Nat) : Nat := s % 2 ^ n

def boundaries : List Nat :=
  [0, 1, 2, 3, 7, 255, 2^32 - 1, 2^32, 2^32 + 1, 2^63 - 2, 2^63 - 1, 2^63, 2^63 + 1,
   2^64 - 1, 2^64, 2^64 + 1, 2^64 + 2^63, 2^127, 2^128 - 1, 2^128, 2^128 + 1, 3 * 2^64 + 5,
   2^191, 2^192 - 1]

def binOps : List (List String) :=
  [natAddN, natSubN, natMulN, natPowN, natGcdN, natModN, natDivN, natBeqN, natBleN, natLandN,
   natLorN, natXorN, natShiftLeftN, natShiftRightN]

/-- Keep `Nat.pow` and `Nat.shiftLeft` cases cheap: a result above about 8 KB is not sent unless
a guard rejects it first. -/
def affordable (M : Nat) (e : KE) : Bool :=
  match e with
  | .app (.app (.const n _) (.lit a)) (.lit b) =>
    if n == natPowN then
      (match reduceNat K G WB M id e with | .exc => true | _ => a ≤ 1 || b * (Nat.log2 a + 1) ≤ 65536)
    else if n == natShiftLeftN then
      (match reduceNat K G WB M id e with | .exc => true | _ => a == 0 || b ≤ 65536)
    else true
  | _ => true

def bin (n : List String) (a b : KE) : KE := .app (.app (.const n []) a) b

def cases (M : Nat) : List KE := Id.run do
  let mut out : Array KE := #[]
  -- boundary pairs, every operator
  for n in binOps do
    for a in boundaries do
      for b in [0, 1, 2, 63, 64, 2^32 - 1, 2^64, 2^128 - 1] do
        out := out.push (bin n (.lit a) (.lit b))
  -- guard thresholds: exponents and shifts at UINT_MAX
  for n in [natPowN, natShiftLeftN, natShiftRightN] do
    for a in [0, 1, 2, 3, 2^64, 2^127] do
      for b in [2^32 - 1, 2^32, 2^32 + 1, 2^63, 2^64, 2^24, 2^24 + 1] do
        out := out.push (bin n (.lit a) (.lit b))
  -- `Nat.pow` size guard around `M / k`
  for e in [1, 2, 3, 7, 8, 9, 63, 64, 65, 200] do
    for a in [2, 2^63, 2^64, 2^64 + 1, 2^128] do
      out := out.push (bin natPowN (.lit a) (.lit e))
  -- `Nat.zero` as an argument (`is_nat_lit_ext`)
  for n in binOps do
    out := out.push (bin n (.const natZeroN []) (.lit 5))
    out := out.push (bin n (.lit (2^64 + 3)) (.const natZeroN []))
  -- `Nat.succ`
  for a in boundaries do
    out := out.push (.app (.const natSuccN []) (.lit a))
  -- random operands up to 200 bits
  let mut s := 14849
  for i in [0:400] do
    s := next s; let n := binOps[s % binOps.length]!
    s := next s; let wa := s % 200 + 1
    s := next s; let a := bits (s * next s * next (next s)) wa
    s := next s; let wb := if n == natPowN then s % 9 else if n == natShiftLeftN || n == natShiftRightN then s % 300 else s % 200 + 1
    s := next s; let b := if n == natPowN || n == natShiftLeftN || n == natShiftRightN then wb else bits (s * next s * next (next s)) wb
    let b := if i % 7 == 0 && n == natModN then 0 else b
    out := out.push (bin n (.lit a) (.lit b))
  -- nested: the argument reaches a literal only through `whnf`
  for a in [2^63 - 1, 2^64 - 1, 2^127, 12345] do
    out := out.push (bin natAddN (bin natMulN (.lit a) (.lit 3)) (.app (.const natSuccN []) (.lit a)))
    out := out.push (bin natDivN (bin natShiftLeftN (.lit a) (.lit 1)) (.lit 2))
    out := out.push (bin natShiftRightN (bin natShiftLeftN (.lit a) (.lit 1)) (.lit 1))
    out := out.push (bin natDivN (bin natMulN (.lit a) (.lit 2)) (.lit 2))
  return (out.toList.filter (affordable M))

/-- Cases the unguarded v4.33.0 mirror can evaluate quickly (it would build the huge numerals the
guards refuse). -/
def cheapPre : KE → Bool
  | .app (.app (.const n _) a) b =>
    cheapPre a && cheapPre b &&
    (match a, b with
     | .lit x, .lit y =>
       if n == natPowN then x ≤ 1 || y * (Nat.log2 x + 1) ≤ 65536 || y > reducePowMaxExp
       else if n == natShiftLeftN then x == 0 || y ≤ 65536 || y > uintMax
       else true
     | _, _ => true)
  | .app _ a => cheapPre a
  | _ => true

/-- The two nested probes at `2 ^ 127` of `shiftLeft_overshoot`. -/
def isProbe (e : KE) : Bool :=
  e == bin natShiftRightN (bin natShiftLeftN (.lit (2 ^ 127)) (.lit 1)) (.lit 1) ||
  e == bin natDivN (bin natMulN (.lit (2 ^ 127)) (.lit 2)) (.lit 2)

def resultOf (M : Nat) (e : KE) : Option KE :=
  match reduceNat K G WB M (whnfM (fixedM M)) e with
  | .val r => some r
  | _ => none

def flipR (r : KE) : KE :=
  match r with
  | .lit v => .lit (v + 1)
  | .const n _ => if n == ["Bool", "true"] then .const ["Bool", "false"] [] else .const ["Bool", "true"] []
  | e => e

def runDiff : CoreM Unit := do
  let M ← readMax
  let cs := cases M
  let mut n := 0
  let mut bad := 0
  let mut pre := 0
  let mut tally : Std.HashMap String Nat := {}
  let mut i := 0
  for e in cs do
    -- the mirror's value, else a placeholder literal (the verdict is then refused or abort)
    let r := (resultOf M e).getD (.lit 0)
    let isBool := match e with
      | .app (.app (.const n _) _) _ => isBoolOp n
      | _ => false
    for rhs in [r, flipR r] do
      let p := predict (fixedM M) e rhs
      if p == .abort then continue
      i := i + 1
      n := n + 1
      let ty := if isBool then mkApp3 (mkConst ``Eq [Level.one]) (mkConst ``Bool) (toLean e) (toLean rhs)
        else mkApp3 (mkConst ``Eq [Level.one]) (mkConst ``Nat) (toLean e) (toLean rhs)
      let val := if isBool then mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (toLean rhs)
        else mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Nat) (toLean rhs)
      let d := Declaration.thmDecl
        { name := Name.mkSimple ("natLitDiff" ++ toString i), levelParams := [], type := ty, value := val }
      let k := kernelVerdict (← tryAdd d)
      tally := tally.insert k.str (tally.getD k.str 0 + 1)
      if cheapPre e && k != predict preFixM e rhs then pre := pre + 1
      if isProbe e then
        IO.println s!"probe {toLean e} = {toLean rhs}: kernel {k.str}, mirror {p.str}"
      if k != p then
        bad := bad + 1
        if bad ≤ 10 then
          IO.println s!"disagree on {toLean e} = {toLean rhs}: kernel {k.str}, mirror {p.str}"
  IO.println s!"limit {M} bytes; statements {n}; kernel accept {tally.getD "accept" 0}, refused {tally.getD "refused" 0}, mismatch {tally.getD "mismatch" 0}"
  IO.println s!"pre-fix (v4.33.0) mirror disagreements {pre}"
  IO.println s!"natlit disagreements {bad}"

#eval runDiff
