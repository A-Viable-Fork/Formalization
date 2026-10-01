/-
Differential test: the `is_geq` mirror (Formalization/Kernel/LevelGeq.lean) against the compiled
kernel. For random levels R and F over parameters u0, u1, u2 it sends the kernel, without the
elaborator,

  inductive T.{u0,u1,u2} (X : Sort F) : Sort R | mk : X → T X

The constructor field has type `X : Sort F`, so the kernel accepts iff
`is_geq(R, F) || normalizes_to_zero(R)` (inductive.cpp, receipt K093). Pairs where R can be zero
under some assignment are skipped. A rejection counts as the kernel's `is_geq` answering false
only when its message is the field-universe error ("too big"); the kernel also rejects some pairs
earlier, with an application type mismatch, because its level equivalence check cannot identify
`imax u k` with `max u k` (reports/2026-10-01-kernel-variant-reading.md). Those pairs say nothing
about `is_geq` and are counted separately. Inductive declarations are checked synchronously, so
an accepted declaration was accepted by the kernel. Run: `lake env lean tests/LevelGeqDiff.lean`.
-/
import Lean
import Formalization
open Lean Meta
open Formalization.Kernel.LevelGeq
open Formalization.Kernel.Level (isNotZero)
abbrev KL := Formalization.Kernel.Level.Level

def isort (xs : List KL) : List KL :=
  xs.foldr (fun x acc => ins x acc) []
where ins (x : KL) : List KL → List KL
  | [] => [x]
  | y :: ys => if normLt y x then y :: ins x ys else x :: y :: ys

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
    match s % 6 with
    | 0 => (.zero, s)
    | 1 => (.param (s / 7 % 3), s)
    | 2 => let (a, s) := genLevel d s; (.succ a, s)
    | 3 => let (a, s) := genLevel d s; let (b, s) := genLevel d s; (.max a b, s)
    | 4 => let (a, s) := genLevel d s; let (b, s) := genLevel d s; (.imax a b, s)
    | _ => let (a, s) := genLevel d s; (.succ (.succ a), s)

def kernelAccepts (i : Nat) (R F : KL) : MetaM (Bool × String) := do
  let us := [`u0, `u1, `u2]
  let T := Name.mkSimple s!"DiffT{i}"
  let X := mkSort (toLean F)
  let ty := mkForall `X .default X (mkSort (toLean R))
  let lvls := us.map Lean.Level.param
  -- mk : (X : Sort F) → X → T X
  let ctorTy := mkForall `X .default X
    (mkForall `x .default (.bvar 0) (mkApp (mkConst T lvls) (.bvar 1)))
  let decl := Declaration.inductDecl us 1
    [{ name := T, type := ty, ctors := [{ name := T ++ `mk, type := ctorTy }] }] false
  try
    addDecl decl
    pure (true, "")
  catch e => pure (false, toString (← e.toMessageData.toString))

def runDiff : MetaM Unit := do
  let mut s := 777
  let mut tested := 0
  let mut accepted := 0
  let mut bad := 0
  let mut other := 0
  for i in [0:3000] do
    let (R, s1) := genLevel 3 s
    let (F, s2) := genLevel 3 s1
    s := s2
    unless isNotZero R do continue
    tested := tested + 1
    let (k, msg) ← kernelAccepts i R F
    let m := isGeq isort 64 R F
    if k then accepted := accepted + 1
    if !k && !(msg.splitOn "too big").length > 1 then
      other := other + 1
      continue
    if k != m then
      bad := bad + 1
      if bad ≤ 10 then IO.println s!"disagree: kernel {k}, mirror {m}: R = {toLean R}, F = {toLean F}; kernel says: {msg.take 160}"
  IO.println s!"tested {tested}, kernel accepted {accepted}, rejected before is_geq {other}, is_geq disagreements {bad}"

#eval runDiff
