/-
Differential test: the `normalizes_to_zero` and `is_not_zero` mirrors (Formalization/Kernel/Level.lean)
against the compiled kernel. TB-K-LEVEL's residual says the mirror matches the C++ by reading only;
this checks it on the kernel's own decisions. Two probes, each sent straight to the kernel without
the elaborator, with asynchronous checking off:

* `normalizes_to_zero`. For a random level L over parameters u0, u1, u2, add an axiom `P : Sort L`, an
  axiom `p : P`, and a theorem `t : P := p`. `add_theorem` accepts the theorem iff `is_prop(P)`,
  which at the pin is `normalizes_to_zero(L)` (environment.cpp:201, type_checker.cpp:388).
* `is_not_zero`. Add `inductive T : Sort L | a : T | b : T`. With two constructors, the recursor
  eliminates into every universe iff `is_not_zero(L)` (inductive.cpp:292 and 522), and then `T.rec`
  carries one more universe parameter than `T`.

The mirrors' answers are compared with the kernel's. Run: `lake env lean tests/LevelPredDiff.lean`.
-/
import Lean
import Formalization
open Lean Meta
open Formalization.Kernel.Level (normalizesToZero isNotZero)

set_option Elab.async false

abbrev KL := Formalization.Kernel.Level.Level

def toLean : KL → Lean.Level
  | .zero => .zero
  | .succ l => .succ (toLean l)
  | .max a b => .max (toLean a) (toLean b)
  | .imax a b => .imax (toLean a) (toLean b)
  | .param n => .param (Name.mkSimple s!"u{n}")

def next (s : Nat) : Nat := (s * 6364136223846793005 + 1442695040888963407) % 2^64

/-- Random levels, weighted toward `zero`, `imax` and `max`, where the two predicates disagree with
syntax. -/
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

/-- The kernel's `normalizes_to_zero(L)`, read off `add_theorem`. -/
def kernelZero (i : Nat) (L : KL) : MetaM Bool := do
  let P := Name.mkSimple s!"DiffP{i}"
  let p := Name.mkSimple s!"diffp{i}"
  let t := Name.mkSimple s!"difft{i}"
  addDecl (.axiomDecl { name := P, levelParams := us, type := mkSort (toLean L), isUnsafe := false })
  addDecl (.axiomDecl { name := p, levelParams := us, type := mkConst P lvls, isUnsafe := false })
  try
    addDecl (.thmDecl { name := t, levelParams := us, type := mkConst P lvls, value := mkConst p lvls })
    pure true
  catch _ => pure false

/-- The kernel's `is_not_zero(L)`, read off the recursor's universe parameters. -/
def kernelNotZero (i : Nat) (L : KL) : MetaM Bool := do
  let T := Name.mkSimple s!"DiffT{i}"
  let c : Expr := mkConst T lvls
  addDecl (.inductDecl us 0
    [{ name := T, type := mkSort (toLean L),
       ctors := [{ name := T ++ `a, type := c }, { name := T ++ `b, type := c }] }] false)
  let some info := (← getEnv).find? (T ++ `rec) | throwError "no recursor for {T}"
  pure (info.levelParams.length == us.length + 1)

/-- Hand-picked levels: the cases behind #14613 (`imax 1 0`) and the `max` case of `isNotZero_iff`. -/
def fixed : List KL :=
  let one : KL := .succ .zero
  let u : KL := .param 0
  [.zero, one, u, .imax one .zero, .imax u .zero, .imax .zero u, .max .zero (.imax u .zero),
   .max u one, .max u .zero, .imax u one, .imax one u, .max (.imax u .zero) (.imax one .zero),
   .succ (.imax u .zero), .imax (.max u one) (.max .zero .zero)]

def runDiff : MetaM Unit := do
  let mut s := 4242
  let mut cases : Array KL := fixed.toArray
  for _ in [0:1500] do
    let (L, s') := genLevel 4 s
    s := s'
    cases := cases.push L
  let mut zeroYes := 0
  let mut notZeroYes := 0
  let mut bad := 0
  for i in [0:cases.size] do
    let L := cases[i]!
    let kz ← kernelZero i L
    let knz ← kernelNotZero i L
    if kz then zeroYes := zeroYes + 1
    if knz then notZeroYes := notZeroYes + 1
    if kz != normalizesToZero L || knz != isNotZero L then
      bad := bad + 1
      if bad ≤ 10 then
        IO.println s!"disagree on {toLean L}: normalizes_to_zero kernel {kz} mirror {normalizesToZero L}; is_not_zero kernel {knz} mirror {isNotZero L}"
  IO.println s!"levels {cases.size}, kernel zero {zeroYes}, kernel not-zero {notZeroYes}, predicate disagreements {bad}"

#eval runDiff
