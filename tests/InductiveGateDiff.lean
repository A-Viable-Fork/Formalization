/-
Differential test: the universe-gate mirrors of inductive.cpp (Formalization/Kernel/InductiveElim.lean)
against the compiled kernel.

Every declaration of an inductive family `T.{u} : (i : Nat)^k → Sort r` is enumerated, for the
result levels `0`, `u`, `1`, `imax 1 0` and `max 0 0`, one type or a mutual pair (the second
type empty), zero to two constructors, each with zero to two fields drawn from `True` (a proof,
level 0), `Nat` (level 1), `PUnit.{u}` (level `u`) and a `Nat` field that is the result's index
(`k = 1` when one occurs). Each goes straight to the kernel (`Kernel.Environment.addDecl`).

Observed, and compared with the mirrors on the `Shape` the kernel would compute:
* rejection with "is too big for the corresponding inductive datatype" against `fieldLevelOk`
  failing on some field (the field-universe test of `check_constructors`);
* on accepted declarations, whether `T.rec` has an extra universe parameter (large elimination)
  against `elimOnlyAtZero = false`, and `RecursorVal.k` against `kTarget`.

Two wrong gates measure what the test can see: K with the syntactic `is_zero` in place of
`normalizes_to_zero`, and large elimination that ignores whether a field occurs in the result.

Run: `lake env lean tests/InductiveGateDiff.lean`.
-/
import Lean
import Formalization
open Lean
open Formalization.Kernel.InductiveElim
open Formalization.Kernel.LevelGeq (isGeq normLt)
abbrev KL := Formalization.Kernel.Level.Level

set_option maxHeartbeats 0

def isort (xs : List KL) : List KL :=
  xs.foldr (fun x acc => ins x acc) []
where ins (x : KL) : List KL → List KL
  | [] => [x]
  | y :: ys => if normLt y x then y :: ins x ys else x :: y :: ys

/-- Field kinds: a proof, a `Nat`, a `PUnit.{u}`, a `Nat` that is the result's index. -/
inductive FK | prf | nat | punit | idx
  deriving Repr, BEq

def fieldType (u : Lean.Level) : FK → Lean.Expr
  | .prf => .const ``True []
  | .nat | .idx => .const ``Nat []
  | .punit => .const ``PUnit [u]

def fieldLevel : FK → KL
  | .prf => .zero
  | .nat | .idx => .succ .zero
  | .punit => .param 0

def results : List (Lean.Level × KL) :=
  [(.zero, .zero), (.param `u, .param 0), (.succ .zero, .succ .zero),
   (.imax (.succ .zero) .zero, .imax (.succ .zero) .zero), (.max .zero .zero, .max .zero .zero)]

def fieldLists : List (List FK) :=
  [[]] ++ [FK.prf, .nat, .punit, .idx].map (fun a => [a]) ++
    ([FK.prf, .nat, .punit, .idx].flatMap fun a => [FK.prf, .nat, .punit, .idx].map fun b => [a, b])

def ctorLists : List (List (List FK)) :=
  [[]] ++ fieldLists.map (fun a => [a]) ++ (fieldLists.flatMap fun a => fieldLists.map fun b => [a, b])

/-- Position of the first index field of a constructor, if any. -/
def idxPos (fs : List FK) : Option Nat := fs.findIdx? (· == .idx)

def mkCtorType (T : Name) (u : Lean.Level) (hasIdx : Bool) (fs : List FK) : Lean.Expr :=
  let n := fs.length
  let res := match hasIdx, idxPos fs with
    | false, _ => Lean.Expr.const T [u]
    | true, some j => .app (.const T [u]) (.bvar (n - 1 - j))
    | true, none => .app (.const T [u]) (.const ``Nat.zero [])
  fs.foldr (fun f acc => .forallE `x (fieldType u f) acc .default) res

def shapeOf (r : KL) (ntypes : Nat) (cs : List (List FK)) : Shape :=
  { resultLevel := r, ntypes,
    ctors := cs.map fun fs => ⟨fs.mapIdx fun i f => ⟨fieldLevel f, idxPos fs == some i⟩⟩ }

/-- Wrong K gate: syntactic zero. -/
def kSyntactic (s : Shape) : Bool :=
  s.ntypes == 1 && (match s.resultLevel with | .zero => true | _ => false) &&
    match s.ctors with | [c] => c.fields.isEmpty | _ => false

/-- Wrong large-elimination gate: a field in the result does not help. -/
def elimNoResult (s : Shape) : Bool :=
  elimOnlyAtZero { s with ctors := s.ctors.map fun c => ⟨c.fields.map fun f => { f with inResult := false }⟩ }

def tooBig (e : Kernel.Exception) : Bool :=
  match e with
  | .other msg => (msg.splitOn "is too big").length > 1
  | _ => false

def run : CoreM Unit := do
  let env0 := (← getEnv).toKernelEnv
  let u : Lean.Level := .param `u
  let mut n := 0
  let mut accepted := 0
  let mut sizeBad := 0
  let mut elimBad := 0
  let mut kBad := 0
  let mut large := 0
  let mut kCount := 0
  let mut tooBigCount := 0
  let mut otherRej := 0
  let mut kSynCaught := 0
  let mut elimNoResCaught := 0
  for (rl, rk) in results do
    for ntypes in [1, 2] do
      for cs in ctorLists do
        n := n + 1
        let T := Name.mkSimple s!"IG{n}"
        let T2 := Name.mkSimple s!"IG{n}b"
        let hasIdx := cs.any fun fs => fs.contains .idx
        let ty : Lean.Expr := if hasIdx then .forallE `i (.const ``Nat []) (.sort rl) .default else .sort rl
        let ctors : List Constructor := cs.mapIdx fun i fs =>
          { name := T ++ Name.mkSimple s!"c{i}", type := mkCtorType T u hasIdx fs }
        let types : List InductiveType := [{ name := T, type := ty, ctors }] ++
          (if ntypes == 2 then [{ name := T2, type := ty, ctors := [] }] else [])
        let decl := Declaration.inductDecl [`u] 0 types false
        let s := shapeOf rk ntypes cs
        let fieldsOk := cs.all fun fs => fs.all fun f => fieldLevelOk isort 64 rk (fieldLevel f)
        match env0.addDecl {} decl with
        | .error e =>
          if tooBig e then tooBigCount := tooBigCount + 1 else otherRej := otherRej + 1
          if tooBig e == fieldsOk then
            sizeBad := sizeBad + 1
            if sizeBad ≤ 5 then IO.println s!"field-universe disagreement on {repr cs} at {rl}"
        | .ok env =>
          accepted := accepted + 1
          unless fieldsOk do
            sizeBad := sizeBad + 1
            if sizeBad ≤ 5 then IO.println s!"accepted, mirror rejects a field: {repr cs} at {rl}"
          match env.find? (T ++ `rec) with
          | some (.recInfo rv) =>
            let isLarge := rv.levelParams.length > 1
            if isLarge then large := large + 1
            if rv.k then kCount := kCount + 1
            if isLarge != !elimOnlyAtZero s then
              elimBad := elimBad + 1
              if elimBad ≤ 5 then IO.println s!"large-elimination disagreement on {repr cs} at {rl}, {ntypes} types"
            if rv.k != kTarget s then
              kBad := kBad + 1
              if kBad ≤ 5 then IO.println s!"K disagreement on {repr cs} at {rl}, {ntypes} types"
            if rv.k != kSyntactic s then kSynCaught := kSynCaught + 1
            if isLarge != !elimNoResult s then elimNoResCaught := elimNoResCaught + 1
          | _ => IO.println s!"no recursor for {T}"
  IO.println s!"declarations {n}, accepted {accepted}, rejected too big {tooBigCount}, rejected otherwise {otherRej}"
  IO.println s!"accepted: large elimination {large}, K targets {kCount}"
  IO.println s!"field-universe disagreements {sizeBad}, large-elimination disagreements {elimBad}, K disagreements {kBad}"
  IO.println s!"wrong gates caught: syntactic-zero K {kSynCaught}, result-blind elimination {elimNoResCaught}"

#eval run
