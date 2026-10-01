/-
Property test for the `is_geq` mirror (Formalization/Kernel/LevelGeq.lean). Not a proof: random levels
over three parameters, random assignments, checking the two floor statements on samples. Run:
`lake env lean tests/LevelGeqProp.lean`.
-/
import Formalization
open Formalization.Kernel.Level (Level eval)
open Formalization.Kernel.LevelGeq

/-- Insertion sort by `normLt`: one sort meeting `SortSpec` if `normLt` is a strict total order. -/
def isort (xs : List Level) : List Level :=
  xs.foldr (fun x acc => ins x acc) []
where ins (x : Level) : List Level → List Level
  | [] => [x]
  | y :: ys => if normLt y x then y :: ins x ys else x :: y :: ys

/-- Linear congruential generator. -/
def next (s : Nat) : Nat := (s * 6364136223846793005 + 1442695040888963407) % 2^64

def genLevel : Nat → Nat → Level × Nat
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

def main : IO Unit := do
  let mut s := 12345
  let mut bad := 0
  let mut geqTrue := 0
  for _ in [0:4000] do
    let (l1, s1) := genLevel 4 s
    let (l2, s2) := genLevel 4 s1
    s := s2
    let n1 := normalize isort l1
    let g := isGeq isort 50 l1 l2
    if g then geqTrue := geqTrue + 1
    for a in [0:4] do
      for b in [0:4] do
        for c in [0:3] do
          let σ : Nat → Nat := fun i => if i == 0 then a else if i == 1 then b else c
          if eval σ n1 != eval σ l1 then
            bad := bad + 1
            if bad ≤ 5 then IO.println s!"normalize changed value: {repr l1} ↦ {repr n1}"
          if g && eval σ l2 > eval σ l1 then
            bad := bad + 1
            if bad ≤ 5 then IO.println s!"isGeq unsound: {repr l1} ≥ {repr l2}"
  IO.println s!"pairs 4000, isGeq true on {geqTrue}, violations {bad}"

#eval main
