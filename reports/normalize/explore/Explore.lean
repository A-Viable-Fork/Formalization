/-
Exploratory search behind reports/2026-10-02-normalize-completeness.md. Compiled (see
lakefile.toml) so that it reaches sizes the interpreted test cannot. Three normalizers:
`norm0` (pin mirror), `norm1` (patch B: an imax whose right side is never zero is normalized as a
max; the literal reading of #12747) and `norm2` (patch A: a max returned by mk_imax is
renormalized; fuel version). `normalizeP` is patch A written structurally, the form the C++ diff
and Blueprint.Kernel.LevelNormalizeComplete.normalizePatched use; `same` checks it equals `norm2`.
The oracle is the one justified in tests/LevelNormalizeComplete.lean. Logs: ../search-*.log.
-/
import Formalization
import Std.Data.HashMap
open Formalization.Kernel.Level (Level eval isNotZero)
open Formalization.Kernel.LevelGeq

deriving instance Hashable for Level
deriving instance Ord for Level

def isort (xs : List Level) : List Level :=
  xs.foldr (fun x acc => ins x acc) []
where ins (x : Level) : List Level → List Level
  | [] => [x]
  | y :: ys => if normLt y x then y :: ins x ys else x :: y :: ys

def norm0 (l : Level) : Level := normalize isort l

/-- Patched normalize: an imax whose right side is never zero is normalized as a max. -/
def normP : Nat → Level → Level
  | 0, l => l
  | f + 1, l =>
    let (r, k) := toOffset l
    match r with
    | .imax a b =>
      if isNotZero b then normP f (mkSuccN (.max a b) k)
      else mkSuccN (mkImax (normP f a) (normP f b)) k
    | .max a b =>
      let args := isort ((maxArgs (.max a b)).flatMap (fun x => maxArgs (normP f x)))
      mkMaxList ((dedup (dropExplicit args)).map (mkSuccN · k))
    | _ => l

/-- Patch A: renormalize whenever mk_imax returns a max. -/
def normA : Nat → Level → Level
  | 0, l => l
  | f + 1, l =>
    let (r, k) := toOffset l
    match r with
    | .imax a b =>
      let m := mkImax (normA f a) (normA f b)
      match m with
      | .max .. => normA f (mkSuccN m k)
      | _ => mkSuccN m k
    | .max a b =>
      let args := isort ((maxArgs (.max a b)).flatMap (fun x => maxArgs (normA f x)))
      mkMaxList ((dedup (dropExplicit args)).map (mkSuccN · k))
    | _ => l

def maxCore (sort : List Level → List Level) (args : List Level) (k : Nat) : Level :=
  mkMaxList ((dedup (dropExplicit (sort args))).map (mkSuccN · k))

def normalizeP (sort : List Level → List Level) (l : Level) : Level :=
  match _h : (toOffset l).1 with
  | .imax a b =>
    match mkImax (normalizeP sort a) (normalizeP sort b) with
    | m@(.max ..) => maxCore sort (maxArgs m) (toOffset l).2
    | m => mkSuccN m (toOffset l).2
  | .max a b =>
    maxCore sort ((maxArgs (.max a b)).attach.flatMap
      (fun x => maxArgs (normalizeP sort x.1))) (toOffset l).2
  | _ => l
termination_by sizeOf l
decreasing_by
  all_goals
    have hl := sizeOf_toOffset_fst l
    rw [_h] at hl
  · exact Nat.lt_of_lt_of_le (sz_imax_l _ _) hl
  · exact Nat.lt_of_lt_of_le (sz_imax_r _ _) hl
  · have hx := x.2
    simp only [maxArgs, List.mem_append] at hx
    cases hx with
    | inl hx => exact Nat.lt_of_le_of_lt (sizeOf_mem_maxArgs hx) (Nat.lt_of_lt_of_le (sz_max_l _ _) hl)
    | inr hx => exact Nat.lt_of_le_of_lt (sizeOf_mem_maxArgs hx) (Nat.lt_of_lt_of_le (sz_max_r _ _) hl)

def size : Level → Nat
  | .zero | .param _ => 1
  | .succ l => size l + 1
  | .max a b | .imax a b => size a + size b + 1

def norm1 (l : Level) : Level := normP 64 l
def norm2 (l : Level) : Level := normA 64 l

def numParams := 2
def leaves (np : Nat) : List Level := .zero :: (List.range np).map .param

/-- All levels of exactly size n. -/
partial def enumAll (np : Nat) (maxN : Nat) : Array (Array Level) := Id.run do
  let mut t : Array (Array Level) := #[#[], (leaves np).toArray]
  for n in [2:maxN+1] do
    let mut cur : Array Level := #[]
    for a in t[n-1]! do cur := cur.push (.succ a)
    for i in [1:n-1] do
      let j := n - 1 - i
      for a in t[i]! do
        for b in t[j]! do
          cur := cur.push (.max a b)
          cur := cur.push (.imax a b)
    t := t.push cur
  return t

/-- Values on {0,1,B}^np. -/
def fingerprint (np B : Nat) (l : Level) : List Nat := Id.run do
  let vals := [0, 1, B]
  let mut asgs : List (List Nat) := [[]]
  for _ in [0:np] do
    asgs := asgs.flatMap (fun a => vals.map (· :: a))
  return asgs.map (fun a => eval (fun i => a.getD i 0) l)

partial def toS : Level → String
  | .zero => "0"
  | .param i => s!"u{i}"
  | l@(.succ _) =>
    let (b, k) := toOffset l
    match b with
    | .zero => s!"{k}"
    | _ => s!"{toS b}+{k}"
  | .max a b => s!"(max {toS a} {toS b})"
  | .imax a b => s!"(imax {toS a} {toS b})"

def run (np maxN : Nat) (nf : Level → Level) (label : String) (show_ : Nat) : IO Unit := do
  let t := enumAll np maxN
  let B := maxN + 2
  -- fingerprint → (normal form → smallest level)
  let mut m : Std.HashMap (List Nat) (Std.HashMap Level Level) := {}
  let mut count := 0
  let mut nonIdem := 0
  for n in [1:maxN+1] do
    for l in t[n]! do
      count := count + 1
      let f := fingerprint np B l
      let v := nf l
      if nf v != v then nonIdem := nonIdem + 1
      let inner := m.getD f {}
      unless inner.contains v do
        m := m.insert f (inner.insert v l)
  let mut bad : Array (Level × Level × Level × Level) := #[]
  let mut badClasses := 0
  for (_, inner) in m do
    if inner.size > 1 then
      badClasses := badClasses + 1
      let reps := inner.toArray
      -- pair each non-first rep with the smallest-size rep
      let sorted := reps.qsort (fun x y => size x.2 < size y.2)
      let (n0, l0) := sorted[0]!
      for (n1, l1) in sorted[1:] do
        bad := bad.push (l0, l1, n0, n1)
  IO.println s!"[{label}] np={np} size≤{maxN}: levels {count}, semantic classes {m.size}, classes with >1 normal form {badClasses}, normal forms not idempotent {nonIdem}"
  let badS := bad.qsort (fun x y => size x.1 + size x.2.1 < size y.1 + size y.2.1)
  for (a, b, na, nb) in badS[0:show_] do
    IO.println s!"  {toS a}  ==  {toS b}    nf: {toS na}  |  {toS nb}"

def hasImax : Level → Bool
  | .imax .. => true
  | .succ l => hasImax l
  | .max a b => hasImax a || hasImax b
  | _ => false

def next (s : Nat) : Nat := (s * 6364136223846793005 + 1442695040888963407) % 2^64

def genLevel (np : Nat) : Nat → Nat → Level × Nat
  | 0, s => let s := next s; (if s % 3 == 0 then .zero else .param (s / 7 % np), s)
  | d + 1, s =>
    let s := next s
    match s % 7 with
    | 0 => (.zero, s)
    | 1 => (.param (s / 7 % np), s)
    | 2 => let (a, s) := genLevel np d s; (.succ a, s)
    | 3 | 4 => let (a, s) := genLevel np d s; let (b, s) := genLevel np d s; (.max a b, s)
    | _ => let (a, s) := genLevel np d s; let (b, s) := genLevel np d s; (.imax a b, s)

def statsOn (label : String) (np B : Nat) (levels : Array Level) (detail : Bool) : IO Unit := do
  let nfs : Array (String × (Level → Level)) := #[("pin", norm0), ("B", norm1), ("A", norm2)]
  let mut ms : Array (Std.HashMap (List Nat) (Std.HashMap Level Level)) := #[{}, {}, {}]
  let mut ni : Array Nat := #[0, 0, 0]
  for l in levels do
    let f := fingerprint np B l
    for i in [0:3] do
      let v := nfs[i]!.2 l
      if nfs[i]!.2 v != v then ni := ni.modify i (· + 1)
      let inner := ms[i]!.getD f {}
      unless inner.contains v do ms := ms.modify i (·.insert f (inner.insert v l))
  let inc (i : Nat) (f : List Nat) : Bool := (ms[i]!.getD f {}).size > 1
  let mut c := #[0, 0, 0]
  let mut fixedB := 0
  let mut fixedAonly := 0
  let mut freePairs := #[0, 0, 0]
  let mut oneFree := #[0, 0, 0]
  for (f, _) in ms[0]! do
    for i in [0:3] do
      if inc i f then
        c := c.modify i (· + 1)
        let nfl := (ms[i]!.getD f {}).toArray.map (·.1)
        let free := nfl.filter (fun x => !hasImax x)
        if free.size ≥ 2 then
          freePairs := freePairs.modify i (· + 1)
          if detail && i == 2 then IO.println s!"  imax-free pair under A: {free.map toS}"
        else if free.size == 1 then oneFree := oneFree.modify i (· + 1)
    if inc 0 f && !inc 1 f then fixedB := fixedB + 1
    if inc 0 f && inc 1 f && !inc 2 f then fixedAonly := fixedAonly + 1
  IO.println s!"[{label}] np={np}: levels {levels.size}, semantic classes {ms[0]!.size}"
  for i in [0:3] do
    IO.println s!"  {nfs[i]!.1}: incomplete classes {c[i]!} (≥2 imax-free normal forms {freePairs[i]!}, exactly one {oneFree[i]!}), non-idempotent levels {ni[i]!}"
  IO.println s!"  pin classes closed by patch B {fixedB}, closed only by patch A {fixedAonly}"
  -- antisymmetry of is_geq as a fallback, on pairs of distinct normal-form representatives
  for i in (if detail then [0, 1, 2] else []) do
    let mut pairs := 0
    let mut closed := 0
    let mut shown := 0
    for (_, inner) in ms[i]! do
      if inner.size > 1 then
        let reps := inner.toArray.map (·.2)
        for x in reps do
          for y in reps do
            if x != y then
              pairs := pairs + 1
              if isGeq isort 64 x y && isGeq isort 64 y x then closed := closed + 1
              else if detail && i == 2 && shown < 6 then
                shown := shown + 1
                IO.println s!"    is_geq misses: {toS x} vs {toS y}: {isGeq isort 64 x y} {isGeq isort 64 y x}"
    IO.println s!"  {nfs[i]!.1}: ordered pairs of distinct normal forms {pairs}, identified by is_geq both ways {closed}"

def substZ (z : Nat → Bool) : Level → Level
  | .param p => if z p then .zero else .succ (.param p)
  | .succ l => .succ (substZ z l)
  | .max a b => .max (substZ z a) (substZ z b)
  | .imax a b => .imax (substZ z a) (substZ z b)
  | .zero => .zero

/-- Case-split signature: patched normal forms over every zero pattern. -/
def caseSig (np : Nat) (l : Level) : List Level :=
  (List.range (2 ^ np)).map (fun m => norm2 (substZ (fun p => (m >>> p) % 2 == 1) l))

def checkCaseSplit (label : String) (np B : Nat) (levels : Array Level) : IO Unit := do
  let mut bySem : Std.HashMap (List Nat) (List Level) := {}
  let mut bySig : Std.HashMap (List Level) (List Nat) := {}
  let mut bad := 0
  let mut imaxLeft := 0
  for l in levels do
    let f := fingerprint np B l
    let s := caseSig np l
    if s.any hasImax then imaxLeft := imaxLeft + 1
    match bySem.get? f with
    | some s' => if s' != s then
        bad := bad + 1
        if bad ≤ 5 then IO.println s!"  split misses: {toS l}"
    | none => bySem := bySem.insert f s
    match bySig.get? s with
    | some f' => if f' != f then
        bad := bad + 1
        if bad ≤ 5 then IO.println s!"  split unsound?: {toS l}"
    | none => bySig := bySig.insert s f
  IO.println s!"[{label}] case split: levels {levels.size}, classes {bySem.size}, signatures {bySig.size}, disagreements with the oracle {bad}, split normal forms still holding imax {imaxLeft}"

def statsEnum (np maxN : Nat) : IO Unit := do
  let t := enumAll np maxN
  statsOn s!"exhaustive size≤{maxN}" np (maxN + 2) (t.foldl (· ++ ·) #[]) true

def statsRand (np depth count seed : Nat) : IO Unit := do
  let mut s := seed
  let mut ls : Array Level := #[]
  while ls.size < count do
    let (l, s') := genLevel np depth s
    s := s'
    if size l ≤ 198 then ls := ls.push l
  statsOn s!"random depth {depth}" np 200 ls false

