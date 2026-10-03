/-
Differential test: the cached-data and `operator==` mirrors (Formalization/Kernel/LevelData.lean)
against the compiled code.

Data. Random `Lean.Level` values over parameters u0..u3 and metavariables m0..m2 are built with
the compiled constructors, the same ones the kernel calls through `lean_level_mk_succ` and the
rest, so their computed field is packed by the C++ `lean_level_mk_data`. The whole 64-bit word
`Level.data` is compared with the mirror `data`, run with the runtime's own `mixHash` and name
hashes; so are the four accessors the kernel exports (`lean_level_hash`, `lean_level_depth`,
`lean_level_has_param`, `lean_level_has_mvar`) and the exactness claims (flags against
occurrence, depth against structural depth).

Equality. `Level.beq` is `@[extern "lean_level_eq"]`, which is the C++ `operator==`. It is
compared with structural equality and with the mirror `levelEq` on four kinds of pair: random,
an equal level rebuilt as separate objects, a one-leaf mutation, and pairs with equal 32-bit
hash and different structure, found by bucketing 600,000 random levels by kind and hash. The last kind
passes the kind and hash shortcuts, so the C++ must answer from the structure.

Three wrong mirrors measure what the test can see: an untruncated hash (no `(uint32_t)`), depth
read as the succ offset, and `operator==` answering from kind and hash alone.

`is_lt` is not tested: no function in src/kernel calls it and no `@[extern]` binds it, so no
FFI path reaches it. Run: `lake env lean tests/LevelDataDiff.lean`.
-/
import Lean
import Formalization
open Lean
open Formalization.Kernel.LevelData

set_option Elab.async false
set_option maxRecDepth 100000

def pName (n : Nat) : Name := Name.mkSimple s!"u{n}"
def mName (n : Nat) : LMVarId := ⟨Name.mkSimple s!"m{n}"⟩

def toLean : LevelM → Lean.Level
  | .zero => .zero
  | .succ l => .succ (toLean l)
  | .max a b => .max (toLean a) (toLean b)
  | .imax a b => .imax (toLean a) (toLean b)
  | .param n => .param (pName n)
  | .mvar n => .mvar (mName n)

def idx (prefix_ : String) (n : Name) : Nat :=
  match n with
  | .str .anonymous s => if s.startsWith prefix_ then ((s.drop 1).toNat?).getD 999 else 999
  | _ => 999

def toM : Lean.Level → LevelM
  | .zero => .zero
  | .succ l => .succ (toM l)
  | .max a b => .max (toM a) (toM b)
  | .imax a b => .imax (toM a) (toM b)
  | .param n => .param (idx "u" n)
  | .mvar m => .mvar (idx "m" m.name)

def mix (a b : Nat) : Nat := (mixHash a.toUInt64 b.toUInt64).toNat
def hn (n : Nat) : Nat := (hash (pName n)).toNat
def hm (n : Nat) : Nat := (hash (mName n)).toNat

def next (s : Nat) : Nat := (s * 6364136223846793005 + 1442695040888963407) % 2^64

def genLevel : Nat → Nat → LevelM × Nat
  | 0, s => let s := next s
    (match s % 4 with | 0 => .zero | 1 => .mvar (s / 7 % 3) | _ => .param (s / 7 % 4), s)
  | d + 1, s =>
    let s := next s
    match s % 9 with
    | 0 => (.zero, s)
    | 1 => (.param (s / 7 % 4), s)
    | 2 => (.mvar (s / 7 % 3), s)
    | 3 | 4 => let (a, s) := genLevel d s; (.succ a, s)
    | 5 | 6 => let (a, s) := genLevel d s; let (b, s) := genLevel d s; (.max a b, s)
    | _ => let (a, s) := genLevel d s; let (b, s) := genLevel d s; (.imax a b, s)

/-- Change one leaf (the leftmost), to get a near miss. -/
def mutate : LevelM → LevelM
  | .zero => .succ .zero
  | .param n => .param (n + 1)
  | .mvar n => .param n
  | .succ a => .succ (mutate a)
  | .max a b => .max (mutate a) b
  | .imax a b => .imax (mutate a) b

/-- Wrong mirror: the hash is not truncated to 32 bits before packing. -/
def mkDataWide (h d : Nat) (m p : Bool) : Nat := h + m.toNat * b32 + p.toNat * b33 + d * b40

def dataWide : LevelM → Nat
  | .zero => mkDataWide 2221 0 false false
  | .mvar n => mkDataWide (mix 2237 (hm n)) 0 true false
  | .param n => mkDataWide (mix 2239 (hn n)) 0 false true
  | .succ u => mkDataWide (mix 2243 (dHash (dataWide u))) (dDepth (dataWide u) + 1)
      (dHasMVar (dataWide u)) (dHasParam (dataWide u))
  | .max u v => mkDataWide (mix 2251 (mix (dHash (dataWide u)) (dHash (dataWide v))))
      (Nat.max (dDepth (dataWide u)) (dDepth (dataWide v)) + 1)
      (dHasMVar (dataWide u) || dHasMVar (dataWide v)) (dHasParam (dataWide u) || dHasParam (dataWide v))
  | .imax u v => mkDataWide (mix 2267 (mix (dHash (dataWide u)) (dHash (dataWide v))))
      (Nat.max (dDepth (dataWide u)) (dDepth (dataWide v)) + 1)
      (dHasMVar (dataWide u) || dHasMVar (dataWide v)) (dHasParam (dataWide u) || dHasParam (dataWide v))

/-- Wrong mirror: depth read as the succ offset. -/
def offsetDepth : LevelM → Nat
  | .succ u => offsetDepth u + 1
  | _ => 0

def hashK' (l : LevelM) : Nat := hashK mix hn hm l
def depthK' (l : LevelM) : Nat := depthK mix hn hm l

/-- The mirror `operator==` with the real cached hash and depth; no pointer is shared. -/
def eqMirror (a b : LevelM) : Bool := levelEq hashK' depthK' (fun _ _ => false) a b

/-- Wrong mirror: kind and hash alone. -/
def eqHashOnly (a b : LevelM) : Bool := kindM a == kindM b && hashK' a == hashK' b

def runData : IO Unit := do
  let mut s := 4242
  let mut bad := 0
  let mut exactBad := 0
  let mut wideCaught := 0
  let mut offCaught := 0
  let mut withParam := 0
  let mut withMVar := 0
  let n := 3000
  for _ in [0:n] do
    let (l, s') := genLevel 6 s
    s := s'
    let L := toLean l
    let w : UInt64 := L.data
    let d := data mix hn hm l
    let ok := w.toNat == d && L.hash.toNat == dHash d && L.depth == dDepth d &&
      L.hasParam == dHasParam d && L.hasMVar == dHasMVar d &&
      (Level.hashEx L).toNat == dHash d && (Level.depthEx L).toNat == dDepth d
    if !ok then
      bad := bad + 1
      if bad ≤ 5 then IO.println s!"data disagree on {L}: word {w.toNat}, mirror {d}"
    if !(L.hasParam == occParam l && L.hasMVar == occMVar l && L.depth == sdepth l) then
      exactBad := exactBad + 1
    if occParam l then withParam := withParam + 1
    if occMVar l then withMVar := withMVar + 1
    if w.toNat != dataWide l then wideCaught := wideCaught + 1
    if L.depth != offsetDepth l then offCaught := offCaught + 1
  IO.println s!"levels {n} (with a parameter {withParam}, with a metavariable {withMVar}); wrong mirrors caught: untruncated hash {wideCaught}, offset depth {offCaught}"
  IO.println s!"exactness failures {exactBad}, data disagreements {bad}"

def runEq : IO Unit := do
  let mut s := 777
  let mut pairs : Array (LevelM × LevelM × String) := #[]
  for _ in [0:1000] do
    let (a, s1) := genLevel 4 s
    let (b, s2) := genLevel 4 s1
    s := s2
    pairs := pairs.push (a, b, "random")
    pairs := pairs.push (a, a, "rebuilt")
    pairs := pairs.push (a, mutate a, "mutated")
  -- Hash collisions: equal 32-bit hash, different structure.
  let mut buckets : Std.HashMap (Nat × Nat) LevelM := {}
  let mut collisions := 0
  for _ in [0:600000] do
    let (a, s1) := genLevel 7 s
    s := s1
    let h := (kindM a, hashK' a)
    match buckets[h]? with
    | some b => if b != a then
        pairs := pairs.push (b, a, "collision")
        collisions := collisions + 1
    | none => buckets := buckets.insert h a
  let mut bad := 0
  let mut hashOnlyCaught := 0
  let mut equalCount := 0
  let mut sameDepth := 0
  for (a, b, tag) in pairs do
    -- Two separate builds, so no pointer is shared.
    let A := toLean a
    let B := toLean b
    let cpp := A == B
    let structural := decide (a = b)
    if cpp then equalCount := equalCount + 1
    if cpp != structural || cpp != eqMirror a b then
      bad := bad + 1
      if bad ≤ 5 then IO.println s!"{tag}: operator== {cpp}, structural {structural} on {A} and {B}"
    if tag == "collision" then
      if depthK' a == depthK' b then sameDepth := sameDepth + 1
      if collisions ≤ 3 then IO.println s!"collision: {A} and {B}, hash {hashK' a}, operator== {cpp}"
    if eqHashOnly a b != structural then hashOnlyCaught := hashOnlyCaught + 1
  IO.println s!"pairs {pairs.size} (equal {equalCount}; same kind and hash, different structure {collisions}, of which same depth {sameDepth}); wrong mirror caught: hash-only {hashOnlyCaught}"
  IO.println s!"operator== disagreements {bad}"

#eval runData
#eval runEq
