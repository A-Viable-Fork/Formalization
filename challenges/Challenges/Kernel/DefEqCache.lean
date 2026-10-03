/-
Challenge for Formalization/Kernel/DefEqCache.lean (#14806, the definitional-equality caches in
type_checker.cpp at 470d5ce; drafted for TB-K-DEFEQ).

Written by hand. The claims: after any sequence of stores, a lookup answers true iff the pair was
stored in either order (`lookup_storeAll`); lookups are symmetric (`lookup_symm`) and depend only
on the set of pairs stored (`lookup_storeAll_congr`); with a symmetric oracle for the uncached part
of `is_def_eq`, every query in every sequence is answered as the oracle answers it (`runDefEq_eq`).
Non-degeneracy, on the pre-fix union-find (`equiv_manager` at v4.33.0): it answers a pair never
stored (`preFix_closure`) and the same query differently in two orders (`preFix_order`), where the
fixed cache does not (`fixed_order`); the example oracle is symmetric (`exD_symm`). No definition
holes.
-/
namespace Formalization.Kernel.DefEqCache

section Fixed

variable {α : Type} [DecidableEq α]

abbrev PairSet (α : Type) := List (α × α)

def mem : PairSet α → α × α → Bool
  | [], _ => false
  | q :: S, p => decide (q = p) || mem S p

def insert (S : PairSet α) (p : α × α) : PairSet α := if mem S p = true then S else p :: S

def lookup (h : α → Nat) (S : PairSet α) (t s : α) : Bool :=
  if h t < h s then mem S (t, s)
  else if h s < h t then mem S (s, t)
  else mem S (t, s) || mem S (s, t)

def store (h : α → Nat) (S : PairSet α) (t s : α) : PairSet α :=
  if h t ≤ h s then insert S (t, s) else insert S (s, t)

def storeAll (h : α → Nat) : PairSet α → List (α × α) → PairSet α
  | S, [] => S
  | S, (t, s) :: ops => storeAll h (store h S t s) ops

theorem lookup_storeAll (h : α → Nat) (ops : List (α × α)) (t s : α) :
    lookup h (storeAll h [] ops) t s = true ↔ ∃ q ∈ ops, q = (t, s) ∨ q = (s, t) := sorry

theorem lookup_symm (h : α → Nat) (S : PairSet α) (t s : α) : lookup h S t s = lookup h S s t := sorry

theorem lookup_storeAll_congr (h : α → Nat) {ops₁ ops₂ : List (α × α)}
    (hops : ∀ q, q ∈ ops₁ ↔ q ∈ ops₂) (t s : α) :
    lookup h (storeAll h [] ops₁) t s = lookup h (storeAll h [] ops₂) t s := sorry

def defEq (h : α → Nat) (D : α → α → Bool) (S : PairSet α) (t s : α) : Bool × PairSet α :=
  let r := decide (t = s) || lookup h S t s || D t s
  (r, if r = true then store h S t s else S)

def runDefEq (h : α → Nat) (D : α → α → Bool) : PairSet α → List (α × α) → List Bool
  | _, [] => []
  | S, (t, s) :: qs => (defEq h D S t s).1 :: runDefEq h D (defEq h D S t s).2 qs

theorem runDefEq_eq (h : α → Nat) (D : α → α → Bool) (hD : ∀ t s, D t s = D s t)
    (qs : List (α × α)) :
    runDefEq h D [] qs = qs.map (fun q => decide (q.1 = q.2) || D q.1 q.2) := sorry

end Fixed

section PreFix

variable {α : Type} [DecidableEq α]

structure Node where
  parent : Nat
  rank : Nat
  deriving DecidableEq, Repr

structure EquivManager (α : Type) where
  nodes : List Node
  toNode : List (α × Nat)

def findNode : List (α × Nat) → α → Option Nat
  | [], _ => none
  | (b, n) :: m, a => if b = a then some n else findNode m a

def findRoot (nodes : List Node) : Nat → Nat → Nat
  | 0, n => n
  | fuel + 1, n =>
    let p := (nodes.getD n ⟨n, 0⟩).parent
    if p = n then p else findRoot nodes fuel p

def root (m : EquivManager α) (n : Nat) : Nat := findRoot m.nodes m.nodes.length n

def toNode (m : EquivManager α) (e : α) : Nat × EquivManager α :=
  match findNode m.toNode e with
  | some n => (n, m)
  | none => (m.nodes.length, ⟨m.nodes ++ [⟨m.nodes.length, 0⟩], (e, m.nodes.length) :: m.toNode⟩)

def merge (m : EquivManager α) (n1 n2 : Nat) : EquivManager α :=
  let r1 := root m n1
  let r2 := root m n2
  if r1 = r2 then m
  else
    let k1 := (m.nodes.getD r1 ⟨r1, 0⟩).rank
    let k2 := (m.nodes.getD r2 ⟨r2, 0⟩).rank
    if k1 < k2 then ⟨m.nodes.set r1 ⟨r2, k1⟩, m.toNode⟩
    else if k2 < k1 then ⟨m.nodes.set r2 ⟨r1, k2⟩, m.toNode⟩
    else ⟨(m.nodes.set r2 ⟨r1, k2⟩).set r1 ⟨r1, k1 + 1⟩, m.toNode⟩

def addEquiv (m : EquivManager α) (a b : α) : EquivManager α :=
  let (n1, m) := toNode m a
  let (n2, m) := toNode m b
  merge m n1 n2

def isEquiv (eqp : α → α → Bool) (bvarIdx : α → Option Nat) (structural : α → α → Bool)
    (useHash : Bool) (h : α → Nat) (m : EquivManager α) (a b : α) : Bool × EquivManager α :=
  if eqp a b then (true, m)
  else if useHash && h a != h b then (false, m)
  else match bvarIdx a, bvarIdx b with
    | some i, some j => (decide (i = j), m)
    | _, _ =>
      let (n1, m) := toNode m a
      let (n2, m) := toNode m b
      if root m n1 = root m n2 then (true, m)
      else if structural a b then (true, merge m (root m n1) (root m n2))
      else (false, m)

def defEqPre (eqp : α → α → Bool) (bvarIdx : α → Option Nat) (structural : α → α → Bool)
    (useHash : Bool) (h : α → Nat) (D : α → α → Bool) (m : EquivManager α) (t s : α) :
    Bool × EquivManager α :=
  let (q, m) := isEquiv eqp bvarIdx structural useHash h m t s
  let r := q || D t s
  (r, if r = true then addEquiv m t s else m)

def runDefEqPre (eqp : α → α → Bool) (bvarIdx : α → Option Nat) (structural : α → α → Bool)
    (useHash : Bool) (h : α → Nat) (D : α → α → Bool) :
    EquivManager α → List (α × α) → List Bool
  | _, [] => []
  | m, (t, s) :: qs =>
    (defEqPre eqp bvarIdx structural useHash h D m t s).1 ::
      runDefEqPre eqp bvarIdx structural useHash h D (defEqPre eqp bvarIdx structural useHash h D m t s).2 qs

end PreFix

def exD (a b : Nat) : Bool :=
  decide (a = b) || decide (a + b = 1) || (decide (a + b = 3) && decide (a * b = 2))

def exEmpty : EquivManager Nat := ⟨[], []⟩

theorem preFix_closure :
    (isEquiv (fun _ _ => false) (fun _ => none) (fun a b => decide (a = b)) false (fun n => n)
      (addEquiv (addEquiv exEmpty 0 1) 1 2) 0 2).1 = true ∧ exD 0 2 = false := sorry

theorem preFix_order :
    runDefEqPre (fun _ _ => false) (fun _ => none) (fun a b => decide (a = b)) true (fun _ => 0) exD
        exEmpty [(0, 2), (0, 1), (1, 2)] = [false, true, true] ∧
    runDefEqPre (fun _ _ => false) (fun _ => none) (fun a b => decide (a = b)) true (fun _ => 0) exD
        exEmpty [(0, 1), (1, 2), (0, 2)] = [true, true, true] := sorry

theorem fixed_order :
    runDefEq (fun _ => 0) exD [] [(0, 1), (1, 2), (0, 2)] = [true, true, false] := sorry

theorem exD_symm (a b : Nat) : exD a b = exD b a := sorry

end Formalization.Kernel.DefEqCache

