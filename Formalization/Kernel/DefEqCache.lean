/-
The definitional-equality caches of the Lean 4 kernel, and the #14806 fix.

Source (src/kernel/type_checker.cpp and type_checker.h at 470d5ce, blob hashes matching
trusted-base/kernel-inventory.json; receipt K059 and pending receipts K125 to K132 and, for the
pre-fix code, K138 to K142, in reports/fixsites/receipts-pending.json).
`is_def_eq` caches its successes and `lazy_delta_reduction_step` its failed argument comparisons in
two `expr_pair_set`s, written and read by four functions (type_checker.cpp:908-944):

* `cache_success(t, s)` / `cache_failure(t, s)` insert the pair in a canonical order: `(t, s)` if
  `hash(t) <= hash(s)`, else `(s, t)`;
* `succeeded_before(t, s)` / `failed_before(t, s)` look up `(t, s)` if `hash(t) < hash(s)`, `(s, t)`
  if `hash(t) > hash(s)`, and both on a tie.

`quick_is_def_eq` answers true on `t == s || succeeded_before(t, s)` (line 803), and `is_def_eq`
calls `cache_success` on every success (line 1211).

The fix (#14806, Lean 4.33.1; ledger BUG-14806: "is_def_eq caching depended on argument order"; the
postmortem, K027: "make kernel is_def_eq caching order-independent"). Up to 4.33.0 the success cache
was an `equiv_manager` (src/kernel/equiv_manager.cpp at v4.33.0): a union-find over terms, where
`add_equiv(t, s)` merges the classes of `t` and `s` and `is_equiv(a, c)` answers true when their
classes coincide. A union-find answers the transitive closure of what was stored. `is_def_eq` is a
sound but incomplete semi-decision procedure and is not transitive (the comment the fix adds to
type_checker.h:33-39), so the closure answers pairs that the procedure itself would reject, and an
answer depended on which pairs happened to be checked first. The fix replaced it by the plain pair
set above.

What is proved here, over an arbitrary type of terms with decidable equality (`expr ==`) and an
arbitrary hash function:

* `lookup_storeAll`: after any sequence of stores into an empty cache, a lookup of `(t, s)` answers
  true iff `(t, s)` or `(s, t)` was stored. No other pair is ever answered, whatever the hash;
* `lookup_symm`: a lookup does not depend on the order of its two arguments;
* `lookup_storeAll_congr`: the cache's answers depend only on the set of pairs stored, not on the
  order or multiplicity of the stores;
* `runDefEq_eq`: with the uncached part of `is_def_eq` as an oracle `D`, the cached procedure
  answers every query in every sequence exactly as `t == s || D t s`, provided `D` is symmetric.
  The answers do not depend on evaluation order.

`EquivManager` mirrors the pre-fix union-find, and `preFix_closure` and `preFix_order` show the
claims fail for it, on a three-term example with a symmetric, non-transitive oracle.

Scope. The theorems are about the cache layer. The rest of `is_def_eq_core` is the oracle `D`, so
nothing here says `D` agrees with the typing judgment, and nothing covers the free-variable
uniqueness invariant that makes sharing a cache across calls sound (TB-K-DEFEQ). The pair set is
modelled by its elements: `unordered_set` with `expr_pair_hash` and `expr_pair_eq` finds an element
iff an equal one is present, and the bucket hash affects only speed. The model assumes `expr ==` is
an equivalence that respects `hash`, which here holds because `==` is equality.

Crux record (CONTRACT.md). Hard step: the tie case of the lookup, and the claim that the canonical
store never hides a pair from the strict-order lookup. Disposition: proved, through the invariant
that every stored pair is in canonical order (`Canon`).
-/
namespace Formalization.Kernel.DefEqCache

section Fixed

variable {α : Type} [DecidableEq α]

/-- `expr_pair_set`, by its elements. -/
abbrev PairSet (α : Type) := List (α × α)

/-- `S.find(p) != S.end()`, with `expr_pair_eq` as equality. -/
def mem : PairSet α → α × α → Bool
  | [], _ => false
  | q :: S, p => decide (q = p) || mem S p

/-- `S.insert(p)`: unchanged when an equal pair is present. -/
def insert (S : PairSet α) (p : α × α) : PairSet α := if mem S p = true then S else p :: S

/-- `succeeded_before(t, s)` and `failed_before(t, s)` (type_checker.cpp:908-918, 927-937). -/
def lookup (h : α → Nat) (S : PairSet α) (t s : α) : Bool :=
  if h t < h s then mem S (t, s)
  else if h s < h t then mem S (s, t)
  else mem S (t, s) || mem S (s, t)

/-- `cache_success(t, s)` and `cache_failure(t, s)` (type_checker.cpp:920-925, 939-944). -/
def store (h : α → Nat) (S : PairSet α) (t s : α) : PairSet α :=
  if h t ≤ h s then insert S (t, s) else insert S (s, t)

/-- A sequence of stores, first to last. -/
def storeAll (h : α → Nat) : PairSet α → List (α × α) → PairSet α
  | S, [] => S
  | S, (t, s) :: ops => storeAll h (store h S t s) ops

/-- The order `store` keeps a pair in. -/
def canon (h : α → Nat) (t s : α) : α × α := if h t ≤ h s then (t, s) else (s, t)

/-- Every stored pair is in canonical order. -/
def Canon (h : α → Nat) (S : PairSet α) : Prop := ∀ p ∈ S, h p.1 ≤ h p.2

theorem mem_iff : ∀ (S : PairSet α) (p : α × α), mem S p = true ↔ p ∈ S
  | [], p => by simp [mem]
  | q :: S, p => by
      simp only [mem, Bool.or_eq_true, decide_eq_true_eq, List.mem_cons, mem_iff S p]
      exact ⟨fun h => h.imp Eq.symm id, fun h => h.imp Eq.symm id⟩

theorem mem_insert (S : PairSet α) (p q : α × α) : q ∈ insert S p ↔ q = p ∨ q ∈ S := by
  unfold insert
  split
  · rename_i hp
    rw [mem_iff] at hp
    exact ⟨Or.inr, fun h => h.elim (fun e => e ▸ hp) id⟩
  · exact List.mem_cons

theorem store_eq (h : α → Nat) (S : PairSet α) (t s : α) :
    store h S t s = insert S (canon h t s) := by
  unfold store canon; split <;> rfl

omit [DecidableEq α] in
theorem canon_le (h : α → Nat) (t s : α) : h (canon h t s).1 ≤ h (canon h t s).2 := by
  unfold canon
  split
  · assumption
  · exact Nat.le_of_lt (Nat.gt_of_not_le ‹_›)

theorem canon_store (h : α → Nat) {S : PairSet α} (hc : Canon h S) (t s : α) :
    Canon h (store h S t s) := by
  intro p hp
  rw [store_eq, mem_insert] at hp
  rcases hp with rfl | hp
  · exact canon_le h t s
  · exact hc p hp

/-- On a canonical set, a lookup finds `(t, s)` iff the pair is present in either order. -/
theorem lookup_iff (h : α → Nat) {S : PairSet α} (hc : Canon h S) (t s : α) :
    lookup h S t s = true ↔ (t, s) ∈ S ∨ (s, t) ∈ S := by
  unfold lookup
  split
  · rename_i hlt
    rw [mem_iff]
    exact ⟨Or.inl, fun h' => h'.elim id (fun hm => absurd (hc _ hm) (Nat.not_le_of_gt hlt))⟩
  · split
    · rename_i hlt
      rw [mem_iff]
      exact ⟨Or.inr, fun h' => h'.elim (fun hm => absurd (hc _ hm) (Nat.not_le_of_gt hlt)) id⟩
    · rw [Bool.or_eq_true, mem_iff, mem_iff]

omit [DecidableEq α] in
theorem mem_canon_iff (h : α → Nat) (q : α × α) (t s : α) :
    ((t, s) = canon h q.1 q.2 ∨ (s, t) = canon h q.1 q.2) ↔ (q = (t, s) ∨ q = (s, t)) := by
  obtain ⟨a, b⟩ := q
  unfold canon
  split
  · simp only [Prod.mk.injEq]
    constructor
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩
  · simp only [Prod.mk.injEq]
    constructor
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact Or.inr ⟨rfl, rfl⟩
      · exact Or.inl ⟨rfl, rfl⟩
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact Or.inr ⟨rfl, rfl⟩
      · exact Or.inl ⟨rfl, rfl⟩

theorem mem_storeAll (h : α → Nat) :
    ∀ (S : PairSet α) (ops : List (α × α)) (p : α × α),
      p ∈ storeAll h S ops ↔ p ∈ S ∨ ∃ q ∈ ops, p = canon h q.1 q.2
  | S, [], p => by simp [storeAll]
  | S, (t, s) :: ops, p => by
      rw [storeAll, mem_storeAll h _ ops p, store_eq, mem_insert]
      constructor
      · rintro ((e | hp) | ⟨q, hq, e⟩)
        · exact Or.inr ⟨(t, s), List.mem_cons_self, e⟩
        · exact Or.inl hp
        · exact Or.inr ⟨q, List.mem_cons_of_mem _ hq, e⟩
      · rintro (hp | ⟨q, hq, e⟩)
        · exact Or.inl (Or.inr hp)
        · rcases List.mem_cons.mp hq with rfl | hq
          · exact Or.inl (Or.inl e)
          · exact Or.inr ⟨q, hq, e⟩

theorem canon_storeAll (h : α → Nat) :
    ∀ {S : PairSet α} (ops : List (α × α)), Canon h S → Canon h (storeAll h S ops)
  | _, [], hc => hc
  | _, (t, s) :: ops, hc => canon_storeAll h ops (canon_store h hc t s)

/-- **The fix's guarantee.** After any sequence of stores into an empty cache, a lookup of
`(t, s)` answers true iff `(t, s)` or `(s, t)` was one of the stored pairs. -/
theorem lookup_storeAll (h : α → Nat) (ops : List (α × α)) (t s : α) :
    lookup h (storeAll h [] ops) t s = true ↔ ∃ q ∈ ops, q = (t, s) ∨ q = (s, t) := by
  have hc : Canon h (storeAll h [] ops) := canon_storeAll h ops (fun _ hp => absurd hp List.not_mem_nil)
  rw [lookup_iff h hc, mem_storeAll, mem_storeAll]
  simp only [List.not_mem_nil, false_or]
  constructor
  · rintro (⟨q, hq, e⟩ | ⟨q, hq, e⟩)
    · exact ⟨q, hq, (mem_canon_iff h q t s).mp (Or.inl e)⟩
    · exact ⟨q, hq, (mem_canon_iff h q t s).mp (Or.inr e)⟩
  · rintro ⟨q, hq, e⟩
    rcases (mem_canon_iff h q t s).mpr e with e | e
    · exact Or.inl ⟨q, hq, e⟩
    · exact Or.inr ⟨q, hq, e⟩

/-- A lookup does not depend on the order of its arguments, on any set. -/
theorem lookup_symm (h : α → Nat) (S : PairSet α) (t s : α) : lookup h S t s = lookup h S s t := by
  unfold lookup
  by_cases h1 : h t < h s
  · have h2 : ¬ h s < h t := Nat.lt_asymm h1
    simp only [h1, h2, ite_true, ite_false]
  · by_cases h2 : h s < h t
    · simp only [h1, h2, ite_true, ite_false]
    · simp only [h1, h2, ite_false, Bool.or_comm]

/-- The cache's answers depend only on which pairs were stored. -/
theorem lookup_storeAll_congr (h : α → Nat) {ops₁ ops₂ : List (α × α)}
    (hops : ∀ q, q ∈ ops₁ ↔ q ∈ ops₂) (t s : α) :
    lookup h (storeAll h [] ops₁) t s = lookup h (storeAll h [] ops₂) t s := by
  apply Bool.eq_iff_iff.mpr
  rw [lookup_storeAll, lookup_storeAll]
  exact ⟨fun ⟨q, hq, e⟩ => ⟨q, (hops q).mp hq, e⟩, fun ⟨q, hq, e⟩ => ⟨q, (hops q).mpr hq, e⟩⟩

/-! ## `is_def_eq` over the success cache -/

/-- `is_def_eq(t, s)` (type_checker.cpp:1209-1214) with the success cache as its only state:
`quick_is_def_eq` answers true on `t == s || succeeded_before(t, s)` (line 803); otherwise the rest
of `is_def_eq_core` decides, abstracted as the oracle `D`; a success is cached. -/
def defEq (h : α → Nat) (D : α → α → Bool) (S : PairSet α) (t s : α) : Bool × PairSet α :=
  let r := decide (t = s) || lookup h S t s || D t s
  (r, if r = true then store h S t s else S)

/-- A sequence of `is_def_eq` queries sharing one cache, as within one type checker. -/
def runDefEq (h : α → Nat) (D : α → α → Bool) : PairSet α → List (α × α) → List Bool
  | _, [] => []
  | S, (t, s) :: qs => (defEq h D S t s).1 :: runDefEq h D (defEq h D S t s).2 qs

/-- The invariant: the cache is canonical and holds only pairs the oracle accepts (or reflexive
pairs, which the quick check accepts). -/
def Sound (h : α → Nat) (D : α → α → Bool) (S : PairSet α) : Prop :=
  Canon h S ∧ ∀ p ∈ S, p.1 = p.2 ∨ D p.1 p.2 = true

theorem defEq_spec (h : α → Nat) (D : α → α → Bool) (hD : ∀ t s, D t s = D s t)
    {S : PairSet α} (hS : Sound h D S) (t s : α) :
    (defEq h D S t s).1 = (decide (t = s) || D t s) ∧ Sound h D (defEq h D S t s).2 := by
  have hl : lookup h S t s = true → t = s ∨ D t s = true := by
    intro hl
    rcases (lookup_iff h hS.1 t s).mp hl with hm | hm
    · exact hS.2 _ hm
    · rcases hS.2 _ hm with e | e
      · exact Or.inl e.symm
      · exact Or.inr ((hD t s).trans e)
  have hr : (decide (t = s) || lookup h S t s || D t s) = (decide (t = s) || D t s) := by
    cases hts : decide (t = s)
    · cases hd : D t s
      · cases hlk : lookup h S t s
        · rfl
        · rcases hl hlk with e | e
          · exact absurd (decide_eq_true e) (by rw [hts]; exact Bool.false_ne_true)
          · exact absurd e (by rw [hd]; exact Bool.false_ne_true)
      · simp
    · rfl
  refine ⟨hr, ?_⟩
  simp only [defEq]
  split
  · rename_i hrt
    refine ⟨canon_store h hS.1 t s, fun p hp => ?_⟩
    rw [store_eq, mem_insert] at hp
    rcases hp with rfl | hp
    · rw [hr, Bool.or_eq_true, decide_eq_true_eq] at hrt
      unfold canon
      split
      · exact hrt
      · rcases hrt with e | e
        · exact Or.inl e.symm
        · exact Or.inr ((hD s t).trans e)
    · exact hS.2 p hp
  · exact hS

/-- **Order independence.** With a symmetric oracle, every query in every sequence is answered
exactly as `t == s || D t s`, so no answer depends on what was checked before it. -/
theorem runDefEq_eq (h : α → Nat) (D : α → α → Bool) (hD : ∀ t s, D t s = D s t)
    (qs : List (α × α)) :
    runDefEq h D [] qs = qs.map (fun q => decide (q.1 = q.2) || D q.1 q.2) := by
  suffices ∀ (S : PairSet α), Sound h D S → ∀ qs : List (α × α),
      runDefEq h D S qs = qs.map (fun q => decide (q.1 = q.2) || D q.1 q.2) from
    this [] ⟨fun _ hp => absurd hp List.not_mem_nil, fun _ hp => absurd hp List.not_mem_nil⟩ qs
  intro S hS qs
  induction qs generalizing S with
  | nil => rfl
  | cons q qs ih =>
      obtain ⟨t, s⟩ := q
      have := defEq_spec h D hD hS t s
      simp only [runDefEq, List.map_cons]
      rw [this.1, ih _ this.2]

end Fixed

/-! ## The pre-fix cache: `equiv_manager` (src/kernel/equiv_manager.cpp at v4.33.0) -/

section PreFix

variable {α : Type} [DecidableEq α]

/-- `equiv_manager::node`. -/
structure Node where
  parent : Nat
  rank : Nat
  deriving DecidableEq, Repr

/-- `equiv_manager`: the node vector and `m_to_node`, an `expr_map` keyed by `expr ==`. -/
structure EquivManager (α : Type) where
  nodes : List Node
  toNode : List (α × Nat)

/-- `m_to_node.find(e)`. -/
def findNode : List (α × Nat) → α → Option Nat
  | [], _ => none
  | (b, n) :: m, a => if b = a then some n else findNode m a

/-- `equiv_manager::find`: follow parents to a root. The C++ loops until a fixed point; the mirror
takes the node count as fuel, which a parent forest never exceeds. -/
def findRoot (nodes : List Node) : Nat → Nat → Nat
  | 0, n => n
  | fuel + 1, n =>
    let p := (nodes.getD n ⟨n, 0⟩).parent
    if p = n then p else findRoot nodes fuel p

def root (m : EquivManager α) (n : Nat) : Nat := findRoot m.nodes m.nodes.length n

/-- `equiv_manager::to_node`: the node of `e`, created with `mk_node` if absent. -/
def toNode (m : EquivManager α) (e : α) : Nat × EquivManager α :=
  match findNode m.toNode e with
  | some n => (n, m)
  | none => (m.nodes.length, ⟨m.nodes ++ [⟨m.nodes.length, 0⟩], (e, m.nodes.length) :: m.toNode⟩)

/-- `equiv_manager::merge`: union by rank. -/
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

/-- `equiv_manager::add_equiv`. -/
def addEquiv (m : EquivManager α) (a b : α) : EquivManager α :=
  let (n1, m) := toNode m a
  let (n2, m) := toNode m b
  merge m n1 n2

/-- `equiv_manager::is_equiv_core`, with `is_eqp` (pointer equality), the bound-variable test and
the structural fallback as oracles. The C++ fallback recurses through `is_equiv_core` and merges
on success; here it is one oracle call followed by the merge. -/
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

/-- Pre-fix `is_def_eq` over the union-find: the quick check `m_eqv_manager.is_equiv(t, s,
use_hash)` (type_checker.cpp:771 at v4.33.0; `use_hash` is true from `is_def_eq_core` at line 1090
and false after `whnf_core` at line 1114), then the oracle; a success is merged (`add_equiv`,
line 1167). -/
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

/-! ## Non-degeneracy: the pre-fix cache breaks both claims

Three distinct closed terms `0`, `1`, `2` (no two pointer-equal, none a bound variable,
structurally distinct), and a symmetric oracle that accepts `0 ≡ 1` and `1 ≡ 2` but not `0 ≡ 2`:
a sound, incomplete, non-transitive procedure. -/

/-- The example oracle: symmetric, reflexive, not transitive. It accepts `{0, 1}` (sum 1) and
`{1, 2}` (sum 3, product 2). -/
def exD (a b : Nat) : Bool :=
  decide (a = b) || decide (a + b = 1) || (decide (a + b = 3) && decide (a * b = 2))

def exEmpty : EquivManager Nat := ⟨[], []⟩

/-- Pre-fix, `use_hash = false` (the call after `whnf_core`), any hash: after storing `0 ≡ 1` and
`1 ≡ 2`, the union-find answers `0 ≡ 2`, a pair never stored and rejected by the oracle. -/
theorem preFix_closure :
    (isEquiv (fun _ _ => false) (fun _ => none) (fun a b => decide (a = b)) false (fun n => n)
      (addEquiv (addEquiv exEmpty 0 1) 1 2) 0 2).1 = true ∧ exD 0 2 = false := by
  decide

/-- Pre-fix, `use_hash = true` (the call at entry to `is_def_eq_core`) with colliding hashes: the
same query is rejected when asked first and accepted when asked after the other two. The fixed
cache answers `false` in both orders (`runDefEq_eq`). -/
theorem preFix_order :
    runDefEqPre (fun _ _ => false) (fun _ => none) (fun a b => decide (a = b)) true (fun _ => 0) exD
        exEmpty [(0, 2), (0, 1), (1, 2)] = [false, true, true] ∧
    runDefEqPre (fun _ _ => false) (fun _ => none) (fun a b => decide (a = b)) true (fun _ => 0) exD
        exEmpty [(0, 1), (1, 2), (0, 2)] = [true, true, true] := by
  decide

/-- The fixed cache on the same queries, in the order that broke the pre-fix one. -/
theorem fixed_order :
    runDefEq (fun _ => 0) exD [] [(0, 1), (1, 2), (0, 2)] = [true, true, false] := by
  decide

theorem exD_symm (a b : Nat) : exD a b = exD b a := by
  unfold exD
  rw [Nat.add_comm a b, Nat.mul_comm a b, decide_eq_decide.mpr ⟨Eq.symm, Eq.symm⟩]

end Formalization.Kernel.DefEqCache
