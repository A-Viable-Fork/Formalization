/-
Fresh free variables and the kernel caches: the other half of the cache invariant (TB-K-DEFEQ).

Source (470d5ce; blob hashes of type_checker.cpp, type_checker.h, local_ctx.cpp, local_ctx.h,
environment.cpp and inductive.cpp matching trusted-base/kernel-inventory.json; util/name_generator.h
and .cpp are outside the inventory, sha256 eb5cb15b…0858 and 2f007016…b987; staged receipts K360
onward in reports/fvarcache/receipts-pending.json).

What the C++ does.
* `name_generator` (util/name_generator.cpp) holds a prefix and an `unsigned` index starting at 0.
  `next()` returns `prefix.idx` and increments the index; when the index reaches `UINT_MAX` the
  prefix becomes `prefix.UINT_MAX` and the index restarts at 0. Prefixes are registered once:
  `_uniq`, `_kernel_fresh` (type_checker.cpp), `_ind_fresh` and `_nested_fresh` (inductive.cpp).
* Every `type_checker::state` is constructed with `m_ngen(*g_kernel_fresh)`, so every checker draws
  the same sequence `_kernel_fresh.0`, `_kernel_fresh.1`, ... The state owns the caches
  (`m_infer_type[2]`, `m_whnf_core`, `m_whnf`, `m_success`, `m_failure`, `m_unfold`) and the
  generator; the local context `m_lctx` belongs to the `type_checker` object. Every kernel path
  (environment.cpp) builds its own checker, with its own state, per declaration, or per block for
  `add_mutual`; inductive.cpp builds a fresh checker for every call (`tc()`), whose initial local
  context holds the `_ind_fresh` parameters.
* Free variables enter only through `local_ctx::mk_local_decl(m_st->m_ngen, ...)`, which takes
  `g.next()` as the name, in `infer_lambda`, `infer_pi`, `infer_let`, `is_def_eq_binding` and
  `eta_expand`. Each of these saves the local context with `flet<local_ctx>` and restores it on
  exit: the context is a stack, not append-only. The caches are not restored.
* `infer_type_core` looks `e` up in `m_infer_type[infer_only]` before dispatching, so the context
  check in `infer_fvar` runs only on a cache miss (K080). `whnf_core` and `whnf` consult their
  caches after a let-variable test.

The model (`Op`, `St`, `step`). A run of one checker is a trace of three events: `push d` draws the
next name and declares it (`mk_local_decl`), `restore n` drops the `n` newest declarations (the
`flet` restore, which always returns to a suffix), and `query k` is a cached call. The cached
function is an oracle `F : LCtx → κ → Option ν` (the uncached computation in the current
context; `none` is an exception, after which nothing is stored). Any cache fits: for inference
`κ = Bool × Expr` (the two `m_infer_type` maps), for `whnf` the term, for the definitional-equality
sets a pair. The state carries two ghost fields the C++ does not have: the log of every declaration
made, and, for each cache entry, the context it was computed in. Lookups read only keys.

What is proved, for every term type, every cached function and every injective name supply:
* (a) `nameAt_injective`: the names one generator draws are pairwise distinct (any bound `M > 0`,
  so across the `UINT_MAX` rollover); `nameAt_prefix`, `nameAt_ne_of_not_prefix`: each extends the
  prefix properly, so a name the prefix does not begin is never drawn; `kernel_ne_ind`,
  `kernel_ne_nested`: the type checker's names never meet the inductive module's.
* (b) `gen_not_input`: no drawn name occurs in an input scoped in the initial context; with the
  CVE-2026-72711 closure check the input has no free variable at all (`scoped_input`), and after
  opening binders with declared variables every free variable is declared (`scoped_open`, from
  `check_instantiateRevFV`).
* (c) `decl_fixed`: within one run a name, once declared, has the same declaration in every later
  context that holds it; `cache_valid`: every cache entry was computed in a context that holds its
  key's free variables and agrees with the current context on every name both hold; and
  `run_eq_runNC`: if the cached function is local (it depends only on the declarations of a
  dependency-closed set of names containing the key's free variables) then the cached run answers
  every query exactly as the uncached run. `kernel_run_eq_runNC` instantiates it with the
  `_kernel_fresh` generator.

Non-degeneracy: the fvar-type oracle is local (`findType_local`); two runs sharing one cache, with
the generator restarted as every new checker restarts it, answer a query differently from the
uncached run (`restart_stale`); a query whose free variable is out of scope is answered from the
cache where the uncached check throws (`unscoped_stale`: the CVE-2026-72711 shape).

Assumed, not proved: that the checker only queries and declares terms whose free variables are in
the current context (`Scoped`; discharged here only for the opened input); that each cached
function is local (`Local`; the real inference also draws names internally, and its results are
taken up to those names); that no two checkers share a state (the `state &` constructor is used
only outside the kernel); that the C++ objects are not aliased or mutated behind the model; that
cache keys compare by equality (expr_map uses `operator==`, which is `is_equal`, equality up to
binder names and information, TB-K-EXPRDATA; the mirror's terms carry neither).

Crux record (CONTRACT.md). Hard step: freshness across restores, since the context forgets names
the caches remember. Disposition: proved, through the ghost log: every context is a sub-map of the
log, and the log only grows by names it does not hold (`Inv`). Second: distinctness across the
rollover; proved by a lexicographic rank on generator states (`Le2`).
-/
import Formalization.Kernel.ExprData

namespace Formalization.Kernel.FVarCache

/-! ## name_generator -/

/-- Hierarchical names with string and numeric components, root first. -/
abbrev Name := List (String ⊕ Nat)

/-- `name_generator`: a prefix and the next index. -/
structure NGen where
  pre : Name
  idx : Nat

/-- `name_generator::next()` (util/name_generator.cpp:23-32), with `M` for `UINT_MAX`. -/
def next (M : Nat) (g : NGen) : Name × NGen :=
  let g' : NGen := if g.idx = M then { pre := g.pre ++ [Sum.inr g.idx], idx := 0 } else g
  (g'.pre ++ [Sum.inr g'.idx], { pre := g'.pre, idx := g'.idx + 1 })

/-- The generator after `j` calls of `next`. -/
def adv (M : Nat) : Nat → NGen → NGen
  | 0, g => g
  | j + 1, g => adv M j (next M g).2

/-- The `j`-th name drawn by a generator created with prefix `p` (index 0). -/
def nameAt (M : Nat) (p : Name) (j : Nat) : Name := (next M (adv M j { pre := p, idx := 0 })).1

/-- `std::numeric_limits<unsigned>::max()`. -/
def uintMax : Nat := 4294967295

/-- The registered prefixes. -/
def kernelFresh : Name := [Sum.inl "_kernel_fresh"]
def indFresh : Name := [Sum.inl "_ind_fresh"]
def nestedFresh : Name := [Sum.inl "_nested_fresh"]

/-- The names every `type_checker::state` draws (`m_ngen(*g_kernel_fresh)`). -/
def kernelName (j : Nat) : Name := nameAt uintMax kernelFresh j

section Gen

variable (M : Nat) (p : Name)

/-- A reachable generator state: `q` rollovers, index `r`. -/
def ab (q r : Nat) : NGen := { pre := p ++ List.replicate q (Sum.inr M), idx := r }

/-- The name with `q` rollovers and last index `r`. -/
def nm (q r : Nat) : Name := p ++ (List.replicate q (Sum.inr M) ++ [Sum.inr r])

/-- Lexicographic order on (rollovers, index). -/
def Le2 (a b : Nat × Nat) : Prop := a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 ≤ b.2)

/-- The (rollovers, index) of the name drawn from state `(q, r)`. -/
def emit (q r : Nat) : Nat × Nat := if r = M then (q + 1, 0) else (q, r)

/-- The state after drawing from `(q, r)`. -/
def succ2 (q r : Nat) : Nat × Nat := if r = M then (q + 1, 1) else (q, r + 1)

theorem replicate_succ_append {α : Type} (a : α) :
    ∀ q : Nat, List.replicate q a ++ [a] = List.replicate (q + 1) a
  | 0 => rfl
  | q + 1 => by
      show a :: (List.replicate q a ++ [a]) = a :: List.replicate (q + 1) a
      rw [replicate_succ_append a q]

theorem next_ab (q r : Nat) :
    next M (ab M p q r) =
      (nm M p (emit M q r).1 (emit M q r).2, ab M p (succ2 M q r).1 (succ2 M q r).2) := by
  by_cases h : r = M
  · subst h
    simp only [next, ab, nm, emit, succ2, ite_true, List.append_assoc]
    rw [← List.append_assoc (List.replicate q (Sum.inr r)) [Sum.inr r] [Sum.inr 0],
      replicate_succ_append]
  · simp only [next, ab, nm, emit, succ2, h, ite_false, List.append_assoc]

theorem le2_refl (a : Nat × Nat) : Le2 a a := Or.inr ⟨rfl, Nat.le_refl _⟩

theorem le2_trans {a b c : Nat × Nat} : Le2 a b → Le2 b c → Le2 a c := by
  intro h1 h2
  rcases h1 with h1 | ⟨e1, l1⟩ <;> rcases h2 with h2 | ⟨e2, l2⟩
  · exact Or.inl (Nat.lt_trans h1 h2)
  · exact Or.inl (e2 ▸ h1)
  · exact Or.inl (e1 ▸ h2)
  · exact Or.inr ⟨e1.trans e2, Nat.le_trans l1 l2⟩

theorem le2_succ2 (q r : Nat) : Le2 (q, r) (succ2 M q r) := by
  unfold succ2; split
  · exact Or.inl (Nat.lt_succ_self q)
  · exact Or.inr ⟨rfl, Nat.le_succ r⟩

theorem not_le2_succ2_emit (q r : Nat) : ¬ Le2 (succ2 M q r) (emit M q r) := by
  unfold succ2 emit; split
  · intro h; rcases h with h | ⟨_, h⟩
    · exact Nat.lt_irrefl _ h
    · exact Nat.not_succ_le_zero 0 h
  · intro h; rcases h with h | ⟨_, h⟩
    · exact Nat.lt_irrefl _ h
    · exact Nat.not_succ_le_self r h

theorem le2_emit (q r : Nat) : Le2 (q, r) (emit M q r) := by
  unfold emit; split
  · exact Or.inl (Nat.lt_succ_self q)
  · exact le2_refl _

theorem succ2_le (hM : 0 < M) (q r : Nat) (hr : r ≤ M) : (succ2 M q r).2 ≤ M := by
  unfold succ2; split
  · exact hM
  · exact Nat.lt_of_le_of_ne hr (by assumption)

theorem emit_lt (hM : 0 < M) (q r : Nat) (hr : r ≤ M) : (emit M q r).2 < M := by
  unfold emit; split
  · exact hM
  · exact Nat.lt_of_le_of_ne hr (by assumption)

theorem adv_ab (hM : 0 < M) : ∀ (j q r : Nat), r ≤ M →
    ∃ q' r', adv M j (ab M p q r) = ab M p q' r' ∧ r' ≤ M ∧ Le2 (q, r) (q', r')
  | 0, q, r, hr => ⟨q, r, rfl, hr, le2_refl _⟩
  | j + 1, q, r, hr => by
      obtain ⟨q', r', h, hr', hl⟩ :=
        adv_ab hM j (succ2 M q r).1 (succ2 M q r).2 (succ2_le M hM q r hr)
      refine ⟨q', r', ?_, hr', le2_trans (le2_succ2 M q r) hl⟩
      show adv M j (next M (ab M p q r)).2 = _
      rw [next_ab]; exact h

theorem nm_inj (q1 r1 q2 r2 : Nat) (h1 : r1 < M) (h2 : r2 < M) :
    nm M p q1 r1 = nm M p q2 r2 → q1 = q2 ∧ r1 = r2 := by
  intro h
  have h' := List.append_cancel_left h
  clear h
  induction q1 generalizing q2 with
  | zero =>
    cases q2 with
    | zero =>
      simp only [List.replicate, List.nil_append, List.cons.injEq, Sum.inr.injEq, and_true] at h'
      exact ⟨rfl, h'⟩
    | succ q2 =>
      simp only [List.replicate, List.nil_append, List.cons_append, List.cons.injEq,
        Sum.inr.injEq] at h'
      exact absurd h'.1 (Nat.ne_of_lt h1)
  | succ q1 ih =>
    cases q2 with
    | zero =>
      simp only [List.replicate, List.nil_append, List.cons_append, List.cons.injEq,
        Sum.inr.injEq] at h'
      exact absurd h'.1.symm (Nat.ne_of_lt h2)
    | succ q2 =>
      simp only [List.replicate, List.cons_append, List.cons.injEq, true_and] at h'
      obtain ⟨e1, e2⟩ := ih q2 h'
      exact ⟨congrArg (· + 1) e1, e2⟩

/-- The `j`-th name, through the abstract state. -/
theorem nameAt_eq (hM : 0 < M) (j : Nat) : ∃ q r, r ≤ M ∧
    adv M j { pre := p, idx := 0 } = ab M p q r ∧
    nameAt M p j = nm M p (emit M q r).1 (emit M q r).2 := by
  have h0 : ({ pre := p, idx := 0 } : NGen) = ab M p 0 0 := by simp [ab]
  obtain ⟨q, r, h, hr, _⟩ := adv_ab M p hM j 0 0 (Nat.zero_le _)
  refine ⟨q, r, hr, h0 ▸ h, ?_⟩
  unfold nameAt; rw [h0, h, next_ab]

theorem adv_add (g : NGen) : ∀ i j : Nat, adv M (i + j) g = adv M j (adv M i g) := by
  intro i
  induction i generalizing g with
  | zero => intro j; rw [Nat.zero_add]; rfl
  | succ i ih =>
    intro j
    rw [Nat.succ_add]
    show adv M (i + j) (next M g).2 = adv M j (adv M i (next M g).2)
    exact ih _ j

/-- (a) The names one generator draws are pairwise distinct, across the rollover. -/
theorem nameAt_injective (hM : 0 < M) (i j : Nat) : nameAt M p i = nameAt M p j → i = j := by
  have key : ∀ i j, i < j → nameAt M p i ≠ nameAt M p j := by
    intro i j hij heq
    obtain ⟨q, r, hr, hi, ni⟩ := nameAt_eq M p hM i
    obtain ⟨d, rfl⟩ : ∃ d, j = i + 1 + d := ⟨j - (i + 1), (Nat.add_sub_cancel' hij).symm⟩
    obtain ⟨q', r', ha, hr', hl⟩ :=
      adv_ab M p hM d (succ2 M q r).1 (succ2 M q r).2 (succ2_le M hM q r hr)
    have hj : nameAt M p (i + 1 + d) = nm M p (emit M q' r').1 (emit M q' r').2 := by
      unfold nameAt
      rw [adv_add M _ (i + 1) d]
      show (next M (adv M d (adv M i (next M { pre := p, idx := 0 }).2))).1 = _
      have : adv M i (next M { pre := p, idx := 0 }).2 = adv M (i + 1) { pre := p, idx := 0 } := by
        rw [Nat.add_comm, adv_add M _ 1 i]; rfl
      rw [this, adv_add M _ i 1]
      show (next M (adv M d (next M (adv M i { pre := p, idx := 0 })).2)).1 = _
      rw [hi, next_ab]
      show (next M (adv M d (ab M p (succ2 M q r).1 (succ2 M q r).2))).1 = _
      rw [ha, next_ab]
    rw [ni, hj] at heq
    obtain ⟨e1, e2⟩ := nm_inj M p _ _ _ _ (emit_lt M hM q r hr) (emit_lt M hM q' r' hr') heq
    have hle : Le2 (succ2 M q r) (emit M q r) := by
      have : emit M q r = emit M q' r' := Prod.ext e1 e2
      rw [this]; exact le2_trans hl (le2_emit M q' r')
    exact not_le2_succ2_emit M q r hle
  intro h
  rcases Nat.lt_trichotomy i j with hlt | heq | hgt
  · exact absurd h (key i j hlt)
  · exact heq
  · exact absurd h.symm (key j i hgt)

/-- (a) Every drawn name extends the prefix properly. -/
theorem nameAt_prefix (hM : 0 < M) (j : Nat) : ∃ t, nameAt M p j = p ++ t ∧ t ≠ [] := by
  obtain ⟨q, r, _, _, h⟩ := nameAt_eq M p hM j
  refine ⟨_, h, ?_⟩
  intro ht
  have := congrArg List.length ht
  simp at this

/-- (a) A name that does not begin with the prefix is never drawn. -/
theorem nameAt_ne_of_not_prefix (hM : 0 < M) (n : Name) (hn : ¬ p <+: n) (j : Nat) :
    nameAt M p j ≠ n := by
  intro h
  obtain ⟨t, ht, _⟩ := nameAt_prefix M p hM j
  exact hn ⟨t, ht ▸ h⟩

end Gen

theorem uintMax_pos : 0 < uintMax := Nat.zero_lt_succ _

/-- Generators with distinct one-component roots never draw the same name. -/
theorem nameAt_disjoint (M1 M2 : Nat) (h1 : 0 < M1) (h2 : 0 < M2) (s1 s2 : String)
    (hs : s1 ≠ s2) (i j : Nat) : nameAt M1 [Sum.inl s1] i ≠ nameAt M2 [Sum.inl s2] j := by
  intro h
  obtain ⟨t1, e1, _⟩ := nameAt_prefix M1 [Sum.inl s1] h1 i
  obtain ⟨t2, e2, _⟩ := nameAt_prefix M2 [Sum.inl s2] h2 j
  rw [e1, e2] at h
  simp only [List.cons_append, List.nil_append, List.cons.injEq, Sum.inl.injEq] at h
  exact hs h.1

/-- The type checker's names never meet the inductive module's parameter names. -/
theorem kernel_ne_ind (i j : Nat) : kernelName i ≠ nameAt uintMax indFresh j :=
  nameAt_disjoint _ _ uintMax_pos uintMax_pos _ _ (by decide) i j

theorem kernel_ne_nested (i j : Nat) : kernelName i ≠ nameAt uintMax nestedFresh j :=
  nameAt_disjoint _ _ uintMax_pos uintMax_pos _ _ (by decide) i j

/-- Every checker draws the same names: two states, one sequence (the predictability). -/
theorem kernelName_first : kernelName 0 = [Sum.inl "_kernel_fresh", Sum.inr 0] := by
  simp [kernelName, nameAt, adv, next, kernelFresh, uintMax]

/-! ## The checker's local context and caches -/

/-- A local declaration (`LocalDecl.cdecl` / `ldecl`): a type and, for a let, a value. -/
structure Decl (τ : Type) where
  type : τ
  val : Option τ

/-- The local context, newest first. -/
abbrev LCtx (ι τ : Type) := List (ι × Decl τ)

section Model
set_option linter.unusedSectionVars false

variable {ι τ κ ν : Type} [DecidableEq ι] [DecidableEq κ]

/-- `local_ctx::find_local_decl`. -/
def findDecl : LCtx ι τ → ι → Option (Decl τ)
  | [], _ => none
  | (y, d) :: Γ, x => if y = x then some d else findDecl Γ x

/-- `x` is declared in `Γ`. -/
def InDom (Γ : LCtx ι τ) (x : ι) : Prop := ∃ d, findDecl Γ x = some d

/-- The free variables of a declaration, given those of a term. -/
def DeclFV (fvT : τ → ι → Prop) (d : Decl τ) (y : ι) : Prop :=
  fvT d.type y ∨ ∃ v, d.val = some v ∧ fvT v y

/-- A telescope: every declaration mentions only older ones, and no name is declared twice. -/
def WS (fvT : τ → ι → Prop) : LCtx ι τ → Prop
  | [] => True
  | (x, d) :: Γ => (∀ y, DeclFV fvT d y → InDom Γ y) ∧ ¬ InDom Γ x ∧ WS fvT Γ

/-- One event of a checker run. -/
inductive Op (κ τ : Type) where
  /-- `m_lctx.mk_local_decl(m_st->m_ngen, ...)`. -/
  | push (d : Decl τ)
  /-- the `flet<local_ctx>` restore: drop the `n` newest declarations. -/
  | restore (n : Nat)
  /-- a cached call (`infer_type_core`, `whnf_core`, `whnf`, `is_def_eq`). -/
  | query (k : κ)

/-- Checker state: names drawn, local context, ghost log, cache with ghost contexts. -/
structure St (ι τ κ ν : Type) where
  next : Nat
  lctx : LCtx ι τ
  log : LCtx ι τ
  cache : List (κ × ν × LCtx ι τ)

/-- The cache lookup, by key only. -/
def cacheFind : List (κ × ν × LCtx ι τ) → κ → Option ν
  | [], _ => none
  | (k', v, _) :: c, k => if k' = k then some v else cacheFind c k

/-- One event, cached (`infer_type_core`: lookup first, then compute and insert). The second
component is the answer to a query. -/
def step (σ : Nat → ι) (F : LCtx ι τ → κ → Option ν) (s : St ι τ κ ν) :
    Op κ τ → St ι τ κ ν × Option (Option ν)
  | .push d => ({ next := s.next + 1, lctx := (σ s.next, d) :: s.lctx,
                  log := (σ s.next, d) :: s.log, cache := s.cache }, none)
  | .restore n => ({ next := s.next, lctx := s.lctx.drop n, log := s.log, cache := s.cache }, none)
  | .query k =>
    match cacheFind s.cache k with
    | some v => (s, some (some v))
    | none =>
      match F s.lctx k with
      | some v => ({ next := s.next, lctx := s.lctx, log := s.log,
                     cache := (k, v, s.lctx) :: s.cache }, some (some v))
      | none => (s, some none)

/-- One event, uncached. -/
def stepNC (σ : Nat → ι) (F : LCtx ι τ → κ → Option ν) (s : St ι τ κ ν) :
    Op κ τ → St ι τ κ ν × Option (Option ν)
  | .push d => ({ next := s.next + 1, lctx := (σ s.next, d) :: s.lctx,
                  log := (σ s.next, d) :: s.log, cache := s.cache }, none)
  | .restore n => ({ next := s.next, lctx := s.lctx.drop n, log := s.log, cache := s.cache }, none)
  | .query k => (s, some (F s.lctx k))

/-- Append a query's answer, if the event was a query. -/
def addAns {α : Type} : Option α → List α → List α
  | some a, l => a :: l
  | none, l => l

/-- Answers of the queries along a run, with the final state. -/
def run (σ : Nat → ι) (F : LCtx ι τ → κ → Option ν) :
    St ι τ κ ν → List (Op κ τ) → St ι τ κ ν × List (Option ν)
  | s, [] => (s, [])
  | s, op :: ops =>
    let r := step σ F s op
    let t := run σ F r.1 ops
    (t.1, addAns r.2 t.2)

def runNC (σ : Nat → ι) (F : LCtx ι τ → κ → Option ν) :
    St ι τ κ ν → List (Op κ τ) → St ι τ κ ν × List (Option ν)
  | s, [] => (s, [])
  | s, op :: ops =>
    let r := stepNC σ F s op
    let t := runNC σ F r.1 ops
    (t.1, addAns r.2 t.2)

/-- A checker created with initial context `Γ0` (empty on environment.cpp paths, the `_ind_fresh`
parameters in inductive.cpp): no name drawn, empty cache. -/
def init (Γ0 : LCtx ι τ) : St ι τ κ ν := { next := 0, lctx := Γ0, log := Γ0, cache := [] }

/-- The scope discipline: declarations and queries mention only declared free variables. -/
def OpOK (fvT : τ → ι → Prop) (fvK : κ → ι → Prop) (s : St ι τ κ ν) : Op κ τ → Prop
  | .push d => ∀ y, DeclFV fvT d y → InDom s.lctx y
  | .restore _ => True
  | .query k => ∀ y, fvK k y → InDom s.lctx y

def Scoped (σ : Nat → ι) (F : LCtx ι τ → κ → Option ν) (fvT : τ → ι → Prop)
    (fvK : κ → ι → Prop) : St ι τ κ ν → List (Op κ τ) → Prop
  | _, [] => True
  | s, op :: ops => OpOK fvT fvK s op ∧ Scoped σ F fvT fvK (step σ F s op).1 ops

/-- The cached function depends only on the declarations of a dependency-closed set of names
holding the key's free variables. -/
def Local (fvT : τ → ι → Prop) (fvK : κ → ι → Prop) (F : LCtx ι τ → κ → Option ν) : Prop :=
  ∀ (Γ1 Γ2 : LCtx ι τ) (k : κ) (S : ι → Prop), (∀ x, fvK k x → S x) →
    (∀ x d y, S x → findDecl Γ1 x = some d → DeclFV fvT d y → S y) →
    (∀ x, S x → findDecl Γ1 x = findDecl Γ2 x) → F Γ1 k = F Γ2 k

/-! ### Invariant -/

/-- `Γ` is a sub-map of `L`. -/
def Sub (Γ L : LCtx ι τ) : Prop := ∀ x d, findDecl Γ x = some d → findDecl L x = some d

variable (σ : Nat → ι) (F : LCtx ι τ → κ → Option ν) (fvT : τ → ι → Prop) (fvK : κ → ι → Prop)

structure Inv (s : St ι τ κ ν) : Prop where
  ws : WS fvT s.lctx
  sub : Sub s.lctx s.log
  fresh : ∀ j, s.next ≤ j → ¬ InDom s.log (σ j)
  cache : ∀ k v Γ, (k, v, Γ) ∈ s.cache →
    WS fvT Γ ∧ Sub Γ s.log ∧ (∀ y, fvK k y → InDom Γ y) ∧ F Γ k = some v

variable {σ F fvT fvK}

theorem findDecl_cons_ne {Γ : LCtx ι τ} {y x : ι} {d : Decl τ} (h : y ≠ x) :
    findDecl ((y, d) :: Γ) x = findDecl Γ x := by
  simp [findDecl, h]

theorem findDecl_cons_self (Γ : LCtx ι τ) (x : ι) (d : Decl τ) :
    findDecl ((x, d) :: Γ) x = some d := by
  simp [findDecl]

theorem ws_find {Γ : LCtx ι τ} (h : WS fvT Γ) :
    ∀ x d, findDecl Γ x = some d → ∀ y, DeclFV fvT d y → InDom Γ y := by
  induction Γ with
  | nil => intro x d hx; simp [findDecl] at hx
  | cons e Γ ih =>
    obtain ⟨z, dz⟩ := e
    intro x d hx y hy
    obtain ⟨h1, h2, h3⟩ := h
    by_cases hz : z = x
    · subst hz
      rw [findDecl_cons_self] at hx
      cases hx
      obtain ⟨d', hd'⟩ := h1 y hy
      by_cases hzy : z = y
      · subst hzy; exact ⟨_, findDecl_cons_self _ _ _⟩
      · exact ⟨d', by rw [findDecl_cons_ne hzy]; exact hd'⟩
    · rw [findDecl_cons_ne hz] at hx
      obtain ⟨d', hd'⟩ := ih h3 x d hx y hy
      by_cases hzy : z = y
      · subst hzy; exact ⟨_, findDecl_cons_self _ _ _⟩
      · exact ⟨d', by rw [findDecl_cons_ne hzy]; exact hd'⟩

theorem ws_drop : ∀ (n : Nat) (Γ : LCtx ι τ), WS fvT Γ → WS fvT (Γ.drop n) ∧ Sub (Γ.drop n) Γ
  | 0, Γ, h => ⟨h, fun _ _ hx => hx⟩
  | _ + 1, [], _ => ⟨trivial, fun _ _ hx => hx⟩
  | n + 1, (y, d) :: Γ, h => by
      obtain ⟨_, h2, h3⟩ := h
      obtain ⟨w, s⟩ := ws_drop n Γ h3
      refine ⟨w, fun x e hx => ?_⟩
      have hx' := s x e hx
      have hne : y ≠ x := by
        intro hyx; subst hyx; exact h2 ⟨e, hx'⟩
      rw [findDecl_cons_ne hne]; exact hx'

theorem sub_trans {A B C : LCtx ι τ} (h1 : Sub A B) (h2 : Sub B C) : Sub A C :=
  fun x d hx => h2 x d (h1 x d hx)

theorem sub_push {L : LCtx ι τ} {x : ι} (d : Decl τ) (hx : ¬ InDom L x) : Sub L ((x, d) :: L) := by
  intro y e hy
  have hne : x ≠ y := by intro hxy; subst hxy; exact hx ⟨e, hy⟩
  rw [findDecl_cons_ne hne]; exact hy

theorem cacheFind_mem : ∀ (c : List (κ × ν × LCtx ι τ)) (k : κ) (v : ν),
    cacheFind c k = some v → ∃ Γ, (k, v, Γ) ∈ c
  | [], _, _, h => by simp [cacheFind] at h
  | (k', v', Γ') :: c, k, v, h => by
      unfold cacheFind at h
      split at h
      · cases h; rename_i hk; subst hk; exact ⟨Γ', List.mem_cons_self⟩
      · obtain ⟨Γ, hm⟩ := cacheFind_mem c k v h
        exact ⟨Γ, List.mem_cons_of_mem _ hm⟩

/-- Two sub-maps of one log agree wherever both are defined. -/
theorem agree_of_sub {A B L : LCtx ι τ} (hA : Sub A L) (hB : Sub B L) {x : ι} {d1 d2 : Decl τ}
    (h1 : findDecl A x = some d1) (h2 : findDecl B x = some d2) : d1 = d2 := by
  have := (hA x d1 h1).symm.trans (hB x d2 h2)
  cases this; rfl

/-- The cached answer is the current answer: the heart of (c). -/
theorem cached_eq (hF : Local fvT fvK F) {Γ' Γ L : LCtx ι τ} {k : κ}
    (hws' : WS fvT Γ') (hws : WS fvT Γ) (hs' : Sub Γ' L) (hs : Sub Γ L)
    (hk' : ∀ y, fvK k y → InDom Γ' y) (hk : ∀ y, fvK k y → InDom Γ y) :
    F Γ' k = F Γ k := by
  refine hF Γ' Γ k (fun x => InDom Γ' x ∧ InDom Γ x) (fun x hx => ⟨hk' x hx, hk x hx⟩) ?_ ?_
  · intro x d y ⟨_, ⟨d2, h2⟩⟩ h1 hy
    have e := agree_of_sub hs' hs h1 h2
    subst e
    exact ⟨ws_find hws' x d h1 y hy, ws_find hws x d h2 y hy⟩
  · intro x ⟨⟨d1, h1⟩, ⟨d2, h2⟩⟩
    rw [h1, h2, agree_of_sub hs' hs h1 h2]

theorem inv_step (hσ : ∀ i j, σ i = σ j → i = j) (hF : Local fvT fvK F) (s : St ι τ κ ν)
    (op : Op κ τ) (hi : Inv σ F fvT fvK s) (hop : OpOK fvT fvK s op) :
    Inv σ F fvT fvK (step σ F s op).1 ∧
      (step σ F s op).1.lctx = (stepNC σ F s op).1.lctx ∧
      (step σ F s op).1.next = (stepNC σ F s op).1.next ∧
      (step σ F s op).1.log = (stepNC σ F s op).1.log ∧
      (step σ F s op).2 = (stepNC σ F s op).2 := by
  cases op with
  | push d =>
    have hx : ¬ InDom s.log (σ s.next) := hi.fresh s.next (Nat.le_refl _)
    have hsl : Sub s.log ((σ s.next, d) :: s.log) := sub_push d hx
    refine ⟨⟨?_, ?_, ?_, ?_⟩, rfl, rfl, rfl, rfl⟩
    · exact ⟨hop, fun ⟨e, he⟩ => hx ⟨e, hi.sub _ _ he⟩, hi.ws⟩
    · intro y e hy
      show findDecl ((σ s.next, d) :: s.log) y = some e
      by_cases hxy : σ s.next = y
      · subst hxy
        have : findDecl ((σ s.next, d) :: s.lctx) (σ s.next) = some d := findDecl_cons_self _ _ _
        have hy' : findDecl ((σ s.next, d) :: s.lctx) (σ s.next) = some e := hy
        rw [this] at hy'; cases hy'; exact findDecl_cons_self _ _ _
      · have hy' : findDecl ((σ s.next, d) :: s.lctx) y = some e := hy
        rw [findDecl_cons_ne hxy] at hy'
        rw [findDecl_cons_ne hxy]; exact hi.sub _ _ hy'
    · intro j hj ⟨e, he⟩
      have hne : σ s.next ≠ σ j := by
        intro h; have := hσ _ _ h; subst this; exact Nat.not_succ_le_self _ hj
      have he' : findDecl ((σ s.next, d) :: s.log) (σ j) = some e := he
      rw [findDecl_cons_ne hne] at he'
      exact hi.fresh j (Nat.le_trans (Nat.le_succ _) hj) ⟨e, he'⟩
    · intro k v Γ hm
      obtain ⟨a, b, c, e⟩ := hi.cache k v Γ hm
      exact ⟨a, sub_trans b hsl, c, e⟩
  | restore n =>
    obtain ⟨w, sb⟩ := ws_drop n s.lctx hi.ws
    exact ⟨⟨w, sub_trans sb hi.sub, hi.fresh, hi.cache⟩, rfl, rfl, rfl, rfl⟩
  | query k =>
    simp only [step, stepNC]
    cases hc : cacheFind s.cache k with
    | some v =>
      obtain ⟨Γ, hm⟩ := cacheFind_mem _ _ _ hc
      obtain ⟨a, b, c, e⟩ := hi.cache k v Γ hm
      refine ⟨hi, rfl, rfl, rfl, ?_⟩
      show some (some v) = some (F s.lctx k)
      rw [← cached_eq hF a hi.ws b hi.sub c hop, e]
    | none =>
      cases hv : F s.lctx k with
      | some v =>
        refine ⟨⟨hi.ws, hi.sub, hi.fresh, ?_⟩, rfl, rfl, rfl, rfl⟩
        intro k' v' Γ hm
        rcases List.mem_cons.1 hm with h | h
        · cases h; exact ⟨hi.ws, hi.sub, hop, hv⟩
        · exact hi.cache k' v' Γ h
      | none => exact ⟨hi, rfl, rfl, rfl, rfl⟩

theorem inv_init (hσ0 : ∀ j, ¬ InDom Γ0 (σ j)) (hws : WS fvT Γ0) :
    Inv σ F fvT fvK (init Γ0 : St ι τ κ ν) :=
  ⟨hws, fun _ _ h => h, fun j _ => hσ0 j, fun _ _ _ h => by simp [init] at h⟩

theorem run_inv (hσ : ∀ i j, σ i = σ j → i = j) (hF : Local fvT fvK F) :
    ∀ (ops : List (Op κ τ)) (s : St ι τ κ ν), Inv σ F fvT fvK s → Scoped σ F fvT fvK s ops →
      Inv σ F fvT fvK (run σ F s ops).1
  | [], _, hi, _ => hi
  | op :: ops, s, hi, ⟨hop, hs⟩ => run_inv hσ hF ops _ (inv_step hσ hF s op hi hop).1 hs

theorem run_append (s : St ι τ κ ν) :
    ∀ ops1 ops2 : List (Op κ τ), (run σ F s (ops1 ++ ops2)).1 = (run σ F (run σ F s ops1).1 ops2).1
  | [], _ => rfl
  | op :: ops1, ops2 => run_append (step σ F s op).1 ops1 ops2

theorem scoped_append (s : St ι τ κ ν) :
    ∀ ops1 ops2 : List (Op κ τ), Scoped σ F fvT fvK s (ops1 ++ ops2) →
      Scoped σ F fvT fvK s ops1 ∧ Scoped σ F fvT fvK (run σ F s ops1).1 ops2
  | [], _, h => ⟨trivial, h⟩
  | op :: ops1, ops2, ⟨h1, h2⟩ =>
    let r := scoped_append (step σ F s op).1 ops1 ops2 h2
    ⟨⟨h1, r.1⟩, r.2⟩

theorem log_mono (hσ : ∀ i j, σ i = σ j → i = j) (hF : Local fvT fvK F) :
    ∀ (ops : List (Op κ τ)) (s : St ι τ κ ν), Inv σ F fvT fvK s → Scoped σ F fvT fvK s ops →
      Sub s.log (run σ F s ops).1.log
  | [], _, _, _ => fun _ _ h => h
  | op :: ops, s, hi, ⟨hop, hs⟩ => by
      have hi' := (inv_step hσ hF s op hi hop).1
      refine sub_trans ?_ (log_mono hσ hF ops _ hi' hs)
      cases op with
      | push d => exact sub_push d (hi.fresh s.next (Nat.le_refl _))
      | restore n => exact fun _ _ h => h
      | query k =>
        show Sub s.log (step σ F s (.query k)).1.log
        simp only [step]
        split
        · exact fun _ _ h => h
        · split <;> exact fun _ _ h => h

/-! ### Theorems -/

/-- (c) Fixed declarations: within one checker, a name declared in an earlier context and in a
later one has the same declaration in both. -/
theorem decl_fixed (hσ : ∀ i j, σ i = σ j → i = j) (hF : Local fvT fvK F)
    {Γ0 : LCtx ι τ} (hσ0 : ∀ j, ¬ InDom Γ0 (σ j)) (hws : WS fvT Γ0)
    (ops1 ops2 : List (Op κ τ)) (hops : Scoped σ F fvT fvK (init Γ0) (ops1 ++ ops2))
    {x : ι} {d1 d2 : Decl τ}
    (h1 : findDecl (run σ F (init Γ0) ops1).1.lctx x = some d1)
    (h2 : findDecl (run σ F (init Γ0) (ops1 ++ ops2)).1.lctx x = some d2) : d1 = d2 := by
  obtain ⟨sc1, sc2⟩ := scoped_append _ ops1 ops2 hops
  have i0 : Inv σ F fvT fvK (init Γ0 : St ι τ κ ν) := inv_init hσ0 hws
  have i1 := run_inv hσ hF ops1 _ i0 sc1
  have i2 := run_inv hσ hF (ops1 ++ ops2) _ i0 hops
  rw [run_append] at h2 i2
  have m := log_mono hσ hF ops2 _ i1 sc2
  exact agree_of_sub (sub_trans i1.sub m) i2.sub h1 h2

/-- (c) Cache validity: every entry of the cache was computed (by `F`) in a context that holds
the key's free variables and agrees with the current context on every name both hold. -/
theorem cache_valid (hσ : ∀ i j, σ i = σ j → i = j) (hF : Local fvT fvK F)
    {Γ0 : LCtx ι τ} (hσ0 : ∀ j, ¬ InDom Γ0 (σ j)) (hws : WS fvT Γ0)
    (ops : List (Op κ τ)) (hops : Scoped σ F fvT fvK (init Γ0) ops)
    (k : κ) (v : ν) (Γ : LCtx ι τ) (hm : (k, v, Γ) ∈ (run σ F (init Γ0) ops).1.cache) :
    F Γ k = some v ∧ (∀ y, fvK k y → InDom Γ y) ∧
      ∀ x d1 d2, findDecl Γ x = some d1 →
        findDecl (run σ F (init Γ0) ops).1.lctx x = some d2 → d1 = d2 := by
  have i := run_inv hσ hF ops _ (inv_init hσ0 hws) hops
  obtain ⟨_, b, c, e⟩ := i.cache k v Γ hm
  exact ⟨e, c, fun x d1 d2 h1 h2 => agree_of_sub b i.sub h1 h2⟩

theorem stepNC_congr {s t : St ι τ κ ν} (op : Op κ τ) (hl : s.lctx = t.lctx)
    (hn : s.next = t.next) (hg : s.log = t.log) :
    (stepNC σ F s op).1.lctx = (stepNC σ F t op).1.lctx ∧
      (stepNC σ F s op).1.next = (stepNC σ F t op).1.next ∧
      (stepNC σ F s op).1.log = (stepNC σ F t op).1.log ∧
      (stepNC σ F s op).2 = (stepNC σ F t op).2 := by
  cases op <;> simp [stepNC, hl, hn, hg]

theorem run_eq_runNC_gen (hσ : ∀ i j, σ i = σ j → i = j) (hF : Local fvT fvK F) :
    ∀ (ops : List (Op κ τ)) (s t : St ι τ κ ν), Inv σ F fvT fvK s →
      s.lctx = t.lctx → s.next = t.next → s.log = t.log → Scoped σ F fvT fvK s ops →
      (run σ F s ops).2 = (runNC σ F t ops).2
  | [], _, _, _, _, _, _, _ => rfl
  | op :: ops, s, t, hi, hl, hn, hg, ⟨hop, hs⟩ => by
      obtain ⟨hi', el, en, eg, ea⟩ := inv_step hσ hF s op hi hop
      obtain ⟨cl, cn, cg, ca⟩ := stepNC_congr (σ := σ) (F := F) op hl hn hg
      have ih := run_eq_runNC_gen hσ hF ops (step σ F s op).1 (stepNC σ F t op).1 hi'
        (el.trans cl) (en.trans cn) (eg.trans cg) hs
      show addAns (step σ F s op).2 (run σ F (step σ F s op).1 ops).2 =
        addAns (stepNC σ F t op).2 (runNC σ F (stepNC σ F t op).1 ops).2
      rw [ih, ea, ca]

/-- (c) Transparency: with fresh names and a local cached function, the cached checker answers
every query of every scoped run exactly as the uncached one. -/
theorem run_eq_runNC (hσ : ∀ i j, σ i = σ j → i = j) (hF : Local fvT fvK F)
    {Γ0 : LCtx ι τ} (hσ0 : ∀ j, ¬ InDom Γ0 (σ j)) (hws : WS fvT Γ0)
    (ops : List (Op κ τ)) (hops : Scoped σ F fvT fvK (init Γ0) ops) :
    (run σ F (init Γ0) ops).2 = (runNC σ F (init Γ0) ops).2 :=
  run_eq_runNC_gen hσ hF ops _ _ (inv_init hσ0 hws) rfl rfl rfl hops

/-- (b) A drawn name never occurs in an input scoped in the initial context. -/
theorem gen_not_input {Γ0 : LCtx ι τ} (hσ0 : ∀ j, ¬ InDom Γ0 (σ j)) (t : τ)
    (ht : ∀ y, fvT t y → InDom Γ0 y) (j : Nat) : ¬ fvT t (σ j) :=
  fun h => hσ0 j (ht _ h)

end Model

/-! ## Instances -/

/-- The type checker's supply meets the hypotheses: injective, and disjoint from an initial
context whose names do not begin with `_kernel_fresh` (empty on environment.cpp paths; the
`_ind_fresh` parameters in inductive.cpp, `kernel_ne_ind`). -/
theorem kernel_run_eq_runNC {τ κ ν : Type} [DecidableEq κ]
    {fvK : κ → Name → Prop} {fvT : τ → Name → Prop} {F : LCtx Name τ → κ → Option ν}
    (hF : Local fvT fvK F) {Γ0 : LCtx Name τ}
    (hΓ0 : ∀ x, InDom Γ0 x → ¬ kernelFresh <+: x) (hws : WS fvT Γ0)
    (ops : List (Op κ τ)) (hops : Scoped kernelName F fvT fvK (init Γ0) ops) :
    (run kernelName F (init Γ0) ops).2 = (runNC kernelName F (init Γ0) ops).2 :=
  run_eq_runNC (nameAt_injective uintMax kernelFresh uintMax_pos) hF
    (fun j h => nameAt_ne_of_not_prefix uintMax kernelFresh uintMax_pos _ (hΓ0 _ h) j rfl) hws ops hops

/-! ## Non-degeneracy -/

section Examples

/-- `infer_fvar`: the type of a declared free variable. -/
def findType {ι τ : Type} [DecidableEq ι] (Γ : LCtx ι τ) (x : ι) : Option τ :=
  (findDecl Γ x).map Decl.type

/-- The fvar-type oracle is local, and not constant. -/
theorem findType_local {ι τ : Type} [DecidableEq ι] (fvT : τ → ι → Prop) :
    Local fvT (fun k x => x = k) (findType (ι := ι) (τ := τ)) := by
  intro Γ1 Γ2 k S hk _ hag
  unfold findType; rw [hag k (hk k rfl)]

/-- Terms with no free variables, for the examples. -/
def noFV (_ : Nat) (_ : Nat) : Prop := False

/-- A checker that declares `σ 0 : 0`, queries it, and gives its cache to a second checker
(generator restarted, as every new `type_checker::state` restarts it), which declares `σ 0 : 1`
and queries it: the cached answer is the first checker's. Both runs are scoped. -/
theorem restart_stale :
    let F := findType (ι := Nat) (τ := Nat)
    let s1 := (run id F (init []) [.push ⟨0, none⟩, .query 0]).1
    let s2 : St Nat Nat Nat Nat := { next := 0, lctx := [], log := [], cache := s1.cache }
    Scoped id F noFV (fun k x => x = k) (init []) [.push ⟨0, none⟩, .query 0] ∧
      Scoped id F noFV (fun k x => x = k) s2 [.push ⟨1, none⟩, .query 0] ∧
      (run id F s2 [.push ⟨1, none⟩, .query 0]).2 = [some 0] ∧
      (runNC id F s2 [.push ⟨1, none⟩, .query 0]).2 = [some 1] := by
  have nd : ∀ (d : Decl Nat) (y : Nat), ¬ DeclFV noFV d y := by
    intro d y h; rcases h with h | ⟨_, _, h⟩ <;> exact h
  refine ⟨⟨fun _ h => absurd h (nd _ _), ⟨fun y hy => ⟨⟨0, none⟩, ?_⟩, trivial⟩⟩,
    ⟨fun _ h => absurd h (nd _ _), ⟨fun y hy => ⟨⟨1, none⟩, ?_⟩, trivial⟩⟩, rfl, rfl⟩
  · subst hy; rfl
  · subst hy; rfl

/-- The CVE-2026-72711 shape: a free variable queried after its scope closed is answered from
the cache, where the uncached check throws (`infer_fvar`: unknown free variable). The run is not
scoped; the closure check is what keeps the input's free variables out (`scoped_input`). -/
theorem unscoped_stale :
    let F := findType (ι := Nat) (τ := Nat)
    let ops : List (Op Nat Nat) := [.push ⟨0, none⟩, .query 0, .restore 1, .query 0]
    ¬ Scoped id F noFV (fun k x => x = k) (init []) ops ∧
      (run id F (init []) ops).2 = [some 0, some 0] ∧
      (runNC id F (init []) ops).2 = [some 0, none] := by
  refine ⟨?_, rfl, rfl⟩
  intro ⟨_, _, _, h, _⟩
  obtain ⟨d, hd⟩ := h 0 rfl
  cases hd

end Examples

/-! ## The closure check discharges the scope discipline for the input -/

section OnExpr
open Formalization.Kernel.Expr (Expr)
open Formalization.Kernel.Expr.Expr (anyFVar instantiateRevFV)
open Formalization.Kernel.ExprData (Ctx data ofExpr checkNoMVarNoFVar)

/-- Free variables of a mirror term. The mirror's identifier `j` stands for the `j`-th drawn
name; `nameAt_injective` makes that a bijection onto the drawn names. -/
def fvE (e : Expr) (x : Nat) : Prop := anyFVar (fun y => y == x) e = true

/-- (b) An input that passes `check_no_metavar_no_fvar` has no free variable, so it is scoped in
every context and meets no drawn name. -/
theorem scoped_input (C : Ctx Formalization.Kernel.Level.Level) {e : Expr}
    (h : checkNoMVarNoFVar (data C (ofExpr e)) = true) (x : Nat) : ¬ fvE e x := by
  intro hx
  have he : anyFVar (fun _ => true) e = false := by
    rw [← Formalization.Kernel.ExprData.occFVar_ofExpr]
    exact ((Formalization.Kernel.ExprData.checkNoMVarNoFVar_iff C _).1 h).1
  rw [Formalization.Kernel.ExprData.anyFVar_mono (fun _ _ => rfl) e hx] at he
  exact absurd he (by decide)

/-- (b) After the checker opens the input's binders with declared free variables `ps`
(`instantiate_rev` in `infer_lambda`, `infer_pi`, `infer_let`), the opened term is scoped. -/
theorem scoped_open (C : Ctx Formalization.Kernel.Level.Level) {e : Expr}
    (h : checkNoMVarNoFVar (data C (ofExpr e)) = true) (ps : List Nat) (k : Nat)
    {τ : Type} {Γ : LCtx Nat τ} (hps : ∀ x, x ∈ ps → InDom Γ x) :
    ∀ x, fvE (instantiateRevFV ps e k) x → InDom Γ x := by
  intro x hx
  have hc := Formalization.Kernel.ExprData.check_instantiateRevFV C h ps k
  by_cases hm : x ∈ ps
  · exact hps x hm
  · have : anyFVar (fun y => !ps.contains y) (instantiateRevFV ps e k) = true := by
      refine Formalization.Kernel.ExprData.anyFVar_mono ?_ _ hx
      intro y hy
      have hyx : y = x := by simpa using hy
      subst hyx
      simpa using hm
    rw [hc] at this
    exact absurd this (by decide)

end OnExpr

end Formalization.Kernel.FVarCache
