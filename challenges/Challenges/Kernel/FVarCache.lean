/-
Challenge for Formalization/Kernel/FVarCache.lean (fresh free variables and the kernel caches;
drafted for TB-K-FVARCACHE under TB-K-DEFEQ).

Written by hand from the solution's source. The claims: the names one `name_generator` draws are
pairwise distinct across the `UINT_MAX` rollover and extend its prefix properly
(`nameAt_injective`, `nameAt_prefix`, `nameAt_ne_of_not_prefix`), so the type checker's names never
meet the inductive module's (`kernel_ne_ind`, `kernel_ne_nested`); in a scoped run of one checker
with an injective name supply, a declared name keeps its declaration (`decl_fixed`), every cache
entry was computed in a context that agrees with the current one (`cache_valid`), and with a local
cached function the cached run answers as the uncached run (`run_eq_runNC`,
`kernel_run_eq_runNC`); the closure check makes the input and the opened input scoped
(`scoped_input`, `scoped_open`). Non-degeneracy: `findType_local`, `restart_stale`,
`unscoped_stale`, `kernelName_first`. No definition holes; no derived instances.
-/
import Challenges.Kernel.ExprData

namespace Formalization.Kernel.FVarCache

abbrev Name := List (String ⊕ Nat)

structure NGen where
  pre : Name
  idx : Nat

def next (M : Nat) (g : NGen) : Name × NGen :=
  let g' : NGen := if g.idx = M then { pre := g.pre ++ [Sum.inr g.idx], idx := 0 } else g
  (g'.pre ++ [Sum.inr g'.idx], { pre := g'.pre, idx := g'.idx + 1 })

def adv (M : Nat) : Nat → NGen → NGen
  | 0, g => g
  | j + 1, g => adv M j (next M g).2

def nameAt (M : Nat) (p : Name) (j : Nat) : Name := (next M (adv M j { pre := p, idx := 0 })).1

def uintMax : Nat := 4294967295

def kernelFresh : Name := [Sum.inl "_kernel_fresh"]

def indFresh : Name := [Sum.inl "_ind_fresh"]

def nestedFresh : Name := [Sum.inl "_nested_fresh"]

def kernelName (j : Nat) : Name := nameAt uintMax kernelFresh j

section Gen

variable (M : Nat) (p : Name)

theorem nameAt_injective (hM : 0 < M) (i j : Nat) : nameAt M p i = nameAt M p j → i = j := sorry

theorem nameAt_prefix (hM : 0 < M) (j : Nat) : ∃ t, nameAt M p j = p ++ t ∧ t ≠ [] := sorry

theorem nameAt_ne_of_not_prefix (hM : 0 < M) (n : Name) (hn : ¬ p <+: n) (j : Nat) :
    nameAt M p j ≠ n := sorry

end Gen

theorem uintMax_pos : 0 < uintMax := sorry

theorem nameAt_disjoint (M1 M2 : Nat) (h1 : 0 < M1) (h2 : 0 < M2) (s1 s2 : String)
    (hs : s1 ≠ s2) (i j : Nat) : nameAt M1 [Sum.inl s1] i ≠ nameAt M2 [Sum.inl s2] j := sorry

theorem kernel_ne_ind (i j : Nat) : kernelName i ≠ nameAt uintMax indFresh j := sorry

theorem kernel_ne_nested (i j : Nat) : kernelName i ≠ nameAt uintMax nestedFresh j := sorry

theorem kernelName_first : kernelName 0 = [Sum.inl "_kernel_fresh", Sum.inr 0] := sorry

structure Decl (τ : Type) where
  type : τ
  val : Option τ

abbrev LCtx (ι τ : Type) := List (ι × Decl τ)

section Model

set_option linter.unusedSectionVars false

variable {ι τ κ ν : Type} [DecidableEq ι] [DecidableEq κ]

def findDecl : LCtx ι τ → ι → Option (Decl τ)
  | [], _ => none
  | (y, d) :: Γ, x => if y = x then some d else findDecl Γ x

def InDom (Γ : LCtx ι τ) (x : ι) : Prop := ∃ d, findDecl Γ x = some d

def DeclFV (fvT : τ → ι → Prop) (d : Decl τ) (y : ι) : Prop :=
  fvT d.type y ∨ ∃ v, d.val = some v ∧ fvT v y

def WS (fvT : τ → ι → Prop) : LCtx ι τ → Prop
  | [] => True
  | (x, d) :: Γ => (∀ y, DeclFV fvT d y → InDom Γ y) ∧ ¬ InDom Γ x ∧ WS fvT Γ

inductive Op (κ τ : Type) where
  /-- `m_lctx.mk_local_decl(m_st->m_ngen, ...)`. -/
  | push (d : Decl τ)
  /-- the `flet<local_ctx>` restore: drop the `n` newest declarations. -/
  | restore (n : Nat)
  /-- a cached call (`infer_type_core`, `whnf_core`, `whnf`, `is_def_eq`). -/
  | query (k : κ)

structure St (ι τ κ ν : Type) where
  next : Nat
  lctx : LCtx ι τ
  log : LCtx ι τ
  cache : List (κ × ν × LCtx ι τ)

def cacheFind : List (κ × ν × LCtx ι τ) → κ → Option ν
  | [], _ => none
  | (k', v, _) :: c, k => if k' = k then some v else cacheFind c k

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

def stepNC (σ : Nat → ι) (F : LCtx ι τ → κ → Option ν) (s : St ι τ κ ν) :
    Op κ τ → St ι τ κ ν × Option (Option ν)
  | .push d => ({ next := s.next + 1, lctx := (σ s.next, d) :: s.lctx,
                  log := (σ s.next, d) :: s.log, cache := s.cache }, none)
  | .restore n => ({ next := s.next, lctx := s.lctx.drop n, log := s.log, cache := s.cache }, none)
  | .query k => (s, some (F s.lctx k))

def addAns {α : Type} : Option α → List α → List α
  | some a, l => a :: l
  | none, l => l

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

def init (Γ0 : LCtx ι τ) : St ι τ κ ν := { next := 0, lctx := Γ0, log := Γ0, cache := [] }

def OpOK (fvT : τ → ι → Prop) (fvK : κ → ι → Prop) (s : St ι τ κ ν) : Op κ τ → Prop
  | .push d => ∀ y, DeclFV fvT d y → InDom s.lctx y
  | .restore _ => True
  | .query k => ∀ y, fvK k y → InDom s.lctx y

def Scoped (σ : Nat → ι) (F : LCtx ι τ → κ → Option ν) (fvT : τ → ι → Prop)
    (fvK : κ → ι → Prop) : St ι τ κ ν → List (Op κ τ) → Prop
  | _, [] => True
  | s, op :: ops => OpOK fvT fvK s op ∧ Scoped σ F fvT fvK (step σ F s op).1 ops

def Local (fvT : τ → ι → Prop) (fvK : κ → ι → Prop) (F : LCtx ι τ → κ → Option ν) : Prop :=
  ∀ (Γ1 Γ2 : LCtx ι τ) (k : κ) (S : ι → Prop), (∀ x, fvK k x → S x) →
    (∀ x d y, S x → findDecl Γ1 x = some d → DeclFV fvT d y → S y) →
    (∀ x, S x → findDecl Γ1 x = findDecl Γ2 x) → F Γ1 k = F Γ2 k

variable {σ : Nat → ι} {F : LCtx ι τ → κ → Option ν} {fvT : τ → ι → Prop} {fvK : κ → ι → Prop}

theorem decl_fixed (hσ : ∀ i j, σ i = σ j → i = j) (hF : Local fvT fvK F)
    {Γ0 : LCtx ι τ} (hσ0 : ∀ j, ¬ InDom Γ0 (σ j)) (hws : WS fvT Γ0)
    (ops1 ops2 : List (Op κ τ)) (hops : Scoped σ F fvT fvK (init Γ0) (ops1 ++ ops2))
    {x : ι} {d1 d2 : Decl τ}
    (h1 : findDecl (run σ F (init Γ0) ops1).1.lctx x = some d1)
    (h2 : findDecl (run σ F (init Γ0) (ops1 ++ ops2)).1.lctx x = some d2) : d1 = d2 := sorry

theorem cache_valid (hσ : ∀ i j, σ i = σ j → i = j) (hF : Local fvT fvK F)
    {Γ0 : LCtx ι τ} (hσ0 : ∀ j, ¬ InDom Γ0 (σ j)) (hws : WS fvT Γ0)
    (ops : List (Op κ τ)) (hops : Scoped σ F fvT fvK (init Γ0) ops)
    (k : κ) (v : ν) (Γ : LCtx ι τ) (hm : (k, v, Γ) ∈ (run σ F (init Γ0) ops).1.cache) :
    F Γ k = some v ∧ (∀ y, fvK k y → InDom Γ y) ∧
      ∀ x d1 d2, findDecl Γ x = some d1 →
        findDecl (run σ F (init Γ0) ops).1.lctx x = some d2 → d1 = d2 := sorry

theorem run_eq_runNC (hσ : ∀ i j, σ i = σ j → i = j) (hF : Local fvT fvK F)
    {Γ0 : LCtx ι τ} (hσ0 : ∀ j, ¬ InDom Γ0 (σ j)) (hws : WS fvT Γ0)
    (ops : List (Op κ τ)) (hops : Scoped σ F fvT fvK (init Γ0) ops) :
    (run σ F (init Γ0) ops).2 = (runNC σ F (init Γ0) ops).2 := sorry

theorem gen_not_input {Γ0 : LCtx ι τ} (hσ0 : ∀ j, ¬ InDom Γ0 (σ j)) (t : τ)
    (ht : ∀ y, fvT t y → InDom Γ0 y) (j : Nat) : ¬ fvT t (σ j) := sorry

end Model

theorem kernel_run_eq_runNC {τ κ ν : Type} [DecidableEq κ]
    {fvK : κ → Name → Prop} {fvT : τ → Name → Prop} {F : LCtx Name τ → κ → Option ν}
    (hF : Local fvT fvK F) {Γ0 : LCtx Name τ}
    (hΓ0 : ∀ x, InDom Γ0 x → ¬ kernelFresh <+: x) (hws : WS fvT Γ0)
    (ops : List (Op κ τ)) (hops : Scoped kernelName F fvT fvK (init Γ0) ops) :
    (run kernelName F (init Γ0) ops).2 = (runNC kernelName F (init Γ0) ops).2 := sorry

section Examples

def findType {ι τ : Type} [DecidableEq ι] (Γ : LCtx ι τ) (x : ι) : Option τ :=
  (findDecl Γ x).map Decl.type

theorem findType_local {ι τ : Type} [DecidableEq ι] (fvT : τ → ι → Prop) :
    Local fvT (fun k x => x = k) (findType (ι := ι) (τ := τ)) := sorry

def noFV (_ : Nat) (_ : Nat) : Prop := False

theorem restart_stale :
    let F := findType (ι := Nat) (τ := Nat)
    let s1 := (run id F (init []) [.push ⟨0, none⟩, .query 0]).1
    let s2 : St Nat Nat Nat Nat := { next := 0, lctx := [], log := [], cache := s1.cache }
    Scoped id F noFV (fun k x => x = k) (init []) [.push ⟨0, none⟩, .query 0] ∧
      Scoped id F noFV (fun k x => x = k) s2 [.push ⟨1, none⟩, .query 0] ∧
      (run id F s2 [.push ⟨1, none⟩, .query 0]).2 = [some 0] ∧
      (runNC id F s2 [.push ⟨1, none⟩, .query 0]).2 = [some 1] := sorry

theorem unscoped_stale :
    let F := findType (ι := Nat) (τ := Nat)
    let ops : List (Op Nat Nat) := [.push ⟨0, none⟩, .query 0, .restore 1, .query 0]
    ¬ Scoped id F noFV (fun k x => x = k) (init []) ops ∧
      (run id F (init []) ops).2 = [some 0, some 0] ∧
      (runNC id F (init []) ops).2 = [some 0, none] := sorry

end Examples

section OnExpr

open Formalization.Kernel.Expr (Expr)

open Formalization.Kernel.Expr.Expr (anyFVar instantiateRevFV)

open Formalization.Kernel.ExprData (Ctx data ofExpr checkNoMVarNoFVar)

def fvE (e : Expr) (x : Nat) : Prop := anyFVar (fun y => y == x) e = true

theorem scoped_input (C : Ctx Formalization.Kernel.Level.Level) {e : Expr}
    (h : checkNoMVarNoFVar (data C (ofExpr e)) = true) (x : Nat) : ¬ fvE e x := sorry

theorem scoped_open (C : Ctx Formalization.Kernel.Level.Level) {e : Expr}
    (h : checkNoMVarNoFVar (data C (ofExpr e)) = true) (ps : List Nat) (k : Nat)
    {τ : Type} {Γ : LCtx Nat τ} (hps : ∀ x, x ∈ ps → InDom Γ x) :
    ∀ x, fvE (instantiateRevFV ps e k) x → InDom Γ x := sorry

end OnExpr

end Formalization.Kernel.FVarCache

