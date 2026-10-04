/-
The kernel's de Bruijn operations at 470d5ce, on the term mirror of Formalization/Kernel/Expr.lean:
`instantiate` and `instantiate_rev` (instantiate.cpp 15-42, 99-118), `abstract` (abstract.cpp
14-32), `lift_loose_bvars`, `lower_loose_bvars` and `has_loose_bvar` (expr.cpp 389-466),
`mk_rev_app` and `get_app_rev_args` (expr.cpp 216-224, 257-264), the beta step of `whnf_core`
(type_checker.cpp 509-524), `apply_beta` and `is_head_beta` (instantiate.cpp 164-198), and
`cheap_beta_reduce` (instantiate.cpp 211-230), each with the early exits it takes on the cached
loose bound-variable range or the cached `has_fvar` flag.

What is proved, against a substitution semantics written separately (`rename`, `subst`, `up`,
`scons`: parallel substitution on de Bruijn indices, lifted under binders):

1. Each operation is that semantics, early exits included: `lift_eq`, `lower_eq` (given the
   C++ precondition `d ≤ s`), `instantiate_eq`, `instantiateRev_eq`, `hasLooseBVar_iff` (against
   TB-K-EXPRDATA's `LooseIn`), `abstract_eq`. Under `k` binders the `j`-th substituted term is
   lifted by `k` (`upN_add`).
2. Round trips: abstracting closed terms and instantiating with the same free variables is the
   identity (`instantiateRev_abstract`); instantiating with distinct free variables that do not
   occur and abstracting them is the identity on terms whose loose range is within the list
   (`abstract_instantiateRev`).
3. Lifting and lowering compose (`lift_lift`, `lower_lift`, `instantiate_lift`), and lowering is
   instantiation at a variable that does not occur (`lower_eq_instantiate`, the dead-let branch
   of `local_ctx::mk_binding`).
4. The loose range after each operation is bounded as the C++ assumes (`range_instantiate`,
   `range_instantiate_closed`, `range_instantiateRev_closed`, `range_lift`, `range_lower`,
   `range_abstract`).
5. Beta: `mk_rev_app f n args` applies `args[n-1], …, args[0]` (`mkRevApp_eq`) and
   `get_app_rev_args` lists the arguments last first (`getAppRevArgs_mkAppN`); so the beta step
   of `whnf_core` on `(λ x₁ … xₘ. b) a₁ … aₘ a'…` instantiates `b` with `[aₘ, …, a₁]` (the
   last argument for bound variable 0) and applies the rest in order (`betaStep_lams`), which is
   `m` successive one-argument beta steps (`betaSeq_lams`). `apply_beta` with its default flags
   computes the same (`applyBeta_eq_betaStep`), and `cheap_beta_reduce` returns its input or that
   reduct (`cheapBeta_sound`).
6. Non-degeneracy: wrong-order and off-by-one mirrors are refuted on concrete terms (`*_refuted`).

Modelling. Indices and offsets are `Nat`: the C++ overflow guards (`s1 < s`, `h < s1`) cannot
fire, and `vidx.is_small()` holds below the range panic bound (TB-K-EXPRDATA, `panics_iff`). The
range is the mirror's `range`, equal to TB-K-EXPRDATA's `lbr` (`range_eq_lbr`), which is exactly
what the cached word holds (`range_data`). `replace` is mirrored without its cache (keyed on
pointer and offset; the callbacks are pure). `apply_beta` is mirrored for `zeta = false`, its
default; nothing in src/kernel calls `apply_beta` or `head_beta_reduce` at this pin. No
metavariables (the exported `lean_expr_abstract` also abstracts them; the kernel's does not).

No theorem here reaches `omega`, `Nat.gcd`, `Lean.Syntax` or `LawfulGetElem`
(tests/KernelExposure.lean).

Crux record (CONTRACT.md). Hard step: the offsets, that the value substituted under `k` binders
is lifted by exactly `k`, and that the bound variables above the substituted block drop by the
block's length. Disposition: proved, through the substitution calculus (`subst_subst`,
`rename_subst`, `upN_lt`, `upN_add`), not by unfolding the code against itself. Second: the
argument order of the beta step, which mixes a reversed buffer, a sub-array at an offset, and
`mk_rev_app`. Disposition: proved (`betaStep_lams`), and the two plausible wrong orders are
refuted.
-/
import Formalization.Kernel.ExprData

namespace Formalization.Kernel.DeBruijn

open Formalization.Kernel.Expr (Expr)
open Formalization.Kernel.Expr.Expr (mkAppN getAppFn getAppArgs liftLoose instantiate1 anyFVar)
open Formalization.Kernel.ExprData (lbr ofExpr LooseIn looseIn_lt)

/-! ## Lists, without the core lemmas that reach `omega` -/

/-- `subst[i]`, with a default outside the list (never read by the C++). -/
def nth {α : Type} (d : α) : List α → Nat → α
  | [], _ => d
  | a :: _, 0 => a
  | _ :: l, i + 1 => nth d l i

/-- The ids of a list of free variables, as terms. -/
def fvars (ps : List Nat) : List Expr := ps.map .fvar

theorem len_append {α : Type} : ∀ (l l' : List α), (l ++ l').length = l.length + l'.length
  | [], l' => (Nat.zero_add _).symm
  | _ :: l, l' => by
      show (l ++ l').length + 1 = (l.length + 1) + l'.length
      rw [len_append l l', Nat.add_right_comm]

theorem len_reverse {α : Type} : ∀ (l : List α), l.reverse.length = l.length
  | [] => rfl
  | a :: l => by rw [List.reverse_cons, len_append, len_reverse l]; rfl

theorem len_map {α β : Type} (f : α → β) : ∀ (l : List α), (l.map f).length = l.length
  | [] => rfl
  | _ :: l => congrArg (· + 1) (len_map f l)

theorem nth_append_left {α : Type} (d : α) : ∀ (l l' : List α) (i : Nat), i < l.length →
    nth d (l ++ l') i = nth d l i
  | [], _, _, h => absurd h (Nat.not_lt_zero _)
  | _ :: _, _, 0, _ => rfl
  | _ :: l, l', i + 1, h => nth_append_left d l l' i (Nat.lt_of_succ_lt_succ h)

theorem nth_append_right {α : Type} (d : α) : ∀ (l l' : List α) (i : Nat),
    nth d (l ++ l') (l.length + i) = nth d l' i
  | [], _, i => by rw [List.nil_append]; show nth d _ (0 + i) = _; rw [Nat.zero_add]
  | a :: l, l', i => by
      show nth d (a :: (l ++ l')) (l.length + 1 + i) = nth d l' i
      rw [Nat.add_right_comm]
      exact nth_append_right d l l' i

theorem sub_one_sub_add {n j : Nat} (h : j < n) : n - 1 - j + 1 = n - j := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_lt h
  rw [Nat.add_sub_cancel, Nat.add_sub_cancel_left, Nat.add_assoc, Nat.add_sub_cancel_left]

theorem nth_map {α β : Type} (f : α → β) (d : α) : ∀ (l : List α) (i : Nat), i < l.length →
    nth (f d) (l.map f) i = f (nth d l i)
  | [], _, h => absurd h (Nat.not_lt_zero _)
  | _ :: _, 0, _ => rfl
  | _ :: l, i + 1, h => nth_map f d l i (Nat.lt_of_succ_lt_succ h)

theorem nth_reverse {α : Type} (d : α) : ∀ (l : List α) (j : Nat), j < l.length →
    nth d l.reverse j = nth d l (l.length - 1 - j)
  | [], _, h => absurd h (Nat.not_lt_zero _)
  | a :: l, j, h => by
      rw [List.reverse_cons]
      by_cases hj : j < l.length
      · rw [nth_append_left d _ _ j (by rw [len_reverse]; exact hj), nth_reverse d l j hj]
        have : (a :: l).length - 1 - j = (l.length - 1 - j) + 1 := by
          show l.length + 1 - 1 - j = _
          rw [Nat.add_sub_cancel, sub_one_sub_add hj]
        rw [this]; rfl
      · have hj' : j = l.length := Nat.le_antisymm (Nat.le_of_lt_succ h) (Nat.le_of_not_lt hj)
        subst hj'
        have := nth_append_right d l.reverse [a] 0
        rw [len_reverse, Nat.add_zero] at this
        rw [this]
        show a = nth d (a :: l) (l.length + 1 - 1 - l.length)
        rw [Nat.add_sub_cancel, Nat.sub_self]; rfl

theorem take_left {α : Type} : ∀ (l l' : List α), (l ++ l').take l.length = l
  | [], _ => rfl
  | a :: l, l' => congrArg (a :: ·) (take_left l l')

theorem drop_left {α : Type} : ∀ (l l' : List α), (l ++ l').drop l.length = l'
  | [], _ => rfl
  | _ :: l, l' => drop_left l l'

theorem reverse_append' {α : Type} : ∀ (l l' : List α), (l ++ l').reverse = l'.reverse ++ l.reverse
  | [], l' => by rw [List.nil_append, List.reverse_nil, List.append_nil]
  | a :: l, l' => by
      rw [List.cons_append, List.reverse_cons, reverse_append' l l', List.reverse_cons, List.append_assoc]

theorem reverse_reverse' {α : Type} : ∀ (l : List α), l.reverse.reverse = l
  | [] => rfl
  | a :: l => by rw [List.reverse_cons, reverse_append', reverse_reverse' l]; rfl

theorem mem_nth {α : Type} (d : α) : ∀ (l : List α) (i : Nat), i < l.length → nth d l i ∈ l
  | [], _, h => absurd h (Nat.not_lt_zero _)
  | _ :: _, 0, _ => .head _
  | _ :: l, i + 1, h => .tail _ (mem_nth d l i (Nat.lt_of_succ_lt_succ h))

/-- A list without duplicates has injective positions. -/
theorem nodup_nth {α : Type} (d : α) : ∀ {l : List α}, l.Nodup → ∀ i j, i < l.length → j < l.length →
    nth d l i = nth d l j → i = j
  | [], _, _, _, h, _, _ => absurd h (Nat.not_lt_zero _)
  | a :: l, h, i, j, hi, hj, he => by
      rw [List.nodup_cons] at h
      match i, j with
      | 0, 0 => rfl
      | 0, j + 1 =>
          have he' : a = nth d l j := he
          exact absurd (by rw [he']; exact mem_nth d l j (Nat.lt_of_succ_lt_succ hj)) h.1
      | i + 1, 0 =>
          have he' : a = nth d l i := he.symm
          exact absurd (by rw [he']; exact mem_nth d l i (Nat.lt_of_succ_lt_succ hi)) h.1
      | i + 1, j + 1 =>
          exact congrArg (· + 1) (nodup_nth d h.2 i j (Nat.lt_of_succ_lt_succ hi)
            (Nat.lt_of_succ_lt_succ hj) he)

/-! ## The loose range, and the substitution semantics -/

/-- One more than the largest loose bound-variable index: `get_loose_bvar_range`. -/
def range : Expr → Nat
  | .bvar i => i + 1
  | .app f a => max (range f) (range a)
  | .lam t b | .pi t b => max (range t) (range b - 1)
  | .letE t v b => max (max (range t) (range v)) (range b - 1)
  | .mdata e | .proj _ _ e => range e
  | _ => 0

/-- The cached `has_fvar` flag (exact by TB-K-EXPRDATA, `occFVar_ofExpr`). -/
def hasFVar (e : Expr) : Bool := anyFVar (fun _ => true) e

/-- The range is TB-K-EXPRDATA's `lbr`, which the cached word holds exactly (`range_data`). -/
theorem range_eq_lbr : ∀ e : Expr, range e = lbr (ofExpr e) := by
  intro e
  induction e with
  | bvar | fvar | sort | const | lit => rfl
  | app f a ihf iha => simp only [range, ofExpr, lbr, ihf, iha]
  | lam t b iht ihb | pi t b iht ihb => simp only [range, ofExpr, lbr, iht, ihb]
  | letE t v b iht ihv ihb => simp only [range, ofExpr, lbr, iht, ihv, ihb]
  | mdata e ih | proj _ _ e ih => simp only [range, ofExpr, lbr, ih]

theorem looseIn_range {i : Nat} {e : Expr} (h : LooseIn i (ofExpr e)) : i < range e := by
  rw [range_eq_lbr]; exact looseIn_lt h

/-- Renaming under a binder. -/
def upRen (ρ : Nat → Nat) : Nat → Nat
  | 0 => 0
  | i + 1 => ρ i + 1

/-- Renaming of bound variables: `bvar i` becomes `bvar (ρ i)`, adjusted under binders. -/
def rename (ρ : Nat → Nat) : Expr → Expr
  | .bvar i => .bvar (ρ i)
  | .app f a => .app (rename ρ f) (rename ρ a)
  | .lam t b => .lam (rename ρ t) (rename (upRen ρ) b)
  | .pi t b => .pi (rename ρ t) (rename (upRen ρ) b)
  | .letE t v b => .letE (rename ρ t) (rename ρ v) (rename (upRen ρ) b)
  | .mdata e => .mdata (rename ρ e)
  | .proj s i e => .proj s i (rename ρ e)
  | e => e

/-- A substitution under a binder: variable 0 is the binder's, the others are shifted past it. -/
def up (σ : Nat → Expr) : Nat → Expr
  | 0 => .bvar 0
  | i + 1 => rename Nat.succ (σ i)

/-- Parallel substitution: `bvar i` becomes `σ i`, adjusted under binders. -/
def subst (σ : Nat → Expr) : Expr → Expr
  | .bvar i => σ i
  | .app f a => .app (subst σ f) (subst σ a)
  | .lam t b => .lam (subst σ t) (subst (up σ) b)
  | .pi t b => .pi (subst σ t) (subst (up σ) b)
  | .letE t v b => .letE (subst σ t) (subst σ v) (subst (up σ) b)
  | .mdata e => .mdata (subst σ e)
  | .proj s i e => .proj s i (subst σ e)
  | e => e

/-- `up` applied `k` times: the substitution seen under `k` binders. -/
def upN : Nat → (Nat → Expr) → Nat → Expr
  | 0, σ => σ
  | k + 1, σ => up (upN k σ)

/-- `vs[0], vs[1], …` for the first variables, then `σ` for the rest, renumbered from 0. -/
def scons : List Expr → (Nat → Expr) → Nat → Expr
  | [], σ, i => σ i
  | v :: _, _, 0 => v
  | _ :: vs, σ, i + 1 => scons vs σ i

/-- The specification of `instantiate(e, s, n, vs)`: the variables below `s` stay, the next `n`
are `vs`, the ones above drop by `n`. -/
def instSubst (s : Nat) (vs : List Expr) (i : Nat) : Expr :=
  if i < s then .bvar i else scons vs (fun j => .bvar (j + s)) (i - s)

/-- The specification of `lift_loose_bvars(e, s, d)`. -/
def liftRen (s d i : Nat) : Nat := if i < s then i else i + d

/-- The specification of `lower_loose_bvars(e, s, d)`. -/
def lowerRen (s d i : Nat) : Nat := if i < s then i else i - d

/-! ### The calculus -/

theorem upRen_congr {ρ ρ' : Nat → Nat} (h : ∀ i, ρ i = ρ' i) : ∀ i, upRen ρ i = upRen ρ' i
  | 0 => rfl
  | i + 1 => congrArg (· + 1) (h i)

theorem rename_congr : ∀ (e : Expr) {ρ ρ' : Nat → Nat}, (∀ i, ρ i = ρ' i) → rename ρ e = rename ρ' e := by
  intro e
  induction e with
  | bvar i => intro ρ ρ' h; simp only [rename, h]
  | fvar | sort | const | lit => intro _ _ _; rfl
  | app f a ihf iha => intro ρ ρ' h; simp only [rename, ihf h, iha h]
  | lam t b iht ihb | pi t b iht ihb => intro ρ ρ' h; simp only [rename, iht h, ihb (upRen_congr h)]
  | letE t v b iht ihv ihb => intro ρ ρ' h; simp only [rename, iht h, ihv h, ihb (upRen_congr h)]
  | mdata e ih | proj _ _ e ih => intro ρ ρ' h; simp only [rename, ih h]

theorem up_congr {σ τ : Nat → Expr} (h : ∀ i, σ i = τ i) : ∀ i, up σ i = up τ i
  | 0 => rfl
  | i + 1 => congrArg (rename Nat.succ) (h i)

theorem subst_congr : ∀ (e : Expr) {σ τ : Nat → Expr}, (∀ i, σ i = τ i) → subst σ e = subst τ e := by
  intro e
  induction e with
  | bvar i => intro σ τ h; exact h i
  | fvar | sort | const | lit => intro _ _ _; rfl
  | app f a ihf iha => intro σ τ h; simp only [subst, ihf h, iha h]
  | lam t b iht ihb | pi t b iht ihb => intro σ τ h; simp only [subst, iht h, ihb (up_congr h)]
  | letE t v b iht ihv ihb => intro σ τ h; simp only [subst, iht h, ihv h, ihb (up_congr h)]
  | mdata e ih | proj _ _ e ih => intro σ τ h; simp only [subst, ih h]

theorem rename_eq_subst : ∀ (e : Expr) (ρ : Nat → Nat), rename ρ e = subst (fun i => .bvar (ρ i)) e := by
  intro e
  induction e with
  | bvar i => intro ρ; rfl
  | fvar | sort | const | lit => intro _; rfl
  | app f a ihf iha => intro ρ; simp only [rename, subst, ihf, iha]
  | lam t b iht ihb | pi t b iht ihb =>
      intro ρ
      simp only [rename, subst, iht, ihb]
      exact congrArg _ (subst_congr b (fun i => by cases i <;> rfl))
  | letE t v b iht ihv ihb =>
      intro ρ
      simp only [rename, subst, iht, ihv, ihb]
      exact congrArg _ (subst_congr b (fun i => by cases i <;> rfl))
  | mdata e ih | proj _ _ e ih => intro ρ; simp only [rename, subst, ih]

theorem rename_rename : ∀ (e : Expr) (ρ ρ' : Nat → Nat),
    rename ρ (rename ρ' e) = rename (fun i => ρ (ρ' i)) e := by
  intro e
  induction e with
  | bvar i => intro _ _; rfl
  | fvar | sort | const | lit => intro _ _; rfl
  | app f a ihf iha => intro ρ ρ'; simp only [rename, ihf, iha]
  | lam t b iht ihb | pi t b iht ihb =>
      intro ρ ρ'
      simp only [rename, iht, ihb]
      exact congrArg _ (rename_congr b (fun i => by cases i <;> rfl))
  | letE t v b iht ihv ihb =>
      intro ρ ρ'
      simp only [rename, iht, ihv, ihb]
      exact congrArg _ (rename_congr b (fun i => by cases i <;> rfl))
  | mdata e ih | proj _ _ e ih => intro ρ ρ'; simp only [rename, ih]

theorem subst_rename : ∀ (e : Expr) (σ : Nat → Expr) (ρ : Nat → Nat),
    subst σ (rename ρ e) = subst (fun i => σ (ρ i)) e := by
  intro e
  induction e with
  | bvar i => intro _ _; rfl
  | fvar | sort | const | lit => intro _ _; rfl
  | app f a ihf iha => intro σ ρ; simp only [rename, subst, ihf, iha]
  | lam t b iht ihb | pi t b iht ihb =>
      intro σ ρ
      simp only [rename, subst, iht, ihb]
      exact congrArg _ (subst_congr b (fun i => by cases i <;> rfl))
  | letE t v b iht ihv ihb =>
      intro σ ρ
      simp only [rename, subst, iht, ihv, ihb]
      exact congrArg _ (subst_congr b (fun i => by cases i <;> rfl))
  | mdata e ih | proj _ _ e ih => intro σ ρ; simp only [rename, subst, ih]

theorem up_rename (ρ : Nat → Nat) (σ : Nat → Expr) :
    ∀ i, rename (upRen ρ) (up σ i) = up (fun j => rename ρ (σ j)) i
  | 0 => rfl
  | i + 1 => by
      show rename (upRen ρ) (rename Nat.succ (σ i)) = rename Nat.succ (rename ρ (σ i))
      rw [rename_rename, rename_rename]; rfl

theorem rename_subst : ∀ (e : Expr) (ρ : Nat → Nat) (σ : Nat → Expr),
    rename ρ (subst σ e) = subst (fun i => rename ρ (σ i)) e := by
  intro e
  induction e with
  | bvar i => intro _ _; rfl
  | fvar | sort | const | lit => intro _ _; rfl
  | app f a ihf iha => intro ρ σ; simp only [rename, subst, ihf, iha]
  | lam t b iht ihb | pi t b iht ihb =>
      intro ρ σ
      simp only [rename, subst, iht, ihb]
      exact congrArg _ (subst_congr b (up_rename ρ σ))
  | letE t v b iht ihv ihb =>
      intro ρ σ
      simp only [rename, subst, iht, ihv, ihb]
      exact congrArg _ (subst_congr b (up_rename ρ σ))
  | mdata e ih | proj _ _ e ih => intro ρ σ; simp only [rename, subst, ih]

theorem up_subst (σ τ : Nat → Expr) :
    ∀ i, subst (up τ) (up σ i) = up (fun j => subst τ (σ j)) i
  | 0 => rfl
  | i + 1 => by
      show subst (up τ) (rename Nat.succ (σ i)) = rename Nat.succ (subst τ (σ i))
      rw [subst_rename, rename_subst]; rfl

/-- Composition of substitutions. -/
theorem subst_subst : ∀ (e : Expr) (σ τ : Nat → Expr),
    subst τ (subst σ e) = subst (fun i => subst τ (σ i)) e := by
  intro e
  induction e with
  | bvar i => intro _ _; rfl
  | fvar | sort | const | lit => intro _ _; rfl
  | app f a ihf iha => intro σ τ; simp only [subst, ihf, iha]
  | lam t b iht ihb | pi t b iht ihb =>
      intro σ τ
      simp only [subst, iht, ihb]
      exact congrArg _ (subst_congr b (up_subst σ τ))
  | letE t v b iht ihv ihb =>
      intro σ τ
      simp only [subst, iht, ihv, ihb]
      exact congrArg _ (subst_congr b (up_subst σ τ))
  | mdata e ih | proj _ _ e ih => intro σ τ; simp only [subst, ih]

/-- Substitutions that agree on the loose variables of `e` agree on `e`. -/
theorem subst_congr_loose : ∀ (e : Expr) {σ τ : Nat → Expr},
    (∀ i, LooseIn i (ofExpr e) → σ i = τ i) → subst σ e = subst τ e := by
  intro e
  induction e with
  | bvar i => intro σ τ h; exact h i (.bvar i)
  | fvar | sort | const | lit => intro _ _ _; rfl
  | app f a ihf iha =>
      intro σ τ h
      simp only [subst, ihf (fun i hi => h i (.appF hi)), iha (fun i hi => h i (.appA hi))]
  | lam t b iht ihb =>
      intro σ τ h
      simp only [subst, iht (fun i hi => h i (.lamT hi))]
      refine congrArg _ (ihb (fun i hi => ?_))
      cases i with
      | zero => rfl
      | succ i => exact congrArg (rename Nat.succ) (h i (.lamB hi))
  | pi t b iht ihb =>
      intro σ τ h
      simp only [subst, iht (fun i hi => h i (.piT hi))]
      refine congrArg _ (ihb (fun i hi => ?_))
      cases i with
      | zero => rfl
      | succ i => exact congrArg (rename Nat.succ) (h i (.piB hi))
  | letE t v b iht ihv ihb =>
      intro σ τ h
      simp only [subst, iht (fun i hi => h i (.letT hi)), ihv (fun i hi => h i (.letV hi))]
      refine congrArg _ (ihb (fun i hi => ?_))
      cases i with
      | zero => rfl
      | succ i => exact congrArg (rename Nat.succ) (h i (.letB hi))
  | mdata e ih => intro σ τ h; simp only [subst, ih (fun i hi => h i (.mdata hi))]
  | proj _ _ e ih => intro σ τ h; simp only [subst, ih (fun i hi => h i (.proj hi))]

theorem subst_bvar : ∀ e : Expr, subst .bvar e = e := by
  intro e
  induction e with
  | bvar i => rfl
  | fvar | sort | const | lit => rfl
  | app f a ihf iha => simp only [subst, ihf, iha]
  | lam t b iht ihb | pi t b iht ihb =>
      simp only [subst, iht]
      rw [subst_congr b (σ := up .bvar) (τ := .bvar) (fun i => by cases i <;> rfl), ihb]
  | letE t v b iht ihv ihb =>
      simp only [subst, iht, ihv]
      rw [subst_congr b (σ := up .bvar) (τ := .bvar) (fun i => by cases i <;> rfl), ihb]
  | mdata e ih | proj _ _ e ih => simp only [subst, ih]

/-- A substitution that fixes every variable below the range fixes the term. -/
theorem subst_id_of_range {e : Expr} {σ : Nat → Expr} (h : ∀ i, i < range e → σ i = .bvar i) :
    subst σ e = e := by
  rw [subst_congr_loose e (τ := .bvar) (fun i hi => h i (looseIn_range hi)), subst_bvar]

theorem rename_id_of_range {e : Expr} {ρ : Nat → Nat} (h : ∀ i, i < range e → ρ i = i) :
    rename ρ e = e := by
  rw [rename_eq_subst]; exact subst_id_of_range (fun i hi => by rw [h i hi])

theorem upN_lt : ∀ (k : Nat) (σ : Nat → Expr) (i : Nat), i < k → upN k σ i = .bvar i
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | _ + 1, _, 0, _ => rfl
  | k + 1, σ, i + 1, h => by
      show rename Nat.succ (upN k σ i) = _
      rw [upN_lt k σ i (Nat.lt_of_succ_lt_succ h)]; rfl

/-- Under `k` binders, the substituted term is lifted by exactly `k`. -/
theorem upN_add : ∀ (k : Nat) (σ : Nat → Expr) (j : Nat), upN k σ (k + j) = rename (· + k) (σ j)
  | 0, σ, j => by
      show σ (0 + j) = _
      rw [Nat.zero_add]; exact (rename_id_of_range (fun _ _ => rfl)).symm
  | k + 1, σ, j => by
      rw [Nat.add_right_comm]
      show rename Nat.succ (upN k σ (k + j)) = _
      rw [upN_add k σ j, rename_rename]; rfl

theorem scons_lt : ∀ (vs : List Expr) (σ : Nat → Expr) (j : Nat), j < vs.length →
    scons vs σ j = nth (.bvar 0) vs j
  | [], _, _, h => absurd h (Nat.not_lt_zero _)
  | _ :: _, _, 0, _ => rfl
  | _ :: vs, σ, j + 1, h => scons_lt vs σ j (Nat.lt_of_succ_lt_succ h)

theorem scons_ge : ∀ (vs : List Expr) (σ : Nat → Expr) (j : Nat), vs.length ≤ j →
    scons vs σ j = σ (j - vs.length)
  | [], _, _, _ => rfl
  | _ :: _, _, 0, h => absurd h (Nat.not_succ_le_zero _)
  | _ :: vs, σ, j + 1, h => by
      show scons vs σ j = σ (j + 1 - (vs.length + 1))
      rw [Nat.add_sub_add_right]
      exact scons_ge vs σ j (Nat.le_of_succ_le_succ h)

/-! ### The range after a substitution -/

theorem max_le_of {a b c : Nat} (ha : a ≤ c) (hb : b ≤ c) : max a b ≤ c := Nat.max_le.2 ⟨ha, hb⟩

theorem range_rename_le : ∀ (e : Expr) (ρ : Nat → Nat) (r : Nat),
    (∀ i, LooseIn i (ofExpr e) → ρ i < r) → range (rename ρ e) ≤ r := by
  intro e
  induction e with
  | bvar i => intro ρ r h; exact Nat.succ_le_of_lt (h i (.bvar i))
  | fvar | sort | const | lit => intro _ _ _; exact Nat.zero_le _
  | app f a ihf iha =>
      intro ρ r h
      exact max_le_of (ihf ρ r (fun i hi => h i (.appF hi))) (iha ρ r (fun i hi => h i (.appA hi)))
  | lam t b iht ihb =>
      intro ρ r h
      refine max_le_of (iht ρ r (fun i hi => h i (.lamT hi))) (Nat.sub_le_of_le_add ?_)
      refine ihb _ (r + 1) (fun i hi => ?_)
      cases i with
      | zero => exact Nat.zero_lt_succ _
      | succ i => exact Nat.succ_lt_succ (h i (.lamB hi))
  | pi t b iht ihb =>
      intro ρ r h
      refine max_le_of (iht ρ r (fun i hi => h i (.piT hi))) (Nat.sub_le_of_le_add ?_)
      refine ihb _ (r + 1) (fun i hi => ?_)
      cases i with
      | zero => exact Nat.zero_lt_succ _
      | succ i => exact Nat.succ_lt_succ (h i (.piB hi))
  | letE t v b iht ihv ihb =>
      intro ρ r h
      refine max_le_of (max_le_of (iht ρ r (fun i hi => h i (.letT hi)))
        (ihv ρ r (fun i hi => h i (.letV hi)))) (Nat.sub_le_of_le_add ?_)
      refine ihb _ (r + 1) (fun i hi => ?_)
      cases i with
      | zero => exact Nat.zero_lt_succ _
      | succ i => exact Nat.succ_lt_succ (h i (.letB hi))
  | mdata e ih => intro ρ r h; exact ih ρ r (fun i hi => h i (.mdata hi))
  | proj _ _ e ih => intro ρ r h; exact ih ρ r (fun i hi => h i (.proj hi))

theorem range_rename_succ (e : Expr) : range (rename Nat.succ e) ≤ range e + 1 :=
  range_rename_le e _ _ (fun _ hi => Nat.succ_lt_succ (looseIn_range hi))

theorem range_subst_le : ∀ (e : Expr) (σ : Nat → Expr) (r : Nat),
    (∀ i, LooseIn i (ofExpr e) → range (σ i) ≤ r) → range (subst σ e) ≤ r := by
  intro e
  induction e with
  | bvar i => intro σ r h; exact h i (.bvar i)
  | fvar | sort | const | lit => intro _ _ _; exact Nat.zero_le _
  | app f a ihf iha =>
      intro σ r h
      exact max_le_of (ihf σ r (fun i hi => h i (.appF hi))) (iha σ r (fun i hi => h i (.appA hi)))
  | lam t b iht ihb =>
      intro σ r h
      refine max_le_of (iht σ r (fun i hi => h i (.lamT hi))) (Nat.sub_le_of_le_add ?_)
      refine ihb _ (r + 1) (fun i hi => ?_)
      cases i with
      | zero => exact Nat.succ_le_succ (Nat.zero_le _)
      | succ i => exact Nat.le_trans (range_rename_succ _) (Nat.succ_le_succ (h i (.lamB hi)))
  | pi t b iht ihb =>
      intro σ r h
      refine max_le_of (iht σ r (fun i hi => h i (.piT hi))) (Nat.sub_le_of_le_add ?_)
      refine ihb _ (r + 1) (fun i hi => ?_)
      cases i with
      | zero => exact Nat.succ_le_succ (Nat.zero_le _)
      | succ i => exact Nat.le_trans (range_rename_succ _) (Nat.succ_le_succ (h i (.piB hi)))
  | letE t v b iht ihv ihb =>
      intro σ r h
      refine max_le_of (max_le_of (iht σ r (fun i hi => h i (.letT hi)))
        (ihv σ r (fun i hi => h i (.letV hi)))) (Nat.sub_le_of_le_add ?_)
      refine ihb _ (r + 1) (fun i hi => ?_)
      cases i with
      | zero => exact Nat.succ_le_succ (Nat.zero_le _)
      | succ i => exact Nat.le_trans (range_rename_succ _) (Nat.succ_le_succ (h i (.letB hi)))
  | mdata e ih => intro σ r h; exact ih σ r (fun i hi => h i (.mdata hi))
  | proj _ _ e ih => intro σ r h; exact ih σ r (fun i hi => h i (.proj hi))


/-! ## The code: `replace` and the callbacks -/

/-- `replace_rec_fn::apply` (replace_fn.cpp), without its cache: the callback sees each subterm
with the number of binders crossed; `some r` replaces it, `none` descends into the children. -/
def replaceOff (f : Expr → Nat → Option Expr) : Expr → Nat → Expr
  | .app a b, k => (f (.app a b) k).getD (.app (replaceOff f a k) (replaceOff f b k))
  | .lam t b, k => (f (.lam t b) k).getD (.lam (replaceOff f t k) (replaceOff f b (k + 1)))
  | .pi t b, k => (f (.pi t b) k).getD (.pi (replaceOff f t k) (replaceOff f b (k + 1)))
  | .letE t v b, k => (f (.letE t v b) k).getD
      (.letE (replaceOff f t k) (replaceOff f v k) (replaceOff f b (k + 1)))
  | .mdata e, k => (f (.mdata e) k).getD (.mdata (replaceOff f e k))
  | .proj s i e, k => (f (.proj s i e) k).getD (.proj s i (replaceOff f e k))
  | e, k => (f e k).getD e

/-- Terms without children. -/
def isAtom : Expr → Bool
  | .bvar _ | .fvar _ | .sort _ | .const _ _ | .lit _ => true
  | _ => false

/-- `replace` computes `F` when `F` commutes with the constructors (crossing a binder adds one to
the offset), every replacement the callback makes is `F`'s value, and `F` fixes the leaves the
callback does not replace. -/
theorem replaceOff_eq (f : Expr → Nat → Option Expr) (F : Expr → Nat → Expr)
    (happ : ∀ a b k, F (.app a b) k = .app (F a k) (F b k))
    (hlam : ∀ t b k, F (.lam t b) k = .lam (F t k) (F b (k + 1)))
    (hpi : ∀ t b k, F (.pi t b) k = .pi (F t k) (F b (k + 1)))
    (hlet : ∀ t v b k, F (.letE t v b) k = .letE (F t k) (F v k) (F b (k + 1)))
    (hmd : ∀ e k, F (.mdata e) k = .mdata (F e k))
    (hproj : ∀ s i e k, F (.proj s i e) k = .proj s i (F e k))
    (hsome : ∀ m k r, f m k = some r → r = F m k)
    (hatom : ∀ m k, isAtom m = true → f m k = none → F m k = m) :
    ∀ e k, replaceOff f e k = F e k := by
  intro e
  induction e with
  | bvar i =>
      intro k; cases h : f (.bvar i) k with
      | some r => simp only [replaceOff, h, Option.getD]; exact hsome _ _ _ h
      | none => simp only [replaceOff, h, Option.getD]; exact (hatom _ _ rfl h).symm
  | fvar x =>
      intro k; cases h : f (.fvar x) k with
      | some r => simp only [replaceOff, h, Option.getD]; exact hsome _ _ _ h
      | none => simp only [replaceOff, h, Option.getD]; exact (hatom _ _ rfl h).symm
  | sort l =>
      intro k; cases h : f (.sort l) k with
      | some r => simp only [replaceOff, h, Option.getD]; exact hsome _ _ _ h
      | none => simp only [replaceOff, h, Option.getD]; exact (hatom _ _ rfl h).symm
  | const n ls =>
      intro k; cases h : f (.const n ls) k with
      | some r => simp only [replaceOff, h, Option.getD]; exact hsome _ _ _ h
      | none => simp only [replaceOff, h, Option.getD]; exact (hatom _ _ rfl h).symm
  | lit v =>
      intro k; cases h : f (.lit v) k with
      | some r => simp only [replaceOff, h, Option.getD]; exact hsome _ _ _ h
      | none => simp only [replaceOff, h, Option.getD]; exact (hatom _ _ rfl h).symm
  | app a b iha ihb =>
      intro k; cases h : f (.app a b) k with
      | some r => simp only [replaceOff, h, Option.getD]; exact hsome _ _ _ h
      | none => simp only [replaceOff, h, Option.getD]; rw [iha, ihb, happ]
  | lam t b iht ihb =>
      intro k; cases h : f (.lam t b) k with
      | some r => simp only [replaceOff, h, Option.getD]; exact hsome _ _ _ h
      | none => simp only [replaceOff, h, Option.getD]; rw [iht, ihb, hlam]
  | pi t b iht ihb =>
      intro k; cases h : f (.pi t b) k with
      | some r => simp only [replaceOff, h, Option.getD]; exact hsome _ _ _ h
      | none => simp only [replaceOff, h, Option.getD]; rw [iht, ihb, hpi]
  | letE t v b iht ihv ihb =>
      intro k; cases h : f (.letE t v b) k with
      | some r => simp only [replaceOff, h, Option.getD]; exact hsome _ _ _ h
      | none => simp only [replaceOff, h, Option.getD]; rw [iht, ihv, ihb, hlet]
  | mdata e ih =>
      intro k; cases h : f (.mdata e) k with
      | some r => simp only [replaceOff, h, Option.getD]; exact hsome _ _ _ h
      | none => simp only [replaceOff, h, Option.getD]; rw [ih, hmd]
  | proj s i e ih =>
      intro k; cases h : f (.proj s i e) k with
      | some r => simp only [replaceOff, h, Option.getD]; exact hsome _ _ _ h
      | none => simp only [replaceOff, h, Option.getD]; rw [ih, hproj]

/-- The case of a family of substitutions, one per offset, each the previous one under a binder. -/
theorem replaceOff_subst (f : Expr → Nat → Option Expr) (S : Nat → Nat → Expr)
    (hup : ∀ k i, S (k + 1) i = up (S k) i)
    (hsome : ∀ m k r, f m k = some r → r = subst (S k) m)
    (hbvar : ∀ i k, f (.bvar i) k = none → S k i = .bvar i) :
    ∀ e k, replaceOff f e k = subst (S k) e :=
  replaceOff_eq f (fun e k => subst (S k) e) (fun _ _ _ => rfl)
    (fun t b k => by simp only [subst]; rw [subst_congr b (hup k)])
    (fun t b k => by simp only [subst]; rw [subst_congr b (hup k)])
    (fun t v b k => by simp only [subst]; rw [subst_congr b (hup k)])
    (fun _ _ => rfl) (fun _ _ _ _ => rfl) hsome
    (fun m k ha h => by
      cases m with
      | bvar i => exact hbvar i k h
      | fvar | sort | const | lit => rfl
      | _ => simp [isAtom] at ha)

theorem up_ren (ρ : Nat → Nat) : ∀ i, up (fun j => .bvar (ρ j)) i = .bvar (upRen ρ i)
  | 0 => rfl
  | _ + 1 => rfl

/-! ### `lift_loose_bvars` and `lower_loose_bvars` (expr.cpp 417-463) -/

/-- The callback of `lift_loose_bvars` (expr.cpp 451-461). -/
def liftCb (s d : Nat) (m : Expr) (off : Nat) : Option Expr :=
  if range m ≤ s + off then some m
  else match m with
    | .bvar i => if s + off ≤ i then some (.bvar (i + d)) else none
    | _ => none

/-- `lift_loose_bvars(e, s, d)`: add `d` to the loose bound variables at or above `s`. -/
def lift (e : Expr) (s d : Nat) : Expr :=
  if d = 0 ∨ range e ≤ s then e else replaceOff (liftCb s d) e 0

/-- The callback of `lower_loose_bvars` (expr.cpp 421-433). -/
def lowerCb (s d : Nat) (m : Expr) (off : Nat) : Option Expr :=
  if range m ≤ s + off then some m
  else match m with
    | .bvar i => if s + off ≤ i then some (.bvar (i - d)) else none
    | _ => none

/-- `lower_loose_bvars(e, s, d)`: subtract `d` from the loose bound variables at or above `s`
(precondition `s ≥ d`, asserted). -/
def lower (e : Expr) (s d : Nat) : Expr :=
  if d = 0 ∨ range e ≤ s then e else replaceOff (lowerCb s d) e 0

theorem liftRen_up (s d : Nat) : ∀ i, liftRen (s + 1) d i = upRen (liftRen s d) i
  | 0 => by show liftRen (s + 1) d 0 = 0; rw [liftRen, ite_eq_left (Nat.zero_lt_succ s)]
  | i + 1 => by
      show liftRen (s + 1) d (i + 1) = liftRen s d i + 1
      by_cases h : i < s
      · rw [liftRen, liftRen, ite_eq_left (Nat.succ_lt_succ h), ite_eq_left h]
      · rw [liftRen, liftRen, ite_eq_right (fun h' => h (Nat.lt_of_succ_lt_succ h')), ite_eq_right h]
        exact Nat.add_right_comm _ _ _

theorem lowerRen_up {s d : Nat} (hd : d ≤ s) : ∀ i, lowerRen (s + 1) d i = upRen (lowerRen s d) i
  | 0 => by show lowerRen (s + 1) d 0 = 0; rw [lowerRen, ite_eq_left (Nat.zero_lt_succ s)]
  | i + 1 => by
      show lowerRen (s + 1) d (i + 1) = lowerRen s d i + 1
      by_cases h : i < s
      · rw [lowerRen, lowerRen, ite_eq_left (Nat.succ_lt_succ h), ite_eq_left h]
      · rw [lowerRen, lowerRen, ite_eq_right (fun h' => h (Nat.lt_of_succ_lt_succ h')), ite_eq_right h]
        exact Nat.sub_add_comm (Nat.le_trans hd (Nat.le_of_not_lt h))

/-- `lift_loose_bvars` is the renaming `liftRen`, early exits included. -/
theorem lift_eq (e : Expr) (s d : Nat) : lift e s d = rename (liftRen s d) e := by
  unfold lift
  split
  · next h =>
      refine (rename_id_of_range (fun i hi => ?_)).symm
      unfold liftRen
      rcases h with h | h
      · subst h; split <;> rfl
      · rw [ite_eq_left (Nat.lt_of_lt_of_le hi h)]
  · rw [rename_eq_subst]
    refine replaceOff_subst _ (fun k i => .bvar (liftRen (s + k) d i)) ?_ ?_ ?_ e 0
    · intro k i
      rw [up_ren]; exact congrArg Expr.bvar (liftRen_up (s + k) d i)
    · intro m k r h
      unfold liftCb at h
      split at h
      · next hr =>
          cases h
          exact (subst_id_of_range (fun i hi => by
            show Expr.bvar (liftRen (s + k) d i) = _
            rw [liftRen, ite_eq_left (Nat.lt_of_lt_of_le hi hr)])).symm
      · split at h
        · next i _ =>
            split at h
            · next hi => cases h; show _ = Expr.bvar (liftRen (s + k) d i); rw [liftRen, ite_eq_right (Nat.not_lt_of_le hi)]
            · cases h
        · cases h
    · intro i k h
      unfold liftCb at h
      split at h
      · cases h
      · simp only at h
        split at h
        · cases h
        · next hi => show Expr.bvar (liftRen (s + k) d i) = _; rw [liftRen, ite_eq_left (Nat.lt_of_not_le hi)]

/-- `lower_loose_bvars` is the renaming `lowerRen`, given its precondition `d ≤ s`. -/
theorem lower_eq (e : Expr) {s d : Nat} (hd : d ≤ s) : lower e s d = rename (lowerRen s d) e := by
  unfold lower
  split
  · next h =>
      refine (rename_id_of_range (fun i hi => ?_)).symm
      unfold lowerRen
      rcases h with h | h
      · subst h; split <;> rfl
      · rw [ite_eq_left (Nat.lt_of_lt_of_le hi h)]
  · rw [rename_eq_subst]
    refine replaceOff_subst _ (fun k i => .bvar (lowerRen (s + k) d i)) ?_ ?_ ?_ e 0
    · intro k i
      rw [up_ren]; exact congrArg Expr.bvar (lowerRen_up (Nat.le_trans hd (Nat.le_add_right s k)) i)
    · intro m k r h
      unfold lowerCb at h
      split at h
      · next hr =>
          cases h
          exact (subst_id_of_range (fun i hi => by
            show Expr.bvar (lowerRen (s + k) d i) = _
            rw [lowerRen, ite_eq_left (Nat.lt_of_lt_of_le hi hr)])).symm
      · split at h
        · next i _ =>
            split at h
            · next hi => cases h; show _ = Expr.bvar (lowerRen (s + k) d i); rw [lowerRen, ite_eq_right (Nat.not_lt_of_le hi)]
            · cases h
        · cases h
    · intro i k h
      unfold lowerCb at h
      split at h
      · cases h
      · simp only at h
        split at h
        · cases h
        · next hi => show Expr.bvar (lowerRen (s + k) d i) = _; rw [lowerRen, ite_eq_left (Nat.lt_of_not_le hi)]


/-! ### `instantiate` and `instantiate_rev` (instantiate.cpp 15-42, 99-118) -/

/-- The callback of `instantiate(e, s, n, subst)` (instantiate.cpp 18-36). -/
def instCb (s : Nat) (vs : List Expr) (m : Expr) (off : Nat) : Option Expr :=
  if range m ≤ s + off then some m
  else match m with
    | .bvar i => if s + off ≤ i then
        (if i < s + off + vs.length then some (lift (nth (.bvar 0) vs (i - (s + off))) 0 off)
         else some (.bvar (i - vs.length)))
      else none
    | _ => none

/-- `instantiate(e, s, n, subst)` with `n = vs.length`: loose bound variable `s + j` becomes
`vs[j]`; the kernel's `instantiate(e, n, s)` and `instantiate(e, s)` are `s = 0`. -/
def instantiate (e : Expr) (s : Nat) (vs : List Expr) : Expr :=
  if range e ≤ s ∨ vs.length = 0 then e else replaceOff (instCb s vs) e 0

/-- The callback of `instantiate_rev(e, n, subst)` (instantiate.cpp 102-117). -/
def instRevCb (vs : List Expr) (m : Expr) (off : Nat) : Option Expr :=
  if range m ≤ off then some m
  else match m with
    | .bvar i => if off ≤ i then
        (if i < off + vs.length then
          some (lift (nth (.bvar 0) vs (vs.length - (i - off) - 1)) 0 off)
         else some (.bvar (i - vs.length)))
      else none
    | _ => none

/-- `instantiate_rev(e, n, subst)`: loose bound variable `j` becomes `vs[n - j - 1]`. -/
def instantiateRev (e : Expr) (vs : List Expr) : Expr :=
  if range e = 0 then e else replaceOff (instRevCb vs) e 0

theorem lift_zero_eq (v : Expr) (k : Nat) : lift v 0 k = rename (· + k) v := by
  rw [lift_eq]; exact rename_congr v (fun i => by rw [liftRen, ite_eq_right (Nat.not_lt_zero i)])

theorem upN_inst_low {s k i : Nat} (vs : List Expr) (h : i < s + k) :
    upN k (instSubst s vs) i = .bvar i := by
  by_cases hk : i < k
  · exact upN_lt k _ i hk
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt hk)
    have hj : j < s := Nat.lt_of_add_lt_add_left (n := k) (by rw [Nat.add_comm k s]; exact h)
    rw [upN_add, instSubst, ite_eq_left hj]
    show Expr.bvar (j + k) = _
    rw [Nat.add_comm]

theorem upN_inst_high {s k : Nat} (vs : List Expr) (r : Nat) :
    upN k (instSubst s vs) (s + k + r) =
      if r < vs.length then rename (· + k) (nth (.bvar 0) vs r) else .bvar (s + k + r - vs.length) := by
  rw [show s + k + r = k + (s + r) by rw [Nat.add_comm s k, Nat.add_assoc], upN_add, instSubst,
    ite_eq_right (Nat.not_lt_of_le (Nat.le_add_right s r)), Nat.add_sub_cancel_left]
  split
  · next hr => rw [scons_lt _ _ _ hr]
  · next hr =>
      have hr' := Nat.le_of_not_lt hr
      rw [scons_ge _ _ _ hr']
      obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hr'
      show Expr.bvar (vs.length + q - vs.length + s + k) = Expr.bvar (k + (s + (vs.length + q)) - vs.length)
      have : k + (s + (vs.length + q)) = q + s + k + vs.length := by
        simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]
      rw [this, Nat.add_sub_cancel, Nat.add_sub_cancel_left]

theorem replaceOff_instCb (s : Nat) (vs : List Expr) :
    ∀ e k, replaceOff (instCb s vs) e k = subst (upN k (instSubst s vs)) e := by
  refine replaceOff_subst _ _ (fun _ _ => rfl) ?_ ?_
  · intro m k r h
    unfold instCb at h
    split at h
    · next hr => cases h; exact (subst_id_of_range (fun i hi => upN_inst_low vs (Nat.lt_of_lt_of_le hi hr))).symm
    · split at h
      · next i _ =>
          split at h
          · next hi =>
              obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hi
              show _ = upN k (instSubst s vs) (s + k + r)
              rw [upN_inst_high]
              split at h
              · next hlt =>
                  cases h
                  have hr : r < vs.length := Nat.lt_of_add_lt_add_left hlt
                  rw [ite_eq_left hr, Nat.add_sub_cancel_left, lift_zero_eq]
              · next hlt =>
                  cases h
                  have hr : ¬ r < vs.length := fun hr => hlt (Nat.add_lt_add_left hr _)
                  rw [ite_eq_right hr]
          · cases h
      · cases h
  · intro i k h
    unfold instCb at h
    split at h
    · cases h
    · simp only at h
      split at h
      · split at h <;> cases h
      · next hi => exact upN_inst_low vs (Nat.lt_of_not_le hi)

/-- `instantiate` is the substitution `instSubst`, early exits included. -/
theorem instantiate_eq (e : Expr) (s : Nat) (vs : List Expr) :
    instantiate e s vs = subst (instSubst s vs) e := by
  unfold instantiate
  split
  · next h =>
      refine (subst_id_of_range (fun i hi => ?_)).symm
      rcases h with h | h
      · rw [instSubst, ite_eq_left (Nat.lt_of_lt_of_le hi h)]
      · cases vs with
        | nil =>
            unfold instSubst; split
            · rfl
            · next h' => show Expr.bvar (i - s + s) = _; rw [Nat.sub_add_cancel (Nat.le_of_not_lt h')]
        | cons => cases h
  · exact replaceOff_instCb s vs e 0

theorem instSubst_zero (vs : List Expr) (i : Nat) : instSubst 0 vs i = scons vs .bvar i := by
  rw [instSubst, ite_eq_right (Nat.not_lt_zero i)]; rfl

/-- At offset 0, `instantiate` is `scons vs` followed by the identity: the textbook substitution. -/
theorem instantiate_zero (e : Expr) (vs : List Expr) :
    instantiate e 0 vs = subst (scons vs .bvar) e := by
  rw [instantiate_eq]; exact subst_congr e (instSubst_zero vs)

theorem instRevCb_eq (vs : List Expr) : instRevCb vs = instCb 0 vs.reverse := by
  funext m off
  unfold instRevCb instCb
  rw [Nat.zero_add, len_reverse]
  split
  · rfl
  · cases m with
    | bvar i =>
        simp only
        split
        · next hi =>
            split
            · next hlt =>
                have hj : i - off < vs.length :=
                  Nat.sub_lt_left_of_lt_add hi hlt
                rw [nth_reverse _ _ _ hj, Nat.sub_right_comm]
            · rfl
        · rfl
    | _ => rfl

/-- `instantiate_rev` is `instantiate` with the list reversed: the last element replaces `bvar 0`. -/
theorem instantiateRev_eq (e : Expr) (vs : List Expr) :
    instantiateRev e vs = subst (instSubst 0 vs.reverse) e := by
  unfold instantiateRev
  split
  · next h => exact (subst_id_of_range (fun i hi => absurd (h ▸ hi) (Nat.not_lt_zero i))).symm
  · rw [instRevCb_eq]; exact replaceOff_instCb 0 vs.reverse e 0

theorem instantiateRev_eq_instantiate (e : Expr) (vs : List Expr) :
    instantiateRev e vs = instantiate e 0 vs.reverse := by
  rw [instantiateRev_eq, instantiate_eq]

/-! ### `has_loose_bvar` (expr.cpp 389-409) -/

/-- The `for_each` search of `has_loose_bvar(e, i)`: skip a subterm whose range is at most
`i + offset`, succeed on `bvar (i + offset)`. -/
def looseAt (i : Nat) : Expr → Nat → Bool
  | .bvar j, off => if range (.bvar j) ≤ i + off then false else j == i + off
  | .app f a, off => if range (.app f a) ≤ i + off then false else looseAt i f off || looseAt i a off
  | .lam t b, off =>
      if range (.lam t b) ≤ i + off then false else looseAt i t off || looseAt i b (off + 1)
  | .pi t b, off =>
      if range (.pi t b) ≤ i + off then false else looseAt i t off || looseAt i b (off + 1)
  | .letE t v b, off =>
      if range (.letE t v b) ≤ i + off then false
      else looseAt i t off || looseAt i v off || looseAt i b (off + 1)
  | .mdata e, off => if range (.mdata e) ≤ i + off then false else looseAt i e off
  | .proj s n e, off => if range (.proj s n e) ≤ i + off then false else looseAt i e off
  | _, _ => false

/-- `has_loose_bvar(e, i)`. -/
def hasLooseBVar (e : Expr) (i : Nat) : Bool := if range e = 0 then false else looseAt i e 0

theorem looseAt_iff (i : Nat) : ∀ (e : Expr) (off : Nat), looseAt i e off = true ↔ LooseIn (i + off) (ofExpr e) := by
  intro e
  induction e with
  | bvar j =>
      intro off
      unfold looseAt
      split
      · next hr => exact ⟨(fun h => nomatch h), fun h => absurd (looseIn_range h) (Nat.not_lt_of_le hr)⟩
      · constructor
        · intro h; rw [Nat.eq_of_beq_eq_true h]; exact .bvar _
        · intro h; cases h; exact Nat.beq_refl _
  | fvar | sort | const | lit => intro off; exact ⟨(fun h => nomatch h), fun h => nomatch h⟩
  | app f a ihf iha =>
      intro off
      unfold looseAt
      split
      · next hr => exact ⟨(fun h => nomatch h), fun h => absurd (looseIn_range h) (Nat.not_lt_of_le hr)⟩
      · rw [Bool.or_eq_true, ihf, iha]
        constructor
        · rintro (h | h)
          · exact .appF h
          · exact .appA h
        · intro h; cases h
          · exact Or.inl ‹_›
          · exact Or.inr ‹_›
  | lam t b iht ihb =>
      intro off
      unfold looseAt
      split
      · next hr => exact ⟨(fun h => nomatch h), fun h => absurd (looseIn_range h) (Nat.not_lt_of_le hr)⟩
      · rw [Bool.or_eq_true, iht, ihb]
        constructor
        · rintro (h | h)
          · exact .lamT h
          · exact .lamB h
        · intro h; cases h
          · exact Or.inl ‹_›
          · exact Or.inr ‹_›
  | pi t b iht ihb =>
      intro off
      unfold looseAt
      split
      · next hr => exact ⟨(fun h => nomatch h), fun h => absurd (looseIn_range h) (Nat.not_lt_of_le hr)⟩
      · rw [Bool.or_eq_true, iht, ihb]
        constructor
        · rintro (h | h)
          · exact .piT h
          · exact .piB h
        · intro h; cases h
          · exact Or.inl ‹_›
          · exact Or.inr ‹_›
  | letE t v b iht ihv ihb =>
      intro off
      unfold looseAt
      split
      · next hr => exact ⟨(fun h => nomatch h), fun h => absurd (looseIn_range h) (Nat.not_lt_of_le hr)⟩
      · rw [Bool.or_eq_true, Bool.or_eq_true, iht, ihv, ihb]
        constructor
        · rintro ((h | h) | h)
          · exact .letT h
          · exact .letV h
          · exact .letB h
        · intro h; cases h
          · exact Or.inl (Or.inl ‹_›)
          · exact Or.inl (Or.inr ‹_›)
          · exact Or.inr ‹_›
  | mdata e ih =>
      intro off
      unfold looseAt
      split
      · next hr => exact ⟨(fun h => nomatch h), fun h => absurd (looseIn_range h) (Nat.not_lt_of_le hr)⟩
      · rw [ih]
        exact ⟨fun h => .mdata h, fun h => by cases h; assumption⟩
  | proj s n e ih =>
      intro off
      unfold looseAt
      split
      · next hr => exact ⟨(fun h => nomatch h), fun h => absurd (looseIn_range h) (Nat.not_lt_of_le hr)⟩
      · rw [ih]
        exact ⟨fun h => .proj h, fun h => by cases h; assumption⟩

/-- `has_loose_bvar(e, i)` holds exactly when bound variable `i` occurs loose in `e`. -/
theorem hasLooseBVar_iff (e : Expr) (i : Nat) : hasLooseBVar e i = true ↔ LooseIn i (ofExpr e) := by
  unfold hasLooseBVar
  split
  · next h => exact ⟨(fun h => nomatch h), fun hl => absurd (h ▸ looseIn_range hl) (Nat.not_lt_zero i)⟩
  · exact looseAt_iff i e 0

/-! ### `abstract` (abstract.cpp 14-32) -/

/-- The search loop of `abstract`: `i` counts down from `n`; the first match from the end wins. -/
def absLoop (ps : List Nat) (x off : Nat) : Nat → Option Expr
  | 0 => none
  | i + 1 => if nth 0 ps i = x then some (.bvar (off + ps.length - i - 1)) else absLoop ps x off i

/-- The callback of `abstract(e, n, subst)` (abstract.cpp 18-31); `ps` are the free variables'
names. -/
def abstractCb (ps : List Nat) (m : Expr) (off : Nat) : Option Expr :=
  if !hasFVar m then some m
  else match m with
    | .fvar x => absLoop ps x off ps.length
    | _ => none

/-- `abstract(e, n, subst)`: free variable `ps[i]` becomes bound variable `n - 1 - i`. -/
def abstract (e : Expr) (ps : List Nat) : Expr :=
  if !hasFVar e then e else replaceOff (abstractCb ps) e 0

/-- `abstract` without its early exits, at offset `k`. -/
def abstractAt (ps : List Nat) : Expr → Nat → Expr
  | .fvar x, k => (absLoop ps x k ps.length).getD (.fvar x)
  | .app f a, k => .app (abstractAt ps f k) (abstractAt ps a k)
  | .lam t b, k => .lam (abstractAt ps t k) (abstractAt ps b (k + 1))
  | .pi t b, k => .pi (abstractAt ps t k) (abstractAt ps b (k + 1))
  | .letE t v b, k => .letE (abstractAt ps t k) (abstractAt ps v k) (abstractAt ps b (k + 1))
  | .mdata e, k => .mdata (abstractAt ps e k)
  | .proj s i e, k => .proj s i (abstractAt ps e k)
  | e, _ => e

theorem abstractAt_noFVar (ps : List Nat) : ∀ (e : Expr) (k : Nat), hasFVar e = false → abstractAt ps e k = e := by
  intro e
  induction e with
  | fvar x => intro k h; exact absurd h (by simp [hasFVar, anyFVar])
  | bvar | sort | const | lit => intro _ _; rfl
  | app f a ihf iha =>
      intro k h
      simp only [hasFVar, anyFVar, Bool.or_eq_false_iff] at h
      simp only [abstractAt, ihf k h.1, iha k h.2]
  | lam t b iht ihb | pi t b iht ihb =>
      intro k h
      simp only [hasFVar, anyFVar, Bool.or_eq_false_iff] at h
      simp only [abstractAt, iht k h.1, ihb (k + 1) h.2]
  | letE t v b iht ihv ihb =>
      intro k h
      simp only [hasFVar, anyFVar, Bool.or_eq_false_iff] at h
      simp only [abstractAt, iht k h.1.1, ihv k h.1.2, ihb (k + 1) h.2]
  | mdata e ih | proj _ _ e ih =>
      intro k h
      simp only [hasFVar, anyFVar] at h
      simp only [abstractAt, ih k h]

/-- `abstract` is `abstractAt` at offset 0, early exits included. -/
theorem abstract_eq (e : Expr) (ps : List Nat) : abstract e ps = abstractAt ps e 0 := by
  unfold abstract
  split
  · next h => exact (abstractAt_noFVar ps e 0 (by simpa using h)).symm
  · refine replaceOff_eq _ (abstractAt ps) (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
      (fun _ _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ _ => rfl) ?_ ?_ e 0
    · intro m k r h
      unfold abstractCb at h
      split at h
      · next hf => cases h; exact (abstractAt_noFVar ps m k (by simpa using hf)).symm
      · split at h
        · next x _ => simp only [abstractAt, h, Option.getD]
        · cases h
    · intro m k ha h
      cases m with
      | fvar x =>
          unfold abstractCb at h
          split at h
          · cases h
          · simp only at h; simp only [abstractAt, h, Option.getD]
      | bvar | sort | const | lit => rfl
      | _ => simp [isAtom] at ha

theorem absLoop_some {ps : List Nat} {x off : Nat} : ∀ {i : Nat} {r : Expr}, absLoop ps x off i = some r →
    ∃ i', i' < i ∧ nth 0 ps i' = x ∧ r = .bvar (off + ps.length - i' - 1)
  | 0, _, h => nomatch h
  | i + 1, r, h => by
      unfold absLoop at h
      split at h
      · next hx => cases h; exact ⟨i, Nat.lt_succ_self i, hx, rfl⟩
      · obtain ⟨i', hi', hx, hr⟩ := absLoop_some h
        exact ⟨i', Nat.lt_succ_of_lt hi', hx, hr⟩

theorem absLoop_none {ps : List Nat} {x off : Nat} : ∀ {i : Nat}, (∀ i', i' < i → nth 0 ps i' ≠ x) →
    absLoop ps x off i = none
  | 0, _ => rfl
  | i + 1, h => by
      unfold absLoop
      rw [ite_eq_right (h i (Nat.lt_succ_self i))]
      exact absLoop_none (fun i' hi' => h i' (Nat.lt_succ_of_lt hi'))

theorem absLoop_inj {ps : List Nat} {x off i' : Nat}
    (hinj : ∀ a b, a < ps.length → b < ps.length → nth 0 ps a = nth 0 ps b → a = b)
    (hx : nth 0 ps i' = x) : ∀ {i : Nat}, i' < i → i ≤ ps.length →
    absLoop ps x off i = some (.bvar (off + ps.length - i' - 1))
  | 0, h, _ => absurd h (Nat.not_lt_zero _)
  | i + 1, h, hn => by
      unfold absLoop
      split
      · next he =>
          rw [hinj i i' (Nat.lt_of_succ_le hn) (Nat.lt_of_lt_of_le h hn) (he.trans hx.symm)]
      · next he =>
          have hne : i' ≠ i := fun e => he (e ▸ hx)
          exact absLoop_inj hinj hx (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ h) hne)
            (Nat.le_of_succ_le hn)

end Formalization.Kernel.DeBruijn
