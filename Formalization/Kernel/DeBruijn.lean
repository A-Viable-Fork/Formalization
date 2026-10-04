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


/-! ## The earlier mirrors of Formalization/Kernel/Expr.lean -/

/-- Expr.lean's `liftLoose`, written without exits, is `lift_loose_bvars`. -/
theorem liftLoose_eq (d : Nat) : ∀ (e : Expr) (s : Nat), liftLoose d e s = lift e s d := by
  intro e
  induction e with
  | bvar i =>
      intro s
      rw [lift_eq]
      show _ = Expr.bvar (liftRen s d i)
      unfold liftLoose liftRen
      by_cases h : i < s
      · rw [ite_eq_right (Nat.not_le_of_lt h), ite_eq_left h]
      · rw [ite_eq_left (Nat.le_of_not_lt h), ite_eq_right h]
  | fvar | sort | const | lit => intro s; rw [lift_eq]; rfl
  | app f a ihf iha => intro s; rw [lift_eq]; simp only [liftLoose, rename, ihf, iha, lift_eq]
  | lam t b iht ihb | pi t b iht ihb =>
      intro s; rw [lift_eq]; simp only [liftLoose, rename, iht, ihb, lift_eq]
      exact congrArg _ (rename_congr b (liftRen_up s d))
  | letE t v b iht ihv ihb =>
      intro s; rw [lift_eq]; simp only [liftLoose, rename, iht, ihv, ihb, lift_eq]
      exact congrArg _ (rename_congr b (liftRen_up s d))
  | mdata e ih | proj _ _ e ih => intro s; rw [lift_eq]; simp only [liftLoose, rename, ih, lift_eq]

/-- Expr.lean's `instantiate1 v e k` is the one-variable substitution seen under `k` binders. -/
theorem instantiate1_eq (v : Expr) : ∀ (e : Expr) (k : Nat),
    instantiate1 v e k = subst (upN k (scons [v] .bvar)) e := by
  intro e
  induction e with
  | bvar i =>
      intro k
      show _ = upN k (scons [v] .bvar) i
      unfold instantiate1
      split
      · next h => exact (upN_lt k _ i h).symm
      · next h =>
          split
          · next he =>
              subst he
              show liftLoose i v 0 = upN i (scons [v] .bvar) (i + 0)
              rw [upN_add, liftLoose_eq, lift_zero_eq]; rfl
          · next he =>
              obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_lt (Nat.lt_of_le_of_ne (Nat.le_of_not_lt h) (Ne.symm he))
              rw [Nat.add_assoc, upN_add]
              show Expr.bvar (k + (j + 1) - 1) = Expr.bvar (j + k)
              rw [← Nat.add_assoc, Nat.add_sub_cancel, Nat.add_comm]
  | fvar | sort | const | lit => intro _; rfl
  | app f a ihf iha => intro k; simp only [instantiate1, subst, ihf, iha]
  | lam t b iht ihb | pi t b iht ihb => intro k; simp only [instantiate1, subst, iht, ihb]; rfl
  | letE t w b iht ihw ihb => intro k; simp only [instantiate1, subst, iht, ihw, ihb]; rfl
  | mdata e ih | proj _ _ e ih => intro k; simp only [instantiate1, subst, ih]

theorem instantiate1_eq_instantiate (v e : Expr) : instantiate1 v e 0 = instantiate e 0 [v] := by
  rw [instantiate1_eq, instantiate_zero]; rfl

/-! ## Round trips -/

theorem nth_default {α : Type} (d d' : α) : ∀ (l : List α) (i : Nat), i < l.length →
    nth d l i = nth d' l i
  | [], _, h => absurd h (Nat.not_lt_zero _)
  | _ :: _, 0, _ => rfl
  | _ :: l, i + 1, h => nth_default d d' l i (Nat.lt_of_succ_lt_succ h)

theorem sub_one_sub_lt {n j : Nat} (h : j < n) : n - 1 - j < n :=
  Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.sub_lt (Nat.lt_of_le_of_lt (Nat.zero_le j) h) Nat.one_pos)

theorem add_sub_sub_one {k n i : Nat} (h : i < n) : k + n - i - 1 = k + (n - 1 - i) := by
  rw [Nat.sub_sub, Nat.add_sub_assoc (Nat.succ_le_of_lt h : i + 1 ≤ n)]
  show k + (n - (i + 1)) = _
  rw [Nat.add_comm i 1, ← Nat.sub_sub]

/-- `instantiate_rev` with free variables, at bound variable `j < n`. -/
theorem instSubst_fvars (ps : List Nat) {j : Nat} (hj : j < ps.length) :
    instSubst 0 (fvars ps).reverse j = .fvar (nth 0 ps (ps.length - 1 - j)) := by
  have hl : (fvars ps).length = ps.length := len_map _ _
  rw [instSubst_zero, scons_lt _ _ _ (by rw [len_reverse, hl]; exact hj),
    nth_reverse _ _ _ (by rw [hl]; exact hj), hl,
    nth_default _ (Expr.fvar 0) _ _ (by rw [hl]; exact sub_one_sub_lt hj)]
  exact nth_map Expr.fvar 0 ps _ (sub_one_sub_lt hj)

theorem range_binder {a b k : Nat} (h : max a (b - 1) ≤ k) : a ≤ k ∧ b ≤ k + 1 :=
  ⟨Nat.le_trans (Nat.le_max_left _ _) h, Nat.le_add_of_sub_le (Nat.le_trans (Nat.le_max_right _ _) h)⟩

theorem range_let {a c b k : Nat} (h : max (max a c) (b - 1) ≤ k) : a ≤ k ∧ c ≤ k ∧ b ≤ k + 1 :=
  have h1 := range_binder h
  ⟨Nat.le_trans (Nat.le_max_left _ _) h1.1, Nat.le_trans (Nat.le_max_right _ _) h1.1, h1.2⟩

theorem subst_abstractAt (ps : List Nat) : ∀ (e : Expr) (k : Nat), range e ≤ k →
    subst (upN k (instSubst 0 (fvars ps).reverse)) (abstractAt ps e k) = e := by
  intro e
  induction e with
  | bvar i => intro k h; exact upN_lt k _ i (Nat.lt_of_succ_le h)
  | fvar x =>
      intro k _
      cases hl : absLoop ps x k ps.length with
      | none => simp only [abstractAt, hl, Option.getD]; rfl
      | some r =>
          obtain ⟨i', hi', hx, rfl⟩ := absLoop_some hl
          simp only [abstractAt, hl, Option.getD]
          show upN k _ (k + ps.length - i' - 1) = _
          rw [add_sub_sub_one hi', upN_add, instSubst_fvars ps (sub_one_sub_lt hi'),
            Nat.sub_sub_self (Nat.le_sub_one_of_lt hi'), hx]
          rfl
  | sort | const | lit => intro _ _; rfl
  | app f a ihf iha =>
      intro k h
      simp only [abstractAt, subst, ihf k (Nat.le_trans (Nat.le_max_left _ _) h),
        iha k (Nat.le_trans (Nat.le_max_right _ _) h)]
  | lam t b iht ihb | pi t b iht ihb =>
      intro k h
      have h' := range_binder h
      simp only [abstractAt, subst, iht k h'.1]
      exact congrArg _ (ihb (k + 1) h'.2)
  | letE t v b iht ihv ihb =>
      intro k h
      have h' := range_let h
      simp only [abstractAt, subst, iht k h'.1, ihv k h'.2.1]
      exact congrArg _ (ihb (k + 1) h'.2.2)
  | mdata e ih | proj _ _ e ih => intro k h; simp only [abstractAt, subst, ih k h]

/-- Abstracting free variables out of a term with no loose bound variable, then instantiating
with the same free variables, gives the term back. Repeated variables are allowed: `abstract`
takes the last occurrence, and `instantiate_rev` reads that position back. -/
theorem instantiateRev_abstract (e : Expr) (ps : List Nat) (h : range e = 0) :
    instantiateRev (abstract e ps) (fvars ps) = e := by
  rw [instantiateRev_eq, abstract_eq]
  exact subst_abstractAt ps e 0 (by rw [h]; exact Nat.le_refl 0)

theorem fvar_cond {p : Nat → Bool} {e₁ e₂ : Expr} (h : (anyFVar p e₁ || anyFVar p e₂) = false) :
    anyFVar p e₁ = false ∧ anyFVar p e₂ = false := Bool.or_eq_false_iff.1 h

theorem abstractAt_subst (ps : List Nat) (hnd : ps.Nodup) : ∀ (e : Expr) (k : Nat),
    range e ≤ k + ps.length → (∀ x ∈ ps, anyFVar (· == x) e = false) →
    abstractAt ps (subst (upN k (instSubst 0 (fvars ps).reverse)) e) k = e := by
  have hinj := nodup_nth 0 hnd
  intro e
  induction e with
  | bvar i =>
      intro k h _
      by_cases hk : i < k
      · show abstractAt ps (upN k _ i) k = _
        rw [upN_lt k _ i hk]; rfl
      · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt hk)
        have hj : j < ps.length := Nat.lt_of_add_lt_add_left (Nat.lt_of_succ_le h)
        show abstractAt ps (upN k _ (k + j)) k = _
        rw [upN_add, instSubst_fvars ps hj]
        show (absLoop ps _ k ps.length).getD _ = _
        rw [absLoop_inj hinj rfl (sub_one_sub_lt hj) (Nat.le_refl _), add_sub_sub_one (sub_one_sub_lt hj),
          Nat.sub_sub_self (Nat.le_sub_one_of_lt hj)]
        rfl
  | fvar y =>
      intro k _ hfv
      show (absLoop ps y k ps.length).getD _ = _
      rw [absLoop_none (fun i' hi' he => by
        have := hfv _ (mem_nth 0 ps i' hi')
        rw [he] at this
        simp [anyFVar] at this)]
      rfl
  | sort | const | lit => intro _ _ _; rfl
  | app f a ihf iha =>
      intro k h hfv
      simp only [subst, abstractAt,
        ihf k (Nat.le_trans (Nat.le_max_left _ _) h) (fun x hx => (fvar_cond (hfv x hx)).1),
        iha k (Nat.le_trans (Nat.le_max_right _ _) h) (fun x hx => (fvar_cond (hfv x hx)).2)]
  | lam t b iht ihb | pi t b iht ihb =>
      intro k h hfv
      have h' := range_binder h
      simp only [subst, abstractAt, iht k h'.1 (fun x hx => (fvar_cond (hfv x hx)).1)]
      exact congrArg _ (ihb (k + 1) (by rw [Nat.add_right_comm]; exact h'.2)
        (fun x hx => (fvar_cond (hfv x hx)).2))
  | letE t v b iht ihv ihb =>
      intro k h hfv
      have h' := range_let h
      have hc := fun x hx => Bool.or_eq_false_iff.1 (show ((anyFVar (· == x) t || anyFVar (· == x) v)
        || anyFVar (· == x) b) = false from hfv x hx)
      simp only [subst, abstractAt, iht k h'.1 (fun x hx => (Bool.or_eq_false_iff.1 (hc x hx).1).1),
        ihv k h'.2.1 (fun x hx => (Bool.or_eq_false_iff.1 (hc x hx).1).2)]
      exact congrArg _ (ihb (k + 1) (by rw [Nat.add_right_comm]; exact h'.2.2) (fun x hx => (hc x hx).2))
  | mdata e ih | proj _ _ e ih => intro k h hfv; simp only [subst, abstractAt, ih k h hfv]

/-- Instantiating with distinct free variables that do not occur in the term, then abstracting
them, gives the term back, when every loose bound variable is one of the instantiated ones. -/
theorem abstract_instantiateRev (e : Expr) (ps : List Nat) (hnd : ps.Nodup)
    (hfv : ∀ x ∈ ps, anyFVar (· == x) e = false) (hr : range e ≤ ps.length) :
    abstract (instantiateRev e (fvars ps)) ps = e := by
  rw [instantiateRev_eq, abstract_eq]
  exact abstractAt_subst ps hnd e 0 (by rw [Nat.zero_add]; exact hr) hfv

/-! ## Lifting and lowering -/

theorem lift_zero (e : Expr) (s : Nat) : lift e s 0 = e := by
  unfold lift; rw [ite_eq_left (Or.inl rfl)]

theorem lift_lift (e : Expr) {s s' d d' : Nat} (h1 : s ≤ s') (h2 : s' ≤ s + d) :
    lift (lift e s d) s' d' = lift e s (d + d') := by
  rw [lift_eq, lift_eq, lift_eq, rename_rename]
  refine rename_congr e (fun i => ?_)
  by_cases h : i < s
  · simp only [liftRen, h, Nat.lt_of_lt_of_le h h1, ite_true]
  · have h' : ¬ i + d < s' :=
      Nat.not_lt_of_le (Nat.le_trans h2 (Nat.add_le_add_right (Nat.le_of_not_lt h) d))
    simp only [liftRen, h, h', ite_false, Nat.add_assoc]

theorem lower_lift (e : Expr) (s d : Nat) : lower (lift e s d) (s + d) d = e := by
  rw [lift_eq, lower_eq _ (Nat.le_add_left d s), rename_rename]
  refine rename_id_of_range (fun i _ => ?_)
  by_cases h : i < s
  · simp only [liftRen, lowerRen, h, Nat.lt_of_lt_of_le h (Nat.le_add_right s d), ite_true]
  · have h' : ¬ i + d < s + d := fun h' => h (Nat.lt_of_add_lt_add_right h')
    simp only [liftRen, lowerRen, h, h', ite_false, Nat.add_sub_cancel]

/-- Instantiating a variable that lifting has just skipped gives the term back. -/
theorem instantiate_lift (e v : Expr) (s : Nat) : instantiate (lift e s 1) s [v] = e := by
  rw [instantiate_eq, lift_eq, rename_eq_subst, subst_subst]
  refine (subst_congr e (τ := .bvar) (fun i => ?_)).trans (subst_bvar e)
  show instSubst s [v] (liftRen s 1 i) = _
  by_cases h : i < s
  · rw [liftRen, ite_eq_left h, instSubst, ite_eq_left h]
  · rw [liftRen, ite_eq_right h, instSubst,
      ite_eq_right (fun h' => h (Nat.lt_of_succ_lt h')), Nat.sub_add_comm (Nat.le_of_not_lt h)]
    show Expr.bvar (i - s + s) = _
    rw [Nat.sub_add_cancel (Nat.le_of_not_lt h)]

/-- When bound variable `s` does not occur, lowering past it is instantiating it with anything:
the dead-`let` branch of `local_ctx::mk_binding` (`lower_loose_bvars(r, 1, 1)` after
`has_loose_bvar(r, 0)` fails). -/
theorem lower_eq_instantiate (e v : Expr) (s : Nat) (h : hasLooseBVar e s = false) :
    lower e (s + 1) 1 = instantiate e s [v] := by
  rw [lower_eq e (Nat.le_add_left 1 s), rename_eq_subst, instantiate_eq]
  refine subst_congr_loose e (fun i hi => ?_)
  have hne : i ≠ s := fun he => by
    rw [he] at hi; rw [(hasLooseBVar_iff e s).2 hi] at h; exact Bool.noConfusion h
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · rw [lowerRen, ite_eq_left (Nat.lt_succ_of_lt hlt), instSubst, ite_eq_left hlt]
  · obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_lt hgt
    rw [lowerRen, ite_eq_right (fun h' => Nat.lt_irrefl _ (Nat.lt_of_lt_of_le h'
      (Nat.succ_le_succ (Nat.le_add_right s q)))), instSubst,
      ite_eq_right (Nat.not_lt_of_le (Nat.le_trans (Nat.le_add_right s q) (Nat.le_succ _))),
      Nat.add_assoc, Nat.add_sub_cancel_left]
    show Expr.bvar (s + (q + 1) - 1) = Expr.bvar (q + s)
    rw [← Nat.add_assoc, Nat.add_sub_cancel, Nat.add_comm]

/-! ## The loose range after each operation -/

theorem range_lift (e : Expr) (s d : Nat) : range (lift e s d) ≤ range e + d := by
  rw [lift_eq]
  refine range_rename_le e _ _ (fun i hi => Nat.lt_of_le_of_lt ?_ (Nat.add_lt_add_right (looseIn_range hi) d))
  unfold liftRen; split
  · exact Nat.le_add_right i d
  · exact Nat.le_refl _

theorem range_lower (e : Expr) {s d : Nat} (hd : d ≤ s) : range (lower e s d) ≤ max s (range e - d) := by
  rw [lower_eq e hd]
  refine range_rename_le e _ _ (fun i hi => ?_)
  unfold lowerRen; split
  · next h => exact Nat.lt_of_lt_of_le h (Nat.le_max_left _ _)
  · next h =>
      exact Nat.lt_of_lt_of_le (Nat.sub_lt_sub_right (Nat.le_trans hd (Nat.le_of_not_lt h))
        (looseIn_range hi)) (Nat.le_max_right _ _)

theorem range_instantiate (e : Expr) (s : Nat) (vs : List Expr) (R : Nat) (hv : ∀ v ∈ vs, range v ≤ R) :
    range (instantiate e s vs) ≤ max (max s (range e - vs.length)) R := by
  rw [instantiate_eq]
  refine range_subst_le e _ _ (fun i hi => ?_)
  have hi' := looseIn_range hi
  unfold instSubst; split
  · next h =>
      exact Nat.le_trans (Nat.succ_le_of_lt h) (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _))
  · next h =>
      obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt h)
      rw [Nat.add_sub_cancel_left]
      by_cases hq : q < vs.length
      · rw [scons_lt _ _ _ hq]
        exact Nat.le_trans (hv _ (mem_nth _ vs q hq)) (Nat.le_max_right _ _)
      · have hq' := Nat.le_of_not_lt hq
        rw [scons_ge _ _ _ hq']
        show q - vs.length + s + 1 ≤ _
        refine Nat.le_trans ?_ (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _))
        rw [Nat.add_comm (q - vs.length) s, ← Nat.add_sub_assoc hq',
          ← Nat.sub_add_comm (Nat.le_trans hq' (Nat.le_add_left q s))]
        exact Nat.sub_le_sub_right (Nat.succ_le_of_lt hi') _

/-- Instantiating every loose variable with closed terms gives a closed term: what `whnf_core`'s
unreachable `BVar` case and the checker's openings of binders rely on. -/
theorem range_instantiate_closed (e : Expr) (vs : List Expr) (hv : ∀ v ∈ vs, range v = 0)
    (h : range e ≤ vs.length) : range (instantiate e 0 vs) = 0 := by
  have := range_instantiate e 0 vs 0 (fun v hv' => Nat.le_of_eq (hv v hv'))
  rw [Nat.sub_eq_zero_of_le h] at this
  exact Nat.eq_zero_of_le_zero this

theorem mem_of_mem_reverse {α : Type} {a : α} : ∀ {l : List α}, a ∈ l.reverse → a ∈ l
  | [], h => h
  | b :: l, h => by
      rw [List.reverse_cons] at h
      rcases List.mem_append.1 h with h | h
      · exact .tail _ (mem_of_mem_reverse h)
      · cases h with
        | head => exact .head _
        | tail _ h => exact nomatch h

theorem range_instantiateRev_closed (e : Expr) (vs : List Expr) (hv : ∀ v ∈ vs, range v = 0)
    (h : range e ≤ vs.length) : range (instantiateRev e vs) = 0 := by
  rw [instantiateRev_eq_instantiate]
  exact range_instantiate_closed e _ (fun v hv' => hv v (mem_of_mem_reverse hv'))
    (by rw [len_reverse]; exact h)

theorem max_mono {a a' c c' : Nat} (h : a ≤ a') (h' : c ≤ c') : max a c ≤ max a' c' :=
  max_le_of (Nat.le_trans h (Nat.le_max_left _ _)) (Nat.le_trans h' (Nat.le_max_right _ _))

theorem pred_max {x a c : Nat} (h : x ≤ max a (c + 1)) : x - 1 ≤ max (a - 1) c := by
  refine Nat.sub_le_of_le_add (Nat.le_trans h (max_le_of ?_ ?_))
  · exact Nat.le_trans (Nat.le_add_of_sub_le (Nat.le_refl _)) (Nat.add_le_add_right (Nat.le_max_left _ _) 1)
  · exact Nat.add_le_add_right (Nat.le_max_right _ _) 1

theorem range_abstractAt (ps : List Nat) : ∀ (e : Expr) (k : Nat),
    range (abstractAt ps e k) ≤ max (range e) (k + ps.length) := by
  intro e
  induction e with
  | bvar i => intro k; exact Nat.le_max_left _ _
  | fvar x =>
      intro k
      cases hl : absLoop ps x k ps.length with
      | none => simp only [abstractAt, hl, Option.getD]; exact Nat.zero_le _
      | some r =>
          obtain ⟨i', hi', _, rfl⟩ := absLoop_some hl
          simp only [abstractAt, hl, Option.getD]
          show k + ps.length - i' - 1 + 1 ≤ _
          have hpos : 0 < k + ps.length - i' :=
            Nat.sub_pos_of_lt (Nat.lt_of_lt_of_le hi' (Nat.le_add_left _ _))
          refine Nat.le_trans (Nat.succ_le_of_lt (Nat.lt_of_lt_of_le (Nat.sub_lt hpos Nat.one_pos)
            (Nat.sub_le _ _))) (Nat.le_max_right _ _)
  | sort | const | lit => intro _; exact Nat.zero_le _
  | app f a ihf iha =>
      intro k
      exact max_le_of (Nat.le_trans (ihf k) (max_mono (Nat.le_max_left _ _) (Nat.le_refl _)))
        (Nat.le_trans (iha k) (max_mono (Nat.le_max_right _ _) (Nat.le_refl _)))
  | lam t b iht ihb | pi t b iht ihb =>
      intro k
      have hb := ihb (k + 1)
      rw [Nat.add_right_comm] at hb
      exact max_le_of (Nat.le_trans (iht k) (max_mono (Nat.le_max_left _ _) (Nat.le_refl _)))
        (Nat.le_trans (pred_max hb) (max_mono (Nat.le_max_right _ _) (Nat.le_refl _)))
  | letE t v b iht ihv ihb =>
      intro k
      have hb := ihb (k + 1)
      rw [Nat.add_right_comm] at hb
      refine max_le_of (max_le_of ?_ ?_) ?_
      · exact Nat.le_trans (iht k) (max_mono (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)) (Nat.le_refl _))
      · exact Nat.le_trans (ihv k) (max_mono (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)) (Nat.le_refl _))
      · exact Nat.le_trans (pred_max hb) (max_mono (Nat.le_max_right _ _) (Nat.le_refl _))
  | mdata e ih | proj _ _ e ih => intro k; exact ih k

/-- After `abstract` over `n` free variables, the loose range is at most `n` more than nothing:
`mk_binding` then wraps `n` binders, and the result is closed when `e` was. -/
theorem range_abstract (e : Expr) (ps : List Nat) : range (abstract e ps) ≤ max (range e) ps.length := by
  rw [abstract_eq]
  have := range_abstractAt ps e 0
  rw [Nat.zero_add] at this
  exact this


/-! ## Beta reduction -/

/-- `get_app_rev_args` (expr.cpp 257-264): the arguments, last first. -/
def getAppRevArgs : Expr → List Expr
  | .app f a => a :: getAppRevArgs f
  | _ => []

/-- The loop of `mk_rev_app(f, n, args)` (expr.cpp 216-224): `r := app(r, args[i])` for `i` from
`n - 1` down to 0. -/
def mkRevAppLoop (args : List Expr) : Expr → Nat → Expr
  | r, 0 => r
  | r, i + 1 => mkRevAppLoop args (.app r (nth (.bvar 0) args i)) i

/-- `mk_rev_app(f, n, args)`. -/
def mkRevApp (f : Expr) (n : Nat) (args : List Expr) : Expr := mkRevAppLoop args f n

def isApp : Expr → Bool
  | .app _ _ => true
  | _ => false

def isLam : Expr → Bool
  | .lam _ _ => true
  | _ => false

/-- The lambda-counting loop of `whnf_core`'s beta step (type_checker.cpp 515-520): from the
head lambda with `m = 1`, step into the body while it is a lambda and `m < n`. -/
def peel (n : Nat) : Expr → Nat → Expr × Nat
  | .lam t b, m => if isLam b && decide (m < n) then peel n b (m + 1) else (.lam t b, m)
  | e, m => (e, m)

/-- The rest of the beta step (type_checker.cpp 523): instantiate the body of the last lambda
with the sub-array of `m` arguments starting at `n - m`, then `mk_rev_app` the first `n - m`. -/
def betaFin (rargs : List Expr) : Expr × Nat → Expr
  | (.lam _ b, m) =>
      mkRevApp (instantiate b 0 (rargs.drop (rargs.length - m))) (rargs.length - m) rargs
  | (g, _) => g

/-- The beta step of `whnf_core` (type_checker.cpp 512-523) on its head `f`, a lambda, and the
arguments `rargs` as `get_app_rev_args` leaves them. -/
def betaStep (f : Expr) (rargs : List Expr) : Expr := betaFin rargs (peel rargs.length f 1)

/-- Lambdas with the given binder types around a body. -/
def lams : List Expr → Expr → Expr
  | [], b => b
  | t :: ts, b => .lam t (lams ts b)

/-- One beta step in the substitution semantics: `(λ x. b) a ↦ b[a/x]`. -/
def beta1 (b a : Expr) : Expr := subst (scons [a] .bvar) b

/-- Beta steps one argument at a time while the head is a lambda; then the rest applied. -/
def betaSeq : Expr → List Expr → Expr
  | .lam _ b, a :: as => betaSeq (beta1 b a) as
  | f, as => mkAppN f as

theorem getAppRevArgs_eq : ∀ e : Expr, getAppRevArgs e = (getAppArgs e).reverse
  | .app f a => by
      show a :: getAppRevArgs f = (getAppArgs f ++ [a]).reverse
      rw [reverse_append', getAppRevArgs_eq f]; rfl
  | .bvar _ | .fvar _ | .sort _ | .const _ _ | .lam _ _ | .pi _ _ | .letE _ _ _ | .lit _
  | .mdata _ | .proj _ _ _ => rfl

/-- On `f a₁ … aₙ` with `f` not an application, `get_app_rev_args` gives `[aₙ, …, a₁]`. -/
theorem getAppRevArgs_mkAppN (f : Expr) (as : List Expr) (hf : getAppArgs f = []) :
    getAppRevArgs (mkAppN f as) = as.reverse := by
  rw [getAppRevArgs_eq, Formalization.Kernel.Expr.Expr.getAppArgs_mkAppN, hf, List.nil_append]

theorem take_succ' {α : Type} (d : α) : ∀ (l : List α) (n : Nat), n < l.length →
    l.take (n + 1) = l.take n ++ [nth d l n]
  | [], _, h => absurd h (Nat.not_lt_zero _)
  | _ :: _, 0, _ => rfl
  | a :: l, n + 1, h => congrArg (a :: ·) (take_succ' d l n (Nat.lt_of_succ_lt_succ h))

/-- `mk_rev_app(f, n, args)` is `f args[n-1] … args[0]`: it applies the first `n` entries in
reverse. -/
theorem mkRevApp_eq : ∀ (f : Expr) (n : Nat) (args : List Expr), n ≤ args.length →
    mkRevApp f n args = mkAppN f (args.take n).reverse
  | f, 0, _, _ => rfl
  | f, n + 1, args, h => by
      show mkRevAppLoop args (.app f (nth (.bvar 0) args n)) n = _
      rw [take_succ' (.bvar 0) args n (Nat.lt_of_succ_le h), reverse_append']
      exact mkRevApp_eq _ n args (Nat.le_of_succ_le h)

theorem peel_lams (n : Nat) (body : Expr) : ∀ (ts : List Expr) (t : Expr) (c : Nat),
    c + ts.length ≤ n → (isLam body = false ∨ c + ts.length = n) →
    ∃ t', peel n (lams (t :: ts) body) c = (.lam t' body, c + ts.length)
  | [], t, c, _, hs => by
      refine ⟨t, ?_⟩
      show peel n (.lam t body) c = (.lam t body, c)
      unfold peel
      rcases hs with hs | hs
      · rw [hs, Bool.false_and, ite_eq_right Bool.false_ne_true]
      · rw [show decide (c < n) = false from decide_eq_false (hs ▸ Nat.lt_irrefl c),
          Bool.and_false, ite_eq_right Bool.false_ne_true]
  | t' :: ts, t, c, hl, hs => by
      have hc : c < n := Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.succ_pos _)) hl
      have e1 : c + (t' :: ts).length = (c + 1) + ts.length := Nat.add_right_comm _ _ _ ▸ rfl
      rw [e1] at hl hs ⊢
      obtain ⟨u, hu⟩ := peel_lams n body ts t' (c + 1) hl hs
      refine ⟨u, ?_⟩
      show peel n (.lam t (.lam t' (lams ts body))) c = _
      unfold peel
      rw [show (isLam (.lam t' (lams ts body)) && decide (c < n)) = true by simp [isLam, hc],
        ite_eq_left rfl]
      exact hu

/-- The beta step of `whnf_core` on `(λ x₁ … xₘ. b) a₁ … aₘ a'₁ … a'ₖ`: `b` is instantiated with
`[aₘ, …, a₁]` (the last argument for bound variable 0), and the remaining arguments are applied in
their original order. The step stops at `m` lambdas because `b` is not a lambda or no argument is
left. -/
theorem betaStep_lams (t : Expr) (ts : List Expr) (body : Expr) (pre post : List Expr)
    (hlen : pre.length = ts.length + 1) (hstop : post = [] ∨ isLam body = false) :
    betaStep (lams (t :: ts) body) (pre ++ post).reverse = mkAppN (instantiate body 0 pre.reverse) post := by
  have hn : (pre ++ post).reverse.length = pre.length + post.length := by rw [len_reverse, len_append]
  have hm : 1 + ts.length = pre.length := by rw [hlen, Nat.add_comm]
  obtain ⟨t', hp⟩ := peel_lams (pre ++ post).reverse.length body ts t 1
    (by rw [hm, hn]; exact Nat.le_add_right _ _)
    (by rcases hstop with h | h
        · right; rw [hm, hn, h]; rfl
        · left; exact h)
  unfold betaStep
  rw [hp, hm]
  show mkRevApp (instantiate body 0 ((pre ++ post).reverse.drop ((pre ++ post).reverse.length - pre.length)))
    ((pre ++ post).reverse.length - pre.length) (pre ++ post).reverse = _
  rw [hn, Nat.add_sub_cancel_left]
  rw [reverse_append', mkRevApp_eq _ _ _ (by rw [len_append, len_reverse]; exact Nat.le_add_right _ _)]
  have h1 := drop_left post.reverse pre.reverse
  have h2 := take_left post.reverse pre.reverse
  rw [len_reverse] at h1 h2
  rw [h1, h2, reverse_reverse']

theorem upN_up : ∀ (n : Nat) (σ : Nat → Expr), upN n (up σ) = upN (n + 1) σ
  | 0, _ => rfl
  | n + 1, σ => congrArg up (upN_up n σ)

theorem subst_lams : ∀ (ts : List Expr) (σ : Nat → Expr) (b : Expr),
    ∃ us : List Expr, us.length = ts.length ∧ subst σ (lams ts b) = lams us (subst (upN ts.length σ) b)
  | [], _, _ => ⟨[], rfl, rfl⟩
  | t :: ts, σ, b => by
      obtain ⟨us, hl, he⟩ := subst_lams ts (up σ) b
      refine ⟨subst σ t :: us, congrArg (· + 1) hl, ?_⟩
      show Expr.lam (subst σ t) (subst (up σ) (lams ts b)) = _
      rw [he, upN_up]; rfl

theorem scons_append : ∀ (l l' : List Expr) (σ : Nat → Expr) (i : Nat),
    scons (l ++ l') σ i = scons l (scons l' σ) i
  | [], _, _, _ => rfl
  | _ :: _, _, _, 0 => rfl
  | _ :: l, l', σ, i + 1 => scons_append l l' σ i

theorem subst_scons_upN (R : List Expr) (τ : Nat → Expr) (i : Nat) :
    subst (scons R .bvar) (upN R.length τ i) = scons R τ i := by
  by_cases h : i < R.length
  · rw [upN_lt _ _ _ h]; show scons R .bvar i = _; rw [scons_lt _ _ _ h, scons_lt _ _ _ h]
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt h)
    rw [upN_add, rename_eq_subst, subst_subst, scons_ge _ _ _ (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
    refine (subst_congr _ (τ := .bvar) (fun x => ?_)).trans (subst_bvar _)
    show scons R .bvar (x + R.length) = _
    rw [scons_ge _ _ _ (Nat.le_add_left _ _), Nat.add_sub_cancel]

/-- `m` successive one-argument beta steps on `m` lambdas substitute the arguments at once, the
last argument for bound variable 0. -/
theorem betaSeq_lams : ∀ (pre ts : List Expr) (body : Expr), ts.length = pre.length →
    betaSeq (lams ts body) pre = subst (scons pre.reverse .bvar) body
  | [], [], body, _ => by
      refine Eq.trans ?_ (subst_bvar body).symm
      cases body <;> rfl
  | [], _ :: _, _, h => nomatch h
  | _ :: _, [], _, h => nomatch h
  | a :: pre, t :: ts, body, h => by
      obtain ⟨us, hl, he⟩ := subst_lams ts (scons [a] .bvar) body
      show betaSeq (beta1 (lams ts body) a) pre = _
      rw [beta1, he, betaSeq_lams pre us _ (hl.trans (Nat.succ.inj h)), subst_subst, List.reverse_cons]
      refine subst_congr body (fun i => ?_)
      rw [scons_append, ← subst_scons_upN, len_reverse, ← Nat.succ.inj h]

/-- The beta step of `whnf_core` is `m` successive one-argument beta steps. -/
theorem betaStep_betaSeq (t : Expr) (ts : List Expr) (body : Expr) (pre post : List Expr)
    (hlen : pre.length = ts.length + 1) (hstop : post = [] ∨ isLam body = false) :
    betaStep (lams (t :: ts) body) (pre ++ post).reverse = mkAppN (betaSeq (lams (t :: ts) body) pre) post := by
  rw [betaStep_lams t ts body pre post hlen hstop, instantiate_zero,
    betaSeq_lams pre (t :: ts) body hlen.symm]

/-! ### `apply_beta`, `is_head_beta`, `head_beta_reduce` (instantiate.cpp 164-209) -/

/-- The fallback branch of `apply_beta_rec`: instantiate with the first `i` arguments and apply
the rest. -/
def betaRest (rargs : List Expr) (e : Expr) (i : Nat) : Expr :=
  mkRevApp (instantiate e 0 (rargs.drop (rargs.length - i))) (rargs.length - i) rargs

/-- `apply_beta_rec` (instantiate.cpp 168-193) with `zeta = false`; `pd` is `preserve_data`. -/
def applyBetaRec (pd : Bool) (rargs : List Expr) : Expr → Nat → Expr
  | .lam _ b, i => if i + 1 < rargs.length then applyBetaRec pd rargs b (i + 1) else instantiate b 0 rargs
  | .mdata e, i => if pd then betaRest rargs (.mdata e) i else applyBetaRec pd rargs e i
  | e, i => betaRest rargs e i

/-- `apply_beta(f, n, rev_args, preserve_data, false)`. -/
def applyBeta (f : Expr) (rargs : List Expr) (pd : Bool := true) : Expr :=
  if rargs.length = 0 then f else applyBetaRec pd rargs f 0

/-- `is_head_beta`. -/
def isHeadBeta (t : Expr) : Bool := isApp t && isLam (getAppFn t)

/-- One round of `head_beta_reduce`; the C++ repeats it while `is_head_beta` holds. -/
def headBetaStep (t : Expr) : Expr :=
  if isHeadBeta t then applyBeta (getAppFn t) (getAppRevArgs t) else t

theorem applyBetaRec_lam (rargs : List Expr) : ∀ (b t : Expr) (i : Nat), i + 1 ≤ rargs.length →
    applyBetaRec true rargs (.lam t b) i = betaFin rargs (peel rargs.length (.lam t b) (i + 1)) := by
  intro b
  induction b with
  | lam t' b' _ ihb =>
      intro t i hi
      unfold applyBetaRec peel
      by_cases h : i + 1 < rargs.length
      · rw [ite_eq_left h, show (isLam (.lam t' b') && decide (i + 1 < rargs.length)) = true by
          simp [isLam, h], ite_eq_left rfl]
        exact ihb t' (i + 1) h
      · have he : i + 1 = rargs.length := Nat.le_antisymm hi (Nat.le_of_not_lt h)
        rw [ite_eq_right h, show (isLam (.lam t' b') && decide (i + 1 < rargs.length)) = false by
          simp [h], ite_eq_right Bool.false_ne_true]
        show _ = mkRevApp _ _ _
        rw [← he, Nat.sub_self]; rfl
  | _ =>
      intro t i hi
      unfold applyBetaRec peel
      rw [show (isLam _ && decide (i + 1 < rargs.length)) = false by simp [isLam],
        ite_eq_right Bool.false_ne_true]
      by_cases h : i + 1 < rargs.length
      · rw [ite_eq_left h]; first | rfl | (simp only [applyBetaRec]; rfl)
      · have he : i + 1 = rargs.length := Nat.le_antisymm hi (Nat.le_of_not_lt h)
        rw [ite_eq_right h]
        show _ = mkRevApp _ _ _
        rw [← he, Nat.sub_self]; rfl

/-- `apply_beta` with its default flags computes `whnf_core`'s beta step. -/
theorem applyBeta_eq_betaStep (t b : Expr) (rargs : List Expr) (h : rargs ≠ []) :
    applyBeta (.lam t b) rargs = betaStep (.lam t b) rargs := by
  have hl : 0 < rargs.length := by
    cases rargs with
    | nil => exact absurd rfl h
    | cons => exact Nat.succ_pos _
  unfold applyBeta
  rw [ite_eq_right (Nat.ne_of_gt hl)]
  exact applyBetaRec_lam rargs b t 0 hl

theorem isApp_mkAppN : ∀ (f a : Expr) (as : List Expr), isApp (mkAppN f (a :: as)) = true
  | _, _, [] => rfl
  | f, a, b :: as => isApp_mkAppN (.app f a) b as

theorem getAppFn_lams (t : Expr) (ts : List Expr) (body : Expr) :
    getAppFn (lams (t :: ts) body) = lams (t :: ts) body := rfl

/-- One round of `head_beta_reduce` on a redex. -/
theorem headBetaStep_lams (t : Expr) (ts : List Expr) (body : Expr) (pre post : List Expr)
    (hlen : pre.length = ts.length + 1) (hstop : post = [] ∨ isLam body = false) :
    headBetaStep (mkAppN (lams (t :: ts) body) (pre ++ post)) = mkAppN (instantiate body 0 pre.reverse) post := by
  obtain ⟨a, pre', rfl⟩ : ∃ a pre', pre = a :: pre' := by
    cases pre with
    | nil => exact nomatch hlen
    | cons a pre' => exact ⟨a, pre', rfl⟩
  unfold headBetaStep isHeadBeta
  rw [List.cons_append, isApp_mkAppN, Formalization.Kernel.Expr.Expr.getAppFn_mkAppN,
    getAppRevArgs_mkAppN _ _ rfl, ← List.cons_append, getAppFn_lams]
  rw [ite_eq_left (show (true && isLam (lams (t :: ts) body)) = true from rfl)]
  show applyBeta (.lam t (lams ts body)) _ = _
  rw [applyBeta_eq_betaStep _ _ _ (by
    rw [reverse_append']; intro hc
    have := congrArg List.length hc
    rw [len_append, len_reverse, len_reverse] at this
    exact Nat.noConfusion (Nat.eq_zero_of_add_eq_zero_left this))]
  exact betaStep_lams t ts body _ post hlen hstop

/-! ### `cheap_beta_reduce` (instantiate.cpp 211-230), called by `infer_lambda` and `infer_let` -/

/-- Its lambda-counting loop. -/
def cheapPeel (n : Nat) : Expr → Nat → Expr × Nat
  | .lam t b, i => if i < n then cheapPeel n b (i + 1) else (.lam t b, i)
  | e, i => (e, i)

/-- `cheap_beta_reduce`: reduce only when the remaining body is closed or a bound variable. -/
def cheapBeta (e : Expr) : Expr :=
  if isApp e && isLam (getAppFn e) then
    match cheapPeel (getAppArgs e).length (getAppFn e) 0 with
    | (fn, i) =>
      if range fn = 0 then mkAppN fn ((getAppArgs e).drop i)
      else match fn with
        | .bvar j => mkAppN (nth (.bvar 0) (getAppArgs e) (i - j - 1)) ((getAppArgs e).drop i)
        | _ => e
  else e

theorem cheapPeel_lams (n : Nat) (body : Expr) : ∀ (ts : List Expr) (c : Nat),
    c + ts.length ≤ n → (isLam body = false ∨ c + ts.length = n) →
    cheapPeel n (lams ts body) c = (body, c + ts.length)
  | [], c, _, hs => by
      show cheapPeel n body c = (body, c)
      cases body with
      | lam t b =>
          rcases hs with hs | hs
          · exact nomatch hs
          · unfold cheapPeel; rw [ite_eq_right (hs ▸ Nat.lt_irrefl c)]
      | _ => rfl
  | t :: ts, c, hl, hs => by
      have hc : c < n := Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.succ_pos _)) hl
      have e1 : c + (t :: ts).length = (c + 1) + ts.length := Nat.add_right_comm _ _ _ ▸ rfl
      rw [e1] at hl hs ⊢
      show cheapPeel n (.lam t (lams ts body)) c = _
      unfold cheapPeel
      rw [ite_eq_left hc]
      exact cheapPeel_lams n body ts (c + 1) hl hs

/-- `cheap_beta_reduce` returns its input or the beta reduct, on a redex whose body's loose
variables are all bound by the redex's lambdas (as on the closed types it is given). -/
theorem cheapBeta_sound (t : Expr) (ts : List Expr) (body : Expr) (pre post : List Expr)
    (hlen : pre.length = ts.length + 1) (hstop : post = [] ∨ isLam body = false)
    (hr : range body ≤ pre.length) :
    cheapBeta (mkAppN (lams (t :: ts) body) (pre ++ post)) = mkAppN (lams (t :: ts) body) (pre ++ post) ∨
    cheapBeta (mkAppN (lams (t :: ts) body) (pre ++ post)) = mkAppN (instantiate body 0 pre.reverse) post := by
  obtain ⟨a, pre', rfl⟩ : ∃ a pre', pre = a :: pre' := by
    cases pre with
    | nil => exact nomatch hlen
    | cons a pre' => exact ⟨a, pre', rfl⟩
  have hfn := Formalization.Kernel.Expr.Expr.getAppFn_mkAppN (lams (t :: ts) body) ((a :: pre') ++ post)
  have hargs : getAppArgs (mkAppN (lams (t :: ts) body) ((a :: pre') ++ post)) = (a :: pre') ++ post := by
    rw [Formalization.Kernel.Expr.Expr.getAppArgs_mkAppN]; rfl
  have hpeel := cheapPeel_lams ((a :: pre') ++ post).length body (t :: ts) 0
    (by rw [Nat.zero_add, len_append]; exact Nat.le_trans (Nat.le_of_eq hlen.symm) (Nat.le_add_right _ _))
    (by rcases hstop with h | h
        · right; rw [Nat.zero_add, len_append, h]; exact hlen.symm
        · left; exact h)
  rw [Nat.zero_add, show (t :: ts).length = (a :: pre').length from hlen.symm] at hpeel
  unfold cheapBeta
  rw [List.cons_append, isApp_mkAppN, ← List.cons_append, hfn, hargs, getAppFn_lams]
  rw [ite_eq_left (show (true && isLam (lams (t :: ts) body)) = true from rfl)]
  simp only [hpeel]
  have hd := drop_left (a :: pre') post
  by_cases h0 : range body = 0
  · right
    rw [ite_eq_left h0, hd, instantiate, ite_eq_left (Or.inl (by rw [h0]; exact Nat.le_refl 0))]
  · rw [ite_eq_right h0]
    cases body with
    | bvar j =>
        right
        simp only
        have hj : j < (a :: pre').length := Nat.lt_of_succ_le hr
        rw [hd, instantiate_zero, Nat.sub_right_comm, nth_append_left _ _ _ _ (sub_one_sub_lt hj)]
        show _ = mkAppN (scons (a :: pre').reverse .bvar j) post
        rw [scons_lt _ _ _ (by rw [len_reverse]; exact hj), nth_reverse _ _ _ hj]
    | _ => left; rfl


/-! ## Non-degeneracy: wrong mirrors refuted on concrete terms -/

/-- Wrong: the beta step instantiating with the arguments in application order. -/
def betaStepFwd (f : Expr) (rargs : List Expr) : Expr :=
  match peel rargs.length f 1 with
  | (.lam _ b, m) =>
      mkRevApp (instantiate b 0 (rargs.drop (rargs.length - m)).reverse) (rargs.length - m) rargs
  | (g, _) => g

/-- Wrong: the beta step applying the remaining arguments with `mk_app` on the reversed buffer. -/
def betaStepApp (f : Expr) (rargs : List Expr) : Expr :=
  match peel rargs.length f 1 with
  | (.lam _ b, m) => mkAppN (instantiate b 0 (rargs.drop (rargs.length - m))) (rargs.take (rargs.length - m))
  | (g, _) => g

/-- Wrong: `instantiate` with `<` for `≤` at the lower end of the block (off by one). -/
def instCbStrict (s : Nat) (vs : List Expr) (m : Expr) (off : Nat) : Option Expr :=
  if range m ≤ s + off then some m
  else match m with
    | .bvar i => if s + off < i then
        (if i < s + off + vs.length then some (lift (nth (.bvar 0) vs (i - (s + off))) 0 off)
         else some (.bvar (i - vs.length)))
      else none
    | _ => none

/-- Wrong: `instantiate` lifting the substituted term by one more than the binders crossed. -/
def instCbLift1 (s : Nat) (vs : List Expr) (m : Expr) (off : Nat) : Option Expr :=
  if range m ≤ s + off then some m
  else match m with
    | .bvar i => if s + off ≤ i then
        (if i < s + off + vs.length then some (lift (nth (.bvar 0) vs (i - (s + off))) 0 (off + 1))
         else some (.bvar (i - vs.length)))
      else none
    | _ => none

/-- Wrong: `instantiate_rev` reading `vs[n - j]` (off by one). -/
def instRevCbOff (vs : List Expr) (m : Expr) (off : Nat) : Option Expr :=
  if range m ≤ off then some m
  else match m with
    | .bvar i => if off ≤ i then
        (if i < off + vs.length then some (lift (nth (.bvar 0) vs (vs.length - (i - off))) 0 off)
         else some (.bvar (i - vs.length)))
      else none
    | _ => none

/-- Wrong: `lift_loose_bvars` with `<` for `≤` (off by one). -/
def liftCbStrict (s d : Nat) (m : Expr) (off : Nat) : Option Expr :=
  if range m ≤ s + off then some m
  else match m with
    | .bvar i => if s + off < i then some (.bvar (i + d)) else none
    | _ => none

/-- Wrong: `abstract` scanning the free variables from the front. -/
def absLoopFwd (ps : List Nat) (x off : Nat) : Nat → Nat → Option Expr
  | 0, _ => none
  | k + 1, i => if nth 0 ps i = x then some (.bvar (off + ps.length - i - 1)) else absLoopFwd ps x off k (i + 1)

def abstractCbFwd (ps : List Nat) (m : Expr) (off : Nat) : Option Expr :=
  if !hasFVar m then some m
  else match m with
    | .fvar x => absLoopFwd ps x off ps.length 0
    | _ => none

/-- `λ x y. x`, `λ x. x`, and three free variables. -/
def exK : Expr := .lam (.lit 0) (.lam (.lit 0) (.bvar 1))
def exI : Expr := .lam (.lit 0) (.bvar 0)

/-- `(λ x y. x) a b` reduces to `a`; instantiating in application order gives `b`. -/
theorem betaStepFwd_refuted :
    betaStep exK [.fvar 2, .fvar 1] = .fvar 1 ∧ betaStepFwd exK [.fvar 2, .fvar 1] = .fvar 2 :=
  ⟨rfl, rfl⟩

/-- `(λ x. x) a b c` reduces to `a b c`; `mk_app` on the reversed buffer gives `a c b`. -/
theorem betaStepApp_refuted :
    betaStep exI [.fvar 3, .fvar 2, .fvar 1] = .app (.app (.fvar 1) (.fvar 2)) (.fvar 3) ∧
    betaStepApp exI [.fvar 3, .fvar 2, .fvar 1] = .app (.app (.fvar 1) (.fvar 3)) (.fvar 2) :=
  ⟨rfl, rfl⟩

/-- `mk_rev_app f 2 [a, b]` is `f b a`. -/
theorem mkRevApp_example : mkRevApp (.fvar 0) 2 [.fvar 1, .fvar 2] = .app (.app (.fvar 0) (.fvar 2)) (.fvar 1) :=
  rfl

/-- `instantiate` with `<` misses bound variable `s`. -/
theorem instStrict_refuted :
    instantiate (.bvar 0) 0 [.fvar 1] = .fvar 1 ∧ replaceOff (instCbStrict 0 [.fvar 1]) (.bvar 0) 0 = .bvar 0 :=
  ⟨rfl, rfl⟩

/-- Under one binder, `[x := #0]` turns `λ. #1` into `λ. #1`; lifting by one more gives `λ. #2`. -/
theorem instLift1_refuted :
    instantiate (.lam (.lit 0) (.bvar 1)) 0 [.bvar 0] = .lam (.lit 0) (.bvar 1) ∧
    replaceOff (instCbLift1 0 [.bvar 0]) (.lam (.lit 0) (.bvar 1)) 0 = .lam (.lit 0) (.bvar 2) :=
  ⟨rfl, rfl⟩

/-- `instantiate_rev #0 [a, b]` is `b`; reading `vs[n - j]` falls off the list. -/
theorem instRevOff_refuted :
    instantiateRev (.bvar 0) [.fvar 1, .fvar 2] = .fvar 2 ∧
    replaceOff (instRevCbOff [.fvar 1, .fvar 2]) (.bvar 0) 0 = .bvar 0 :=
  ⟨rfl, rfl⟩

/-- `instantiate` and `instantiate_rev` differ: `#0` takes the first and the last element. -/
theorem instantiate_vs_rev :
    instantiate (.bvar 0) 0 [.fvar 1, .fvar 2] = .fvar 1 ∧ instantiateRev (.bvar 0) [.fvar 1, .fvar 2] = .fvar 2 :=
  ⟨rfl, rfl⟩

/-- `lift_loose_bvars #0 0 1` is `#1`; with `<` it is `#0`. -/
theorem liftStrict_refuted :
    lift (.bvar 0) 0 1 = .bvar 1 ∧ replaceOff (liftCbStrict 0 1) (.bvar 0) 0 = .bvar 0 :=
  ⟨rfl, rfl⟩

/-- With a repeated free variable, `abstract` binds the last occurrence; scanning from the front
binds the first. Both round trips hold here, so the choice is invisible to `instantiateRev_abstract`
and visible to the bound term. -/
theorem abstractFwd_refuted :
    abstract (.fvar 5) [5, 5] = .bvar 0 ∧ replaceOff (abstractCbFwd [5, 5]) (.fvar 5) 0 = .bvar 1 :=
  ⟨rfl, rfl⟩

/-- `lower_loose_bvars` without its precondition `d ≤ s` is not the renaming `lowerRen`: under a
binder it lowers a variable the renaming keeps. The exported `lean_expr_lower_loose_bvars`
returns its argument when `s < d`. -/
theorem lower_needs_precondition :
    lower (.lam (.lit 0) (.bvar 1)) 0 1 = .lam (.lit 0) (.bvar 0) ∧
    rename (lowerRen 0 1) (.lam (.lit 0) (.bvar 1)) = .lam (.lit 0) (.bvar 1) :=
  ⟨rfl, rfl⟩

/-- `cheap_beta_reduce` takes both branches and also declines: a closed body, a bound-variable
body, and a body that is neither. -/
theorem cheapBeta_examples :
    cheapBeta (.app (.lam (.lit 0) (.lit 7)) (.fvar 1)) = .lit 7 ∧
    cheapBeta (.app (.app exK (.fvar 1)) (.fvar 2)) = .fvar 1 ∧
    cheapBeta (.app (.lam (.lit 0) (.app (.bvar 0) (.bvar 0))) (.fvar 1)) =
      .app (.lam (.lit 0) (.app (.bvar 0) (.bvar 0))) (.fvar 1) :=
  ⟨rfl, rfl, rfl⟩

end Formalization.Kernel.DeBruijn
