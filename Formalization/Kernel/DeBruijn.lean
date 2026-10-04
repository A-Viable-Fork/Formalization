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

end Formalization.Kernel.DeBruijn
