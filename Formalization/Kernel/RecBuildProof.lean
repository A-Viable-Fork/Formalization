/-
The recursor construction of inductive.cpp produces the textbook eliminator: proofs about the
mirror and the specification of Formalization/Kernel/RecBuild.lean.

What is proved.
* Main theorem (`build_encode`): for a well-formed declaration in telescope form (`WF`: at least
  one type, distinct type names that are not annotation names, every piece well scoped and free of
  free variables, constructor results with as many indices as their type and no block type in
  them, enough fuel), with `whnf` returning its argument, and from any local context and name
  generator, `build C D.encode s = some (spec C D)`: the names, universe parameters, types, `all`,
  counts, rules (constructor, number of fields, right-hand side), K and unsafe flags of every
  recursor are the specification's. This covers mutual blocks, indexed families, reflexive fields
  (`(y : A) → I …`, the hypothesis `Π ys, motive_k is (u ys)`), dependent fields and indices, and
  annotated binder types.
* The steps, each against de Bruijn data: `close` (`local_ctx::mk_binding` over declarations opened
  over `ctx ++ xs` gives the telescope opened over `ctx`), `abstract_op`, `op_sh` (a term shifted
  past a block, opened over a context containing the block, is the term opened without it),
  `cta_op`; `validAt_op`, `findValid_op`, `getIIndices_op` (`is_valid_ind_app` and
  `get_I_indices` on an opened term decide the de Bruijn condition `validD`); `isRecArg_spec`
  (`is_rec_argument` answers `recShape`); the walks (`paramWalk_spec`, `typeWalk_params`,
  `typeWalk_indices`, `ctorWalk_params`, `ctorWalk_fields`, `ihWalk_spec`, `recArgLoop_spec`);
  `mkInfo_spec` (the motive), `ihHead_spec` and `ihTy_close` (an inductive hypothesis),
  `mkIHs_spec`, `mkMinor_spec`, `mkMinors_spec`, `mkMinorsAll_spec` (the minor premises),
  `ihVal_close`, `mkRecArgs_spec`, `mkRule_spec`, `mkRules_spec` (the rules), `close_header`,
  `recTy_close`, `declRecs_spec` (the recursors).
* Fit with recursor reduction (TB-K-RECREDUCE): the recursor type has `nparams + nmotives +
  nminors + nindices + 1` binders, the last the major premise `I_d params indices`
  (`recTy_binders`); every rule is a lambda over exactly the header and the constructor's fields
  and records that number of fields, constructor by constructor (`ruleRhs_binders`,
  `rules_shape`), which is the argument accounting `inductive_reduce_rec` applies it with.
* Gates (TB-K-INDELIM): the motive universe is zero exactly when the gate refuses large
  elimination, and otherwise a fresh parameter that leads the recursor's universe parameters
  (`specElim_gate`); every recursor's K flag is `init_K_target` (`spec_k`).
* Non-degeneracy, on `inductive N | zero | succ (n : N)` with the identity `whnf`: the declaration
  is well formed (`natD_wf`), the specification gives the hand-written `N.rec` type and `succ` rule
  (`natD_spec`), the mirror computes it (`natD_build`), and the three wrong constructions are
  refuted (`noIH_refuted`, `motiveIgnoresGate_refuted`, `reverseMinors_refuted`).

Scope. The `whnf` hypothesis covers declarations whose type, field and recursive-field telescopes
are already in weak head normal form at every step, which is how the elaborator sends them; the
kernel's own `whnf` on other declarations is exercised by tests/RecBuildDiff.lean. Nested
declarations are not covered: their recursors are restored from the auxiliary declaration's
(TB-K-NESTED). That the eliminator is sound (its rules preserve types, its motive universe is
consistent) is metatheory and the job of `check_recursors`, which the kernel runs after
`declare_recursors`; this file proves the construction builds the documented terms.

Crux record (CONTRACT.md). Hard step: the locally nameless bookkeeping. The C++ opens telescopes
with fresh free variables and closes them with `mk_pi` and `mk_lambda` in contexts of different
depths (a motive over the parameters, an inductive hypothesis over the parameters, the motives and
the fields, the recursor over everything), so each closed piece must come out as the de Bruijn
term shifted to its place. Disposition: proved, through two lemmas: `close`, from TB-K-DEBRUIJN's
`abstract_instantiateRev` and the substitution calculus, and `op_sh`, a pointwise computation on
`scons`. Second: freshness, that the names abstracted are distinct and absent from the context.
Disposition: proved from the name generator only advancing (`Ext`, `Fr`), with the exact
allocation of the first loop (`InfosOK`) for the recursor type, where indices and the major
premise are abstracted inside a context holding later motives. Third: that `is_rec_argument` on an
opened field agrees with the syntactic definition of a recursive field. Disposition: proved
(`findValid_op`), from the injectivity of opening on bound variables of a context without
repeated names.
-/
import Formalization.Kernel.RecBuild

namespace Formalization.Kernel.RecBuild

open Formalization.Kernel.Level (Level)
open Formalization.Kernel.Expr (Expr Name)
open Formalization.Kernel.Expr.Expr (getAppFn getAppArgs mkAppN anyConst anyFVar getAppFn_mkAppN getAppArgs_mkAppN mkAppN_append getAppFn_app)
open Formalization.Kernel.DeBruijn (instantiate instantiateRev abstract fvars nth rename liftRen lams
  subst up upN scons instSubst range hasFVar instantiateRev_eq instSubst_zero subst_congr subst_bvar
  subst_rename subst_subst rename_subst scons_lt scons_ge scons_append upN_add upN_lt len_append
  len_reverse len_map reverse_append' nth_append_left nth_append_right nth_reverse nth_map
  abstract_instantiateRev subst_congr_loose looseIn_range range_subst_le range_rename_le upRen
  rename_rename rename_congr)
open Formalization.Kernel.Infer (Decl LCtx find mkBinding mkBindingLoop)
open Formalization.Kernel.ExprData (LooseIn ofExpr)
open Formalization.Kernel.Whnf (eqE)

/-! ## Opening with free variables -/

/-- `σ ctx`: the substitution `instantiate_rev(·, ctx)` performs: bound variable `j` becomes the
`j`-th free variable of `ctx` from the end, the ones beyond drop by `|ctx|`. -/
def sig (ctx : List Nat) : Nat → Expr := scons (fvars ctx).reverse .bvar

/-- A term opened over the free variables `ctx` (`instantiate_rev(e, ctx)`). -/
def op (ctx : List Nat) (e : Expr) : Expr := instantiateRev e (fvars ctx)

theorem op_eq (ctx : List Nat) (e : Expr) : op ctx e = subst (sig ctx) e := by
  rw [op, instantiateRev_eq]; exact subst_congr e (instSubst_zero _)

theorem fvars_append (a b : List Nat) : fvars (a ++ b) = fvars a ++ fvars b := List.map_append

theorem len_fvars (a : List Nat) : (fvars a).length = a.length := len_map _ _

theorem sig_append (a b : List Nat) : sig (a ++ b) = scons (fvars b).reverse (sig a) := by
  funext i; rw [sig, fvars_append, reverse_append', scons_append]; rfl

theorem scons_add : ∀ (l : List Expr) (σ : Nat → Expr) (j : Nat), scons l σ (l.length + j) = σ j
  | [], _, j => by rw [List.length_nil, Nat.zero_add]; rfl
  | _ :: l, σ, j => by
      rw [List.length_cons, Nat.add_right_comm]
      exact scons_add l σ j

theorem sig_nil (i : Nat) : sig [] i = .bvar i := rfl

theorem op_nil (e : Expr) : op [] e = e := by
  rw [op_eq, subst_congr e sig_nil, subst_bvar]

theorem op_app (ctx : List Nat) (f a : Expr) : op ctx (.app f a) = .app (op ctx f) (op ctx a) := by
  simp only [op_eq, subst]

theorem op_const (ctx : List Nat) (n : Name) (ls : List Level) : op ctx (.const n ls) = .const n ls := by
  simp only [op_eq, subst]

theorem op_sort (ctx : List Nat) (l : Level) : op ctx (.sort l) = .sort l := by
  simp only [op_eq, subst]

theorem op_mkAppN (ctx : List Nat) : ∀ (f : Expr) (as : List Expr),
    op ctx (mkAppN f as) = mkAppN (op ctx f) (as.map (op ctx))
  | f, [] => rfl
  | f, a :: as => by
      simp only [mkAppN, List.map_cons]
      rw [op_mkAppN ctx (.app f a) as, op_app]

theorem op_pi (ctx : List Nat) (t b : Expr) :
    op ctx (.pi t b) = .pi (op ctx t) (subst (up (sig ctx)) b) := by
  simp only [op_eq, subst]

theorem sig_eq (ctx : List Nat) (i : Nat) : sig ctx i = instSubst 0 (fvars ctx).reverse i :=
  (instSubst_zero _ _).symm

/-- `instantiate(binding_body(t), x)` after opening over `ctx`: opening over `ctx ++ [x]`. -/
theorem open1_op (ctx : List Nat) (b : Expr) (x : Nat) :
    open1 (subst (up (sig ctx)) b) x = op (ctx ++ [x]) b := by
  have h := Formalization.Kernel.Infer.instantiate_up b (.fvar x) (fvars ctx)
  rw [open1, show subst (up (sig ctx)) b = subst (up (instSubst 0 (fvars ctx).reverse)) b from
    subst_congr b (fun i => by cases i <;> simp only [up, sig_eq]), h, op, fvars_append]; rfl

/-! ### References -/

theorem nth_fvars : ∀ (l : List Nat) (i : Nat), i < l.length → nth (.bvar 0) (fvars l) i = .fvar (nth 0 l i)
  | [], _, h => absurd h (Nat.not_lt_zero _)
  | _ :: _, 0, _ => rfl
  | _ :: l, i + 1, h => nth_fvars l i (Nat.lt_of_succ_lt_succ h)

theorem sub_sub_self' {n i : Nat} (h : i < n) : n - 1 - (n - 1 - i) = i :=
  Nat.sub_sub_self (Nat.le_sub_one_of_lt h)

/-- A reference to the `i`-th variable of a block `A`, with `post` after it. -/
theorem op_ref (pre A post : List Nat) {i k : Nat} (hi : i < A.length)
    (hk : k = post.length + (A.length - 1 - i)) :
    op (pre ++ A ++ post) (.bvar k) = .fvar (nth 0 A i) := by
  rw [op_eq]
  show sig (pre ++ A ++ post) k = _
  rw [sig_append, hk, ← len_fvars post, ← len_reverse (fvars post), scons_add, sig_append]
  have hj : A.length - 1 - i < (fvars A).reverse.length := by
    rw [len_reverse, len_fvars]; exact Formalization.Kernel.DeBruijn.sub_one_sub_lt hi
  rw [scons_lt _ _ _ hj, nth_reverse _ _ _ (by rw [len_fvars]; exact Formalization.Kernel.DeBruijn.sub_one_sub_lt hi),
    len_fvars, sub_sub_self' hi, nth_fvars A i hi]

theorem bvars_length (k : Nat) : ∀ a, (bvars k a).length = a
  | 0 => rfl
  | a + 1 => congrArg (· + 1) (bvars_length k a)

/-- The references to a block are its free variables. -/
theorem op_bvars (post : List Nat) : ∀ (pre A : List Nat) {k a : Nat}, a = A.length → k = post.length →
    (bvars k a).map (op (pre ++ A ++ post)) = fvars A
  | _, [], _, _, ha, _ => by subst ha; rfl
  | pre, x :: A, k, a, ha, hk => by
      subst ha
      show op (pre ++ (x :: A) ++ post) (.bvar (k + A.length)) :: (bvars k A.length).map _ = .fvar x :: fvars A
      have h1 : op (pre ++ (x :: A) ++ post) (.bvar (k + A.length)) = .fvar x := by
        rw [op_ref pre (x :: A) post (i := 0) (Nat.zero_lt_succ _)
          (by rw [hk, List.length_cons, Nat.add_sub_cancel, Nat.sub_zero])]; rfl
      have h2 : pre ++ (x :: A) ++ post = (pre ++ [x]) ++ A ++ post := by simp
      rw [h1, h2, op_bvars post (pre ++ [x]) A rfl hk]

/-! ### Shifts -/

theorem liftRen_lt {s d i : Nat} (h : i < s) : liftRen s d i = i := by
  unfold liftRen; rw [ite_eq_left h]

theorem liftRen_ge {s d i : Nat} (h : s ≤ i) : liftRen s d i = i + d := by
  unfold liftRen; rw [ite_eq_right (Nat.not_lt_of_le h)]

/-- Opening a term shifted past a block `B` over a context that has `B` there is opening the
term over the context without `B`. -/
theorem op_sh (A B Cc : List Nat) (e : Expr) {s d : Nat} (hs : s = Cc.length) (hd : d = B.length) :
    op (A ++ B ++ Cc) (sh s d e) = op (A ++ Cc) e := by
  rw [op_eq, op_eq, sh, subst_rename]
  refine subst_congr e (fun i => ?_)
  rw [sig_append, sig_append, sig_append]
  by_cases hi : i < s
  · rw [liftRen_lt hi]
    have h' : i < (fvars Cc).reverse.length := by rw [len_reverse, len_fvars, ← hs]; exact hi
    rw [scons_lt _ _ _ h', scons_lt _ _ _ h']
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt hi)
    rw [liftRen_ge (Nat.le_add_right _ _), Nat.add_assoc, hs, hd,
      ← len_fvars Cc, ← len_reverse (fvars Cc), scons_add, scons_add, ← len_fvars B,
      ← len_reverse (fvars B), Nat.add_comm, scons_add]

theorem op_sh0 (A B : List Nat) (e : Expr) {d : Nat} (hd : d = B.length) :
    op (A ++ B) (sh 0 d e) = op A e := by
  have := op_sh A B [] e (s := 0) (d := d) rfl hd
  simpa using this

/-! ### Annotations -/

/-- A substitution whose values are variables. -/
def VarSubst (σ : Nat → Expr) : Prop := ∀ i, (∃ j, σ i = .bvar j) ∨ ∃ x, σ i = .fvar x

theorem cta_var {e : Expr} (h : (∃ j, e = .bvar j) ∨ ∃ x, e = .fvar x) : cta e = e := by
  rcases h with ⟨j, rfl⟩ | ⟨x, rfl⟩ <;> rfl

theorem cta_app_var {e a : Expr} (h : (∃ j, e = .bvar j) ∨ ∃ x, e = .fvar x) :
    cta (.app e a) = .app e a := by
  rcases h with ⟨j, rfl⟩ | ⟨x, rfl⟩ <;> rfl

theorem cta_app_app_var {e a b : Expr} (h : (∃ j, e = .bvar j) ∨ ∃ x, e = .fvar x) :
    cta (.app (.app e a) b) = .app (.app e a) b := by
  rcases h with ⟨j, rfl⟩ | ⟨x, rfl⟩ <;> rfl

/-- `consume_type_annotations` commutes with substituting variables. -/
theorem cta_subst {σ : Nat → Expr} (hσ : VarSubst σ) : ∀ e, cta (subst σ e) = subst σ (cta e)
  | .app (.app (.const n ls) a) b => by
      show cta (.app (.app (.const n ls) (subst σ a)) (subst σ b)) = _
      unfold cta
      split
      · exact cta_subst hσ a
      · rfl
  | .app (.app (.bvar i) a) b => by
      show cta (.app (.app (σ i) _) _) = subst σ (.app (.app (.bvar i) a) b)
      rw [cta_app_app_var (hσ i)]; rfl
  | .app (.app (.fvar _) _) _ | .app (.app (.sort _) _) _ | .app (.app (.app _ _) _) _
  | .app (.app (.lam _ _) _) _ | .app (.app (.pi _ _) _) _ | .app (.app (.letE _ _ _) _) _
  | .app (.app (.lit _) _) _ | .app (.app (.mdata _) _) _ | .app (.app (.proj _ _ _) _) _ => rfl
  | .app (.const n ls) a => by
      show cta (.app (.const n ls) (subst σ a)) = _
      unfold cta
      split
      · exact cta_subst hσ a
      · rfl
  | .app (.bvar i) a => by
      show cta (.app (σ i) _) = subst σ (.app (.bvar i) a)
      rw [cta_app_var (hσ i)]; rfl
  | .app (.fvar _) _ | .app (.sort _) _ | .app (.lam _ _) _ | .app (.pi _ _) _
  | .app (.letE _ _ _) _ | .app (.lit _) _ | .app (.mdata _) _ | .app (.proj _ _ _) _ => rfl
  | .bvar i => by show cta (σ i) = σ i; exact cta_var (hσ i)
  | .fvar _ | .sort _ | .const _ _ | .lam _ _ | .pi _ _ | .letE _ _ _ | .lit _ | .mdata _
  | .proj _ _ _ => rfl

theorem sig_var (ctx : List Nat) : VarSubst (sig ctx) := by
  intro i
  by_cases h : i < (fvars ctx).reverse.length
  · right
    rw [sig, scons_lt _ _ _ h]
    rw [len_reverse, len_fvars] at h
    rw [nth_reverse _ _ _ (by rw [len_fvars]; exact h), len_fvars,
      nth_fvars _ _ (Formalization.Kernel.DeBruijn.sub_one_sub_lt h)]
    exact ⟨_, rfl⟩
  · left
    rw [sig, scons_ge _ _ _ (Nat.le_of_not_lt h)]
    exact ⟨_, rfl⟩

theorem cta_op (ctx : List Nat) (e : Expr) : cta (op ctx e) = op ctx (cta e) := by
  rw [op_eq, op_eq]; exact cta_subst (sig_var ctx) e

/-! ### Free variables and ranges -/

/-- A well-scoped term without free variables: at most `R` loose bound variables. -/
def Good (R : Nat) (e : Expr) : Prop := range e ≤ R ∧ hasFVar e = false

theorem anyFVar_mono {p : Nat → Bool} : ∀ {e : Expr}, hasFVar e = false → anyFVar p e = false := by
  intro e
  induction e with
  | fvar x => intro h; simp [hasFVar, anyFVar] at h
  | bvar | sort | const | lit => intro _; rfl
  | app f a ihf iha =>
      intro h; simp only [hasFVar, anyFVar, Bool.or_eq_false_iff] at h ⊢
      exact ⟨ihf h.1, iha h.2⟩
  | lam t b iht ihb | pi t b iht ihb =>
      intro h; simp only [hasFVar, anyFVar, Bool.or_eq_false_iff] at h ⊢
      exact ⟨iht h.1, ihb h.2⟩
  | letE t v b iht ihv ihb =>
      intro h; simp only [hasFVar, anyFVar, Bool.or_eq_false_iff] at h ⊢
      exact ⟨⟨iht h.1.1, ihv h.1.2⟩, ihb h.2⟩
  | mdata e ih | proj _ _ e ih => intro h; simp only [hasFVar, anyFVar] at h ⊢; exact ih h

theorem anyFVar_rename (p : Nat → Bool) : ∀ (e : Expr) (ρ : Nat → Nat), anyFVar p (rename ρ e) = anyFVar p e := by
  intro e
  induction e with
  | bvar | fvar | sort | const | lit => intro _; rfl
  | app f a ihf iha => intro ρ; simp only [rename, anyFVar, ihf, iha]
  | lam t b iht ihb | pi t b iht ihb => intro ρ; simp only [rename, anyFVar, iht, ihb]
  | letE t v b iht ihv ihb => intro ρ; simp only [rename, anyFVar, iht, ihv, ihb]
  | mdata e ih | proj _ _ e ih => intro ρ; simp only [rename, anyFVar, ih]

theorem anyFVar_subst {p : Nat → Bool} : ∀ (e : Expr) {σ : Nat → Expr}, (∀ i, anyFVar p (σ i) = false) →
    anyFVar p e = false → anyFVar p (subst σ e) = false := by
  intro e
  induction e with
  | bvar i => intro σ hσ _; exact hσ i
  | fvar | sort | const | lit => intro _ _ h; exact h
  | app f a ihf iha =>
      intro σ hσ h; simp only [subst, anyFVar, Bool.or_eq_false_iff] at h ⊢
      exact ⟨ihf hσ h.1, iha hσ h.2⟩
  | lam t b iht ihb | pi t b iht ihb =>
      intro σ hσ h; simp only [subst, anyFVar, Bool.or_eq_false_iff] at h ⊢
      refine ⟨iht hσ h.1, ihb (fun i => ?_) h.2⟩
      cases i with
      | zero => rfl
      | succ i => show anyFVar p (rename Nat.succ (σ i)) = false; rw [anyFVar_rename]; exact hσ i
  | letE t v b iht ihv ihb =>
      intro σ hσ h; simp only [subst, anyFVar, Bool.or_eq_false_iff] at h ⊢
      refine ⟨⟨iht hσ h.1.1, ihv hσ h.1.2⟩, ihb (fun i => ?_) h.2⟩
      cases i with
      | zero => rfl
      | succ i => show anyFVar p (rename Nat.succ (σ i)) = false; rw [anyFVar_rename]; exact hσ i
  | mdata e ih | proj _ _ e ih => intro σ hσ h; simp only [subst, anyFVar] at h ⊢; exact ih hσ h

theorem sig_lt {ctx : List Nat} {j : Nat} (h : j < ctx.length) : sig ctx j = .fvar (nth 0 ctx (ctx.length - 1 - j)) := by
  have h' : j < (fvars ctx).reverse.length := by rw [len_reverse, len_fvars]; exact h
  rw [sig, scons_lt _ _ _ h', nth_reverse _ _ _ (by rw [len_fvars]; exact h), len_fvars,
    nth_fvars _ _ (Formalization.Kernel.DeBruijn.sub_one_sub_lt h)]

theorem sig_ge {ctx : List Nat} {j : Nat} (h : ctx.length ≤ j) : sig ctx j = .bvar (j - ctx.length) := by
  rw [sig, scons_ge _ _ _ (by rw [len_reverse, len_fvars]; exact h), len_reverse, len_fvars]

theorem mem_nth' : ∀ (l : List Nat) (i : Nat), i < l.length → nth 0 l i ∈ l
  | [], _, h => absurd h (Nat.not_lt_zero _)
  | _ :: _, 0, _ => .head _
  | _ :: l, i + 1, h => .tail _ (mem_nth' l i (Nat.lt_of_succ_lt_succ h))

theorem sig_noFVar {ctx : List Nat} {x : Nat} (hx : x ∉ ctx) (i : Nat) :
    anyFVar (· == x) (sig ctx i) = false := by
  by_cases h : i < ctx.length
  · rw [sig_lt h]
    simp only [anyFVar, beq_eq_false_iff_ne]
    intro he
    exact hx (he ▸ mem_nth' ctx _ (Formalization.Kernel.DeBruijn.sub_one_sub_lt h))
  · rw [sig_ge (Nat.le_of_not_lt h)]; rfl

theorem upN_noFVar {p : Nat → Bool} {σ : Nat → Expr} (hσ : ∀ i, anyFVar p (σ i) = false) :
    ∀ k i, anyFVar p (upN k σ i) = false
  | 0, i => hσ i
  | k + 1, 0 => rfl
  | k + 1, i + 1 => by
      show anyFVar p (rename Nat.succ (upN k σ i)) = false
      rw [anyFVar_rename]; exact upN_noFVar hσ k i

/-- Opening over `ctx ++ xs` is opening the `ctx` part under `|xs|` binders, then `xs`. -/
theorem op_split (ctx xs : List Nat) (e : Expr) (hr : range e ≤ ctx.length + xs.length) :
    op (ctx ++ xs) e = op xs (subst (upN xs.length (sig ctx)) e) := by
  rw [op_eq, op_eq, subst_subst]
  refine subst_congr_loose e (fun i hi => ?_)
  have hi' : i < ctx.length + xs.length := Nat.lt_of_lt_of_le (looseIn_range hi) hr
  rw [sig_append]
  by_cases hx : i < xs.length
  · rw [upN_lt _ _ _ hx]
    have h : i < (fvars xs).reverse.length := by rw [len_reverse, len_fvars]; exact hx
    show _ = sig xs i
    rw [scons_lt _ _ _ h]; exact (scons_lt _ _ _ h).symm
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt hx)
    have hj : j < ctx.length := by
      have h2 : xs.length + j < xs.length + ctx.length := by rw [Nat.add_comm xs.length ctx.length]; exact hi'
      exact Nat.lt_of_add_lt_add_left h2
    rw [upN_add, sig_lt hj, ← len_fvars xs, ← len_reverse (fvars xs), scons_add, sig_lt hj]
    rfl

theorem range_upN_sig (ctx xs : List Nat) (e : Expr) (hr : range e ≤ ctx.length + xs.length) :
    range (subst (upN xs.length (sig ctx)) e) ≤ xs.length := by
  refine range_subst_le e _ _ (fun i hi => ?_)
  have hi' : i < ctx.length + xs.length := Nat.lt_of_lt_of_le (looseIn_range hi) hr
  by_cases hx : i < xs.length
  · rw [upN_lt _ _ _ hx]; exact hx
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt hx)
    have hj : j < ctx.length := by
      have h2 : xs.length + j < xs.length + ctx.length := by rw [Nat.add_comm xs.length ctx.length]; exact hi'
      exact Nat.lt_of_add_lt_add_left h2
    rw [upN_add, sig_lt hj]; exact Nat.zero_le _

/-- Abstracting the variables just opened gives the term with the outer context still open. -/
theorem abstract_op (ctx xs : List Nat) (e : Expr) (hnd : xs.Nodup) (hdis : ∀ x ∈ xs, x ∉ ctx)
    (he : Good (ctx.length + xs.length) e) :
    abstract (op (ctx ++ xs) e) xs = subst (upN xs.length (sig ctx)) e := by
  rw [op_split ctx xs e he.1, op]
  exact abstract_instantiateRev _ xs hnd
    (fun x hx => anyFVar_subst e (upN_noFVar (sig_noFVar (hdis x hx)) _) (anyFVar_mono he.2))
    (range_upN_sig ctx xs e he.1)

/-! ### Closing a telescope (`local_ctx::mk_binding`) -/

/-- A Pi or a lambda. -/
def bnd (isLam : Bool) (t r : Expr) : Expr := if isLam then .lam t r else .pi t r

def binds (isLam : Bool) : List Expr → Expr → Expr
  | [], b => b
  | t :: ts, b => bnd isLam t (binds isLam ts b)

theorem binds_false : ∀ (ts : List Expr) (b : Expr), binds false ts b = pis ts b
  | [], _ => rfl
  | t :: ts, b => congrArg (Expr.pi t) (binds_false ts b)

theorem binds_true : ∀ (ts : List Expr) (b : Expr), binds true ts b = lams ts b
  | [], _ => rfl
  | t :: ts, b => congrArg (Expr.lam t) (binds_true ts b)

theorem binds_append (isLam : Bool) : ∀ (l l' : List Expr) (b : Expr),
    binds isLam (l ++ l') b = binds isLam l (binds isLam l' b)
  | [], _, _ => rfl
  | t :: l, l', b => congrArg (bnd isLam t) (binds_append isLam l l' b)

theorem subst_bnd (isLam : Bool) (σ : Nat → Expr) (t r : Expr) :
    subst σ (bnd isLam t r) = bnd isLam (subst σ t) (subst (up σ) r) := by
  cases isLam <;> rfl

theorem subst_binds (isLam : Bool) (σ : Nat → Expr) : ∀ (ts : List Expr) (b : Expr) (k : Nat),
    subst (upN k σ) (binds isLam ts b) =
      binds isLam (mapFrom (fun q t => subst (upN q σ) t) k ts) (subst (upN (k + ts.length) σ) b)
  | [], b, k => rfl
  | t :: ts, b, k => by
      rw [binds, subst_bnd, show up (upN k σ) = upN (k + 1) σ from rfl, subst_binds isLam σ ts b (k + 1)]
      simp only [mapFrom, binds, List.length_cons, Nat.add_assoc, Nat.add_comm 1]

/-- `x` is declared, below the name generator, with type `T` and no value. -/
def Has (s : St) (x : Nat) (T : Expr) : Prop := x < s.next ∧ find s.lctx x = some ⟨x, T, none⟩

/-- Nested telescope declarations: `x` has type `U` opened over `ctx`, the next over `ctx ++ [x]`. -/
def Tel (s : St) : List Nat → List Nat → List Expr → Prop
  | _, [], [] => True
  | ctx, x :: xs, U :: Us => Has s x (op ctx U) ∧ Tel s (ctx ++ [x]) xs Us
  | _, _, _ => False

def GoodTel : Nat → List Expr → Prop
  | _, [] => True
  | R, U :: Us => Good R U ∧ GoodTel (R + 1) Us

theorem takeE_nth_succ : ∀ (l : List Expr) (i : Nat), i < l.length →
    l.take (i + 1) = l.take i ++ [nth (.bvar 0) l i]
  | [], _, h => absurd h (Nat.not_lt_zero _)
  | _ :: _, 0, _ => rfl
  | a :: l, i + 1, h => by
      show a :: l.take (i + 1) = a :: (l.take i ++ [nth (.bvar 0) l i])
      rw [takeE_nth_succ l i (Nat.lt_of_succ_lt_succ h)]

theorem len_take {α : Type} : ∀ (l : List α) (i : Nat), i ≤ l.length → (l.take i).length = i
  | _, 0, _ => rfl
  | [], _ + 1, h => absurd h (Nat.not_succ_le_zero _)
  | _ :: l, i + 1, h => congrArg (· + 1) (len_take l i (Nat.le_of_succ_le_succ h))

theorem take_all {α : Type} : ∀ (l : List α), l.take l.length = l
  | [] => rfl
  | a :: l => congrArg (a :: ·) (take_all l)

/-- The indexed form of `Tel`. -/
theorem tel_nth : ∀ {s : St} {ctx xs : List Nat} {Us : List Expr}, Tel s ctx xs Us →
    xs.length = Us.length ∧ ∀ q, q < xs.length →
      Has s (nth 0 xs q) (op (ctx ++ xs.take q) (nth (.bvar 0) Us q))
  | _, _, [], [], _ => ⟨rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | _, _, [], _ :: _, h => h.elim
  | _, _, _ :: _, [], h => h.elim
  | s, ctx, x :: xs, U :: Us, h => by
      obtain ⟨h1, h2⟩ := tel_nth h.2
      refine ⟨congrArg (· + 1) h1, fun q hq => ?_⟩
      cases q with
      | zero => show Has s x (op (ctx ++ []) U); rw [List.append_nil]; exact h.1
      | succ q =>
        have := h2 q (Nat.lt_of_succ_lt_succ hq)
        show Has s (nth 0 xs q) (op (ctx ++ (x :: xs.take q)) (nth (.bvar 0) Us q))
        rw [List.append_assoc] at this; exact this

theorem goodTel_nth : ∀ {R : Nat} {Us : List Expr}, GoodTel R Us → ∀ q, q < Us.length →
    Good (R + q) (nth (.bvar 0) Us q)
  | _, [], _, _, h => absurd h (Nat.not_lt_zero _)
  | _, _ :: _, h, 0, _ => h.1
  | R, _ :: Us, h, q + 1, hq => by
      have := goodTel_nth h.2 q (Nat.lt_of_succ_lt_succ hq)
      rwa [Nat.add_right_comm, Nat.add_assoc] at this

theorem nth_mapFrom (g : Nat → Expr → Expr) : ∀ (l : List Expr) (k i : Nat), i < l.length →
    nth (.bvar 0) (mapFrom g k l) i = g (k + i) (nth (.bvar 0) l i)
  | [], _, _, h => absurd h (Nat.not_lt_zero _)
  | _ :: _, k, 0, _ => rfl
  | _ :: l, k, i + 1, h => by
      show nth (.bvar 0) (mapFrom g (k + 1) l) i = _
      rw [nth_mapFrom g l (k + 1) i (Nat.lt_of_succ_lt_succ h), Nat.add_right_comm, Nat.add_assoc]
      rfl

theorem len_mapFrom (g : Nat → Expr → Expr) : ∀ (l : List Expr) (k : Nat), (mapFrom g k l).length = l.length
  | [], _ => rfl
  | _ :: l, k => congrArg (· + 1) (len_mapFrom g l (k + 1))

theorem nodup_take : ∀ {l : List Nat} (i : Nat), l.Nodup → (l.take i).Nodup
  | [], i, _ => by cases i <;> exact List.nodup_nil
  | _ :: _, 0, _ => List.nodup_nil
  | a :: l, i + 1, h => by
      rw [List.nodup_cons] at h
      show (a :: l.take i).Nodup
      rw [List.nodup_cons]
      exact ⟨fun hm => h.1 (List.mem_of_mem_take hm), nodup_take i h.2⟩

/-- `mk_binding` over a telescope of declarations opened over `ctx ++ xs` gives the telescope
opened over `ctx`. -/
theorem close (isLam : Bool) (s : St) (ctx xs : List Nat) (Us : List Expr) (b : Expr)
    (ht : Tel s ctx xs Us) (hnd : xs.Nodup) (hdis : ∀ x ∈ xs, x ∉ ctx)
    (hU : GoodTel ctx.length Us) (hb : Good (ctx.length + xs.length) b) :
    mkBinding isLam false s.lctx xs (op (ctx ++ xs) b) = op ctx (binds isLam Us b) := by
  obtain ⟨hlen, hhas⟩ := tel_nth ht
  have hloop : ∀ i, i ≤ xs.length → ∀ r,
      mkBindingLoop isLam false s.lctx xs i r =
        binds isLam ((mapFrom (fun q t => subst (upN q (sig ctx)) t) 0 Us).take i) r := by
    intro i
    induction i with
    | zero => intro _ r; rfl
    | succ i ih =>
      intro hi r
      have hi' : i < xs.length := Nat.lt_of_succ_le hi
      have hU' : i < Us.length := hlen ▸ hi'
      have hf := (hhas i hi').2
      have hab : abstract (op (ctx ++ xs.take i) (nth (.bvar 0) Us i)) (xs.take i) =
          subst (upN i (sig ctx)) (nth (.bvar 0) Us i) := by
        have h := abstract_op ctx (xs.take i) (nth (.bvar 0) Us i) (nodup_take i hnd)
          (fun x hx => hdis x (List.mem_of_mem_take hx))
          (by rw [len_take _ _ (Nat.le_of_lt hi')]; exact goodTel_nth hU i hU')
        rwa [len_take _ _ (Nat.le_of_lt hi')] at h
      rw [mkBindingLoop, hf]
      simp only
      rw [hab, ih (Nat.le_of_lt hi'), takeE_nth_succ _ i (by rw [len_mapFrom]; exact hU'),
        binds_append, nth_mapFrom _ _ _ _ hU', Nat.zero_add]
      cases isLam <;> rfl
  rw [mkBinding, abstract_op ctx xs b hnd hdis hb, hloop _ (Nat.le_refl _), op_eq,
    show subst (sig ctx) (binds isLam Us b) = subst (upN 0 (sig ctx)) (binds isLam Us b) from rfl,
    subst_binds, Nat.zero_add, ← hlen, hlen, ← len_mapFrom (fun q t => subst (upN q (sig ctx)) t) Us 0,
    take_all, len_mapFrom]

/-! ## The state: the local context only grows, the name generator only advances -/

/-- `s'` extends `s`: the generator has not gone back and the old names answer as before. -/
def Ext (s s' : St) : Prop := s.next ≤ s'.next ∧ ∀ x, x < s.next → find s'.lctx x = find s.lctx x

theorem ext_refl (s : St) : Ext s s := ⟨Nat.le_refl _, fun _ _ => rfl⟩

theorem ext_trans {s s' s'' : St} (h : Ext s s') (h' : Ext s' s'') : Ext s s'' :=
  ⟨Nat.le_trans h.1 h'.1, fun x hx => (h'.2 x (Nat.lt_of_lt_of_le hx h.1)).trans (h.2 x hx)⟩

theorem mkLocal_fst (s : St) (t : Expr) : (mkLocal s t).1 = s.next := rfl

theorem mkLocal_next (s : St) (t : Expr) : (mkLocal s t).2.next = s.next + 1 := rfl

theorem ext_mkLocal (s : St) (t : Expr) : Ext s (mkLocal s t).2 := by
  refine ⟨Nat.le_succ _, fun x hx => ?_⟩
  show find (⟨s.next, cta t, none⟩ :: s.lctx) x = _
  simp only [find]
  rw [ite_eq_right (by simp only [beq_iff_eq]; exact Nat.ne_of_gt hx)]

theorem has_mkLocal (s : St) (t : Expr) : Has (mkLocal s t).2 s.next (cta t) := by
  refine ⟨Nat.lt_succ_self _, ?_⟩
  show find (⟨s.next, cta t, none⟩ :: s.lctx) s.next = _
  simp [find]

theorem Has.ext {s s' : St} {x : Nat} {T : Expr} (h : Has s x T) (he : Ext s s') : Has s' x T :=
  ⟨Nat.lt_of_lt_of_le h.1 he.1, (he.2 x h.1).trans h.2⟩

theorem Tel.ext : ∀ {s s' : St} {ctx xs : List Nat} {Us : List Expr}, Tel s ctx xs Us → Ext s s' → Tel s' ctx xs Us
  | _, _, _, [], [], _, _ => trivial
  | _, _, _, [], _ :: _, h, _ => h.elim
  | _, _, _, _ :: _, [], h, _ => h.elim
  | _, _, _, _ :: _, _ :: _, h, he => ⟨h.1.ext he, Tel.ext h.2 he⟩

/-- Fresh names: increasing, between `lo` and `hi`. -/
def Fr (lo hi : Nat) (xs : List Nat) : Prop := xs.Pairwise (· < ·) ∧ ∀ x ∈ xs, lo ≤ x ∧ x < hi

theorem Fr.nodup {lo hi : Nat} {xs : List Nat} (h : Fr lo hi xs) : xs.Nodup :=
  h.1.imp (fun h => Nat.ne_of_lt h)

theorem fr_nil (lo hi : Nat) : Fr lo hi [] := ⟨List.Pairwise.nil, fun _ h => absurd h List.not_mem_nil⟩

theorem Fr.mono {lo hi lo' hi' : Nat} {xs : List Nat} (h : Fr lo hi xs) (h1 : lo' ≤ lo) (h2 : hi ≤ hi') :
    Fr lo' hi' xs :=
  ⟨h.1, fun x hx => ⟨Nat.le_trans h1 (h.2 x hx).1, Nat.lt_of_lt_of_le (h.2 x hx).2 h2⟩⟩

theorem fr_cons {lo hi x : Nat} {xs : List Nat} (hx : lo = x) (hxh : x < hi) (h : Fr (x + 1) hi xs) :
    Fr lo hi (x :: xs) := by
  subst hx
  refine ⟨List.Pairwise.cons (fun y hy => Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (h.2 y hy).1) h.1, ?_⟩
  intro y hy
  cases hy with
  | head => exact ⟨Nat.le_refl _, hxh⟩
  | tail _ hy => exact ⟨Nat.le_of_lt (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (h.2 y hy).1), (h.2 y hy).2⟩

theorem fr_append {a b c : Nat} {xs ys : List Nat} (hab : a ≤ b) (hbc : b ≤ c) (h1 : Fr a b xs) (h2 : Fr b c ys) :
    Fr a c (xs ++ ys) := by
  refine ⟨List.pairwise_append.2 ⟨h1.1, h2.1, fun x hx y hy => Nat.lt_of_lt_of_le (h1.2 x hx).2 (h2.2 y hy).1⟩, ?_⟩
  intro x hx
  rcases List.mem_append.1 hx with hx | hx
  · exact ⟨(h1.2 x hx).1, Nat.lt_of_lt_of_le (h1.2 x hx).2 hbc⟩
  · exact ⟨Nat.le_trans hab (h2.2 x hx).1, (h2.2 x hx).2⟩

/-! ## The telescope walks, when `whnf` returns its argument -/

/-- Not a Pi at the top. -/
def NotPi (e : Expr) : Prop := ∀ t b, e ≠ .pi t b

theorem op_notPi (ctx : List Nat) : ∀ {e : Expr}, NotPi e → NotPi (op ctx e)
  | .bvar i, _ => by
      intro t b h
      rw [op_eq] at h
      rcases sig_var ctx i with ⟨j, hj⟩ | ⟨x, hx⟩
      · exact Expr.noConfusion (h.symm.trans (hj ▸ rfl : subst (sig ctx) (.bvar i) = .bvar j))
      · exact Expr.noConfusion (h.symm.trans (hx ▸ rfl : subst (sig ctx) (.bvar i) = .fvar x))
  | .pi t b, h => absurd rfl (h t b)
  | .fvar _, _ | .sort _, _ | .const _ _, _ | .lit _, _ => by
      intro t b h; rw [op_eq] at h; exact Expr.noConfusion h
  | .app _ _, _ | .lam _ _, _ | .letE _ _ _, _ | .mdata _, _ | .proj _ _ _, _ => by
      intro t b h; rw [op_eq] at h; exact Expr.noConfusion h

theorem op_pis (ctx : List Nat) (Y : Expr) (Ys : List Expr) (b : Expr) :
    op ctx (pis (Y :: Ys) b) = .pi (op ctx Y) (subst (up (sig ctx)) (pis Ys b)) := op_pi ctx Y _

theorem ihWalk_nonpi (C : Cfg) {t : Expr} (h : NotPi t) (f : Nat) (s : St) (acc : List Nat) :
    ihWalk C f s t acc = some ((acc, t), s) := by
  cases t with
  | pi d b => exact absurd rfl (h d b)
  | _ => cases f <;> rfl

/-- `ihWalk` (and the walk of `is_rec_argument`'s shape) on an opened telescope. -/
theorem ihWalk_spec (C : Cfg) (hW : ∀ Γ e, C.whnf Γ e = e) (b : Expr) (hb : NotPi b) :
    ∀ (Ys : List Expr) (ctx : List Nat) (f : Nat) (s : St) (acc : List Nat), Ys.length ≤ f →
    ∃ xs s', ihWalk C f s (op ctx (pis Ys b)) acc = some ((acc ++ xs, op (ctx ++ xs) b), s') ∧
      Ext s s' ∧ Tel s' ctx xs (Ys.map cta) ∧ Fr s.next s'.next xs ∧ xs.length = Ys.length ∧
      s'.next = s.next + xs.length
  | [], ctx, f, s, acc, _ =>
    ⟨[], s, by rw [show pis [] b = b from rfl, ihWalk_nonpi C (op_notPi ctx hb)]; simp, ext_refl s, trivial, fr_nil _ _, rfl, rfl⟩
  | Y :: Ys, ctx, f, s, acc, hf => by
    obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, (Nat.sub_add_cancel (Nat.le_trans (Nat.succ_le_succ (Nat.zero_le _)) hf)).symm⟩
    obtain ⟨xs, s', h1, h2, h3, h4, h5, h6⟩ := ihWalk_spec C hW b hb Ys (ctx ++ [s.next]) f (mkLocal s (op ctx Y)).2
      (acc ++ [s.next]) (Nat.le_of_succ_le_succ hf)
    refine ⟨s.next :: xs, s', ?_, ext_trans (ext_mkLocal _ _) h2, ⟨?_, h3⟩, ?_, congrArg (· + 1) h5, ?_⟩
    · rw [op_pis]
      simp only [ihWalk]
      rw [hW, open1_op, mkLocal_fst, h1]
      simp
    · have := has_mkLocal s (op ctx Y)
      rw [cta_op] at this
      exact this.ext h2
    · refine fr_cons rfl (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (h2.1)) ?_
      exact h4
    · rw [h6, mkLocal_next, List.length_cons, Nat.add_assoc, Nat.add_comm 1]

theorem pis_stripPis : ∀ e : Expr, pis (stripPis e).1 (stripPis e).2 = e
  | .pi d b => congrArg (Expr.pi d) (pis_stripPis b)
  | .bvar _ | .fvar _ | .sort _ | .const _ _ | .app _ _ | .lam _ _ | .letE _ _ _ | .lit _
  | .mdata _ | .proj _ _ _ => rfl

theorem stripPis_notPi : ∀ e : Expr, NotPi (stripPis e).2
  | .pi _ b => stripPis_notPi b
  | .bvar _ | .fvar _ | .sort _ | .const _ _ | .app _ _ | .lam _ _ | .letE _ _ _ | .lit _
  | .mdata _ | .proj _ _ _ => fun _ _ h => Expr.noConfusion h

theorem recArgLoop_nonpi (C : Cfg) (K : Fixed) {t : Expr} (h : NotPi t) (f : Nat) (s : St) :
    recArgLoop C K f s t = some (findValid K t K.inds 0, s) := by
  cases t with
  | pi d b => exact absurd rfl (h d b)
  | _ => cases f <;> rfl

/-- The walk of `is_rec_argument`: its answer is `findValid` on the opened end. -/
theorem recArgLoop_spec (C : Cfg) (K : Fixed) (hW : ∀ Γ e, C.whnf Γ e = e) (b : Expr) (hb : NotPi b) :
    ∀ (Ys : List Expr) (ctx : List Nat) (f : Nat) (s : St), Ys.length ≤ f →
    ∃ zs s', recArgLoop C K f s (op ctx (pis Ys b)) = some (findValid K (op (ctx ++ zs) b) K.inds 0, s') ∧
      Ext s s' ∧ Fr s.next s'.next zs ∧ zs.length = Ys.length
  | [], ctx, f, s, _ =>
    ⟨[], s, by rw [show pis [] b = b from rfl, recArgLoop_nonpi C K (op_notPi ctx hb)]; simp, ext_refl s, fr_nil _ _, rfl⟩
  | Y :: Ys, ctx, f, s, hf => by
    obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, (Nat.sub_add_cancel (Nat.le_trans (Nat.succ_le_succ (Nat.zero_le _)) hf)).symm⟩
    obtain ⟨zs, s', h1, h2, h4, h5⟩ := recArgLoop_spec C K hW b hb Ys (ctx ++ [s.next]) f (mkLocal s (op ctx Y)).2
      (Nat.le_of_succ_le_succ hf)
    refine ⟨s.next :: zs, s', ?_, ext_trans (ext_mkLocal _ _) h2, ?_, congrArg (· + 1) h5⟩
    · rw [op_pis]
      simp only [recArgLoop]
      rw [hW, open1_op, mkLocal_fst, h1]
      simp
    · exact fr_cons rfl (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (h2.1)) h4

/-! ## `is_valid_ind_app` on an opened term -/

theorem map_take' {α β : Type} (g : α → β) : ∀ (l : List α) (n : Nat), (l.map g).take n = (l.take n).map g
  | [], n => by cases n <;> rfl
  | _ :: _, 0 => rfl
  | a :: l, n + 1 => congrArg (g a :: ·) (map_take' g l n)

theorem map_drop' {α β : Type} (g : α → β) : ∀ (l : List α) (n : Nat), (l.map g).drop n = (l.drop n).map g
  | [], n => by cases n <;> rfl
  | _ :: _, 0 => rfl
  | _ :: l, n + 1 => map_drop' g l n

theorem getAppFn_op (L : List Nat) : ∀ t : Expr, getAppFn (op L t) = op L (getAppFn t)
  | .app f a => by rw [op_app]; exact getAppFn_op L f
  | .bvar i => by
      simp only [op_eq]
      show getAppFn (sig L i) = sig L i
      rcases sig_var L i with ⟨j, hj⟩ | ⟨x, hx⟩
      · rw [hj]; rfl
      · rw [hx]; rfl
  | .fvar _ | .sort _ | .const _ _ | .lam _ _ | .pi _ _ | .letE _ _ _ | .lit _ | .mdata _
  | .proj _ _ _ => by simp only [op_eq]; rfl

theorem getAppArgs_op (L : List Nat) : ∀ t : Expr, getAppArgs (op L t) = (getAppArgs t).map (op L)
  | .app f a => by
      rw [op_app]
      show getAppArgs (op L f) ++ [op L a] = (getAppArgs f ++ [a]).map (op L)
      rw [getAppArgs_op L f, List.map_append]; rfl
  | .bvar i => by
      rw [op_eq]
      show getAppArgs (sig L i) = []
      rcases sig_var L i with ⟨j, hj⟩ | ⟨x, hx⟩
      · rw [hj]; rfl
      · rw [hx]; rfl
  | .fvar _ | .sort _ | .const _ _ | .lam _ _ | .pi _ _ | .letE _ _ _ | .lit _ | .mdata _
  | .proj _ _ _ => by rw [op_eq]; rfl

theorem eqE_const_iff {e : Expr} {n : Name} {ls : List Level} :
    Formalization.Kernel.Whnf.eqE e (.const n ls) = true ↔ e = .const n ls :=
  Formalization.Kernel.Whnf.eqE_iff

theorem eqE_op_const (L : List Nat) (h : Expr) (n : Name) (ls : List Level) :
    eqE (op L h) (.const n ls) = eqE h (.const n ls) := by
  cases h1 : eqE h (.const n ls)
  · cases h2 : eqE (op L h) (.const n ls)
    · rfl
    · exfalso
      have h2' := eqE_const_iff.1 h2
      have hne : h ≠ .const n ls := fun he => by rw [he, Formalization.Kernel.Whnf.eqE_self] at h1; cases h1
      cases h with
      | const m ks => rw [op_const] at h2'; exact hne h2'
      | bvar i =>
          rw [op_eq] at h2'
          rcases sig_var L i with ⟨j, hj⟩ | ⟨x, hx⟩
          · exact Expr.noConfusion (h2'.symm.trans (hj ▸ rfl : subst (sig L) (.bvar i) = .bvar j))
          · exact Expr.noConfusion (h2'.symm.trans (hx ▸ rfl : subst (sig L) (.bvar i) = .fvar x))
      | _ => rw [op_eq] at h2'; exact Expr.noConfusion h2'
  · rw [eqE_const_iff.1 h1, op_const]; exact Formalization.Kernel.Whnf.eqE_self _

/-- Substituting variables creates no constant. -/
theorem anyConst_subst_var (p : Name → Bool) : ∀ (e : Expr) {σ : Nat → Expr}, VarSubst σ →
    anyConst p (subst σ e) = anyConst p e := by
  intro e
  induction e with
  | bvar i =>
      intro σ hσ
      show anyConst p (σ i) = false
      rcases hσ i with ⟨j, hj⟩ | ⟨x, hx⟩
      · rw [hj]; rfl
      · rw [hx]; rfl
  | fvar | sort | const | lit => intro _ _; rfl
  | app f a ihf iha => intro σ hσ; simp only [subst, anyConst, ihf hσ, iha hσ]
  | lam t b iht ihb | pi t b iht ihb =>
      intro σ hσ
      have hup : VarSubst (up σ) := fun i => by
        cases i with
        | zero => exact Or.inl ⟨0, rfl⟩
        | succ i =>
          show (∃ j, rename Nat.succ (σ i) = .bvar j) ∨ ∃ x, rename Nat.succ (σ i) = .fvar x
          rcases hσ i with ⟨j, hj⟩ | ⟨x, hx⟩
          · exact Or.inl ⟨j + 1, by rw [hj]; rfl⟩
          · exact Or.inr ⟨x, by rw [hx]; rfl⟩
      simp only [subst, anyConst, iht hσ, ihb hup]
  | letE t v b iht ihv ihb =>
      intro σ hσ
      have hup : VarSubst (up σ) := fun i => by
        cases i with
        | zero => exact Or.inl ⟨0, rfl⟩
        | succ i =>
          show (∃ j, rename Nat.succ (σ i) = .bvar j) ∨ ∃ x, rename Nat.succ (σ i) = .fvar x
          rcases hσ i with ⟨j, hj⟩ | ⟨x, hx⟩
          · exact Or.inl ⟨j + 1, by rw [hj]; rfl⟩
          · exact Or.inr ⟨x, by rw [hx]; rfl⟩
      simp only [subst, anyConst, iht hσ, ihv hσ, ihb hup]
  | mdata e ih | proj _ _ e ih => intro σ hσ; simp only [subst, anyConst, ih hσ]

theorem anyConst_op (p : Name → Bool) (L : List Nat) (e : Expr) : anyConst p (op L e) = anyConst p e := by
  rw [op_eq]; exact anyConst_subst_var p e (sig_var L)

theorem sub_one_sub_inj {n i j : Nat} (hi : i < n) (hj : j < n) (h : n - 1 - i = n - 1 - j) : i = j := by
  rw [← sub_sub_self' hi, h, sub_sub_self' hj]

/-- A fvar-free argument is an opened bound variable exactly when it is that bound variable. -/
theorem eqE_op_bvar {L : List Nat} (hnd : L.Nodup) {j : Nat} (hj : j < L.length) :
    ∀ (a : Expr), hasFVar a = false → eqE (op L a) (op L (.bvar j)) = eqE a (.bvar j)
  | .bvar i, _ => by
      rw [op_eq, op_eq]
      show eqE (sig L i) (sig L j) = (i == j)
      rw [sig_lt hj]
      by_cases hi : i < L.length
      · rw [sig_lt hi]
        show (nth 0 L (L.length - 1 - i) == nth 0 L (L.length - 1 - j)) = (i == j)
        by_cases he : i = j
        · subst he; rw [beq_self_eq_true, beq_self_eq_true]
        · have : nth 0 L (L.length - 1 - i) ≠ nth 0 L (L.length - 1 - j) := fun hn =>
            he (sub_one_sub_inj hi hj (Formalization.Kernel.DeBruijn.nodup_nth 0 hnd _ _
              (Formalization.Kernel.DeBruijn.sub_one_sub_lt hi) (Formalization.Kernel.DeBruijn.sub_one_sub_lt hj) hn))
          rw [beq_eq_false_iff_ne.2 this, beq_eq_false_iff_ne.2 he]
      · rw [sig_ge (Nat.le_of_not_lt hi)]
        have : i ≠ j := fun he => hi (he ▸ hj)
        simp [eqE, this]
  | .fvar _, h => by simp [hasFVar, anyFVar] at h
  | .sort _, _ | .const _ _, _ | .lit _, _ | .app _ _, _ | .lam _ _, _ | .pi _ _, _
  | .letE _ _ _, _ | .mdata _, _ | .proj _ _ _, _ => by
      rw [op_eq, op_eq]; show eqE (subst (sig L) _) (sig L j) = _; rw [sig_lt hj]; rfl

theorem hasFVar_args : ∀ (t : Expr), hasFVar t = false → ∀ a ∈ getAppArgs t, hasFVar a = false
  | .app f a, h, x, hx => by
      simp only [hasFVar, anyFVar, Bool.or_eq_false_iff] at h
      rcases List.mem_append.1 hx with hx | hx
      · exact hasFVar_args f h.1 x hx
      · rw [List.mem_singleton.1 hx]; exact h.2
  | .bvar _, _, _, hx | .fvar _, _, _, hx | .sort _, _, _, hx | .const _ _, _, _, hx
  | .lam _ _, _, _, hx | .pi _ _, _, _, hx | .letE _ _ _, _, _, hx | .lit _, _, _, hx
  | .mdata _, _, _, hx | .proj _ _ _, _, _, hx => absurd hx List.not_mem_nil

/-- The parameter check of `is_valid_ind_app` on opened arguments is the check of the bound
variables before opening. -/
theorem eqList_op (post : List Nat) : ∀ (pre P : List Nat) (as : List Expr),
    (pre ++ P ++ post).Nodup → (∀ a ∈ as, hasFVar a = false) →
    eqList (as.map (op (pre ++ P ++ post))) (fvars P) = eqList as (bvars post.length P.length)
  | _, [], [], _, _ => rfl
  | _, [], _ :: _, _, _ => rfl
  | _, _ :: _, [], _, _ => rfl
  | pre, p :: P, a :: as, hnd, ha => by
      have hj : post.length + P.length < (pre ++ (p :: P) ++ post).length := by
        simp only [List.length_append, List.length_cons]
        have := Nat.le_add_left (post.length + P.length + 1) pre.length
        simp +arith at this ⊢
      have href : op (pre ++ (p :: P) ++ post) (.bvar (post.length + P.length)) = .fvar p := by
        rw [op_ref pre (p :: P) post (i := 0) (Nat.zero_lt_succ _)
          (by rw [List.length_cons, Nat.add_sub_cancel, Nat.sub_zero])]; rfl
      show (eqE (op _ a) (.fvar p) && eqList (as.map _) (fvars P)) =
        (eqE a (.bvar (post.length + P.length)) && eqList as (bvars post.length P.length))
      rw [← href, eqE_op_bvar hnd hj a (ha a (.head _))]
      have h2 : pre ++ (p :: P) ++ post = (pre ++ [p]) ++ P ++ post := by simp
      rw [h2, eqList_op post (pre ++ [p]) P as (h2 ▸ hnd) (fun x hx => ha x (.tail _ hx))]

/-- What the recursor construction's fixed fields say about a declaration in telescope form. -/
structure Rel (K : Fixed) (D : DeclD) : Prop where
  lvls : K.lvls = D.lvls
  np : K.np = D.np
  plen : K.params.length = D.np
  inds : K.inds = D.inds

theorem isIndName_eq {K : Fixed} {D : DeclD} (hK : Rel K D) (n : Name) :
    isIndName K n = D.names.any (· == n) := by
  rw [isIndName, hK.inds, DeclD.inds, DeclD.names, List.any_map, List.any_map]
  rfl

theorem validAt_op {K : Fixed} {D : DeclD} (hK : Rel K D) (rest : List Nat)
    (hnd : (K.params ++ rest).Nodup) (t : Expr) (ht : hasFVar t = false) (I : Name) (ni : Nat) :
    validAt K (op (K.params ++ rest) t) I ni =
      (eqE (getAppFn t) (.const I D.lvls) && (getAppArgs t).length == D.np + ni &&
        eqList ((getAppArgs t).take D.np) (bvars rest.length D.np) &&
        ((getAppArgs t).drop D.np).all (fun a => !anyConst (fun n => D.names.any (· == n)) a)) := by
  unfold validAt
  rw [getAppFn_op, eqE_op_const, getAppArgs_op, List.length_map, map_take', map_drop', hK.lvls, hK.np]
  have h3 : eqList (((getAppArgs t).take D.np).map (op (K.params ++ rest))) (fvars K.params) =
      eqList ((getAppArgs t).take D.np) (bvars rest.length D.np) := by
    have := eqList_op rest [] K.params ((getAppArgs t).take D.np) (by simpa using hnd)
      (fun a ha => hasFVar_args t ht a (List.mem_of_mem_take ha))
    rw [hK.plen] at this
    simpa using this
  rw [h3]
  congr 1
  rw [List.all_map]
  congr 1
  funext a
  simp only [Function.comp, hasIndOcc, anyConst_op]
  congr 2
  funext n
  exact isIndName_eq hK n

theorem findValid_op {K : Fixed} {D : DeclD} (hK : Rel K D) (rest : List Nat)
    (hnd : (K.params ++ rest).Nodup) (t : Expr) (ht : hasFVar t = false) :
    ∀ (inds : List (Name × Nat)) (i : Nat),
      findValid K (op (K.params ++ rest) t) inds i = (D.validD rest.length t inds i).map Prod.fst
  | [], _ => rfl
  | (I, ni) :: inds, i => by
      simp only [findValid, DeclD.validD, validAt_op hK rest hnd t ht I ni]
      split
      · rfl
      · exact findValid_op hK rest hnd t ht inds (i + 1)

theorem validD_snd (D : DeclD) (k : Nat) (t : Expr) : ∀ (inds : List (Name × Nat)) (i j : Nat) (xs : List Expr),
    D.validD k t inds i = some (j, xs) → xs = (getAppArgs t).drop D.np
  | [], _, _, _, h => by cases h
  | (I, ni) :: inds, i, j, xs, h => by
      simp only [DeclD.validD] at h
      split at h
      · cases h; rfl
      · exact validD_snd D k t inds (i + 1) j xs h

theorem getIIndices_op {K : Fixed} {D : DeclD} (hK : Rel K D) (rest : List Nat)
    (hnd : (K.params ++ rest).Nodup) (t : Expr) (ht : hasFVar t = false) :
    getIIndices K (op (K.params ++ rest) t) =
      (D.validD rest.length t D.inds 0).map (fun r => (r.1, r.2.map (op (K.params ++ rest)))) := by
  unfold getIIndices
  rw [hK.inds, findValid_op hK rest hnd t ht, getAppArgs_op, map_drop', hK.np]
  cases h : D.validD rest.length t D.inds 0 with
  | none => rfl
  | some r =>
    obtain ⟨j, xs⟩ := r
    rw [validD_snd D _ t _ 0 j xs h]
    rfl

/-! ## The walks over the declaration's telescopes -/

theorem nodup_append_fresh {L zs : List Nat} {lo hi : Nat} (hL : L.Nodup) (hlt : ∀ y ∈ L, y < lo)
    (hz : Fr lo hi zs) : (L ++ zs).Nodup :=
  List.nodup_append.2 ⟨hL, hz.nodup, fun a ha b hb hab => Nat.lt_irrefl a
    (Nat.lt_of_lt_of_le (hlt a ha) (hab ▸ (hz.2 b hb).1))⟩

theorem nodup_snoc {L : List Nat} {x : Nat} (hL : L.Nodup) (hx : ∀ y ∈ L, y < x) : (L ++ [x]).Nodup :=
  nodup_append_fresh hL hx (lo := x) (hi := x + 1) (fr_cons rfl (Nat.lt_succ_self _) (fr_nil _ _))

theorem lt_snoc {L : List Nat} {x n : Nat} (hL : ∀ y ∈ L, y < x) (hx : x < n) : ∀ y ∈ L ++ [x], y < n := by
  intro y hy
  rcases List.mem_append.1 hy with hy | hy
  · exact Nat.lt_trans (hL y hy) hx
  · rw [List.mem_singleton.1 hy]; exact hx

theorem lt_mono {L : List Nat} {n m : Nat} (hL : ∀ y ∈ L, y < n) (h : n ≤ m) : ∀ y ∈ L, y < m :=
  fun y hy => Nat.lt_of_lt_of_le (hL y hy) h

/-- `is_rec_argument` on an opened field type: its answer is the specification's `recShape`. -/
theorem isRecArg_spec (C : Cfg) (hW : ∀ Γ e, C.whnf Γ e = e) {K : Fixed} {D : DeclD} (hK : Rel K D)
    (bu : List Nat) (B : Expr) (hB : hasFVar B = false) (hfuel : (stripPis B).1.length ≤ C.fuel)
    (s : St) (hnd : (K.params ++ bu).Nodup) (hlt : ∀ y ∈ K.params ++ bu, y < s.next) :
    ∃ s', isRecArg C K s (op (K.params ++ bu) B) =
      some ((D.recShape bu.length B).map (fun h => h.2.1), s') ∧ Ext s s' := by
  have hpis := pis_stripPis B
  obtain ⟨zs, s', h1, h2, h3, h4⟩ := recArgLoop_spec C K hW _ (stripPis_notPi B) (stripPis B).1
    (K.params ++ bu) C.fuel s hfuel
  refine ⟨s', ?_, h2⟩
  rw [isRecArg, hW]
  conv => lhs; rw [← hpis]
  rw [h1, List.append_assoc]
  have hb : hasFVar (stripPis B).2 = false := by
    have : ∀ e : Expr, hasFVar e = false → hasFVar (stripPis e).2 = false := by
      intro e
      induction e with
      | pi d b _ ihb => intro h; simp only [hasFVar, anyFVar, Bool.or_eq_false_iff] at h; exact ihb h.2
      | _ => intro h; exact h
    exact this B hB
  rw [findValid_op hK (bu ++ zs) (by rw [← List.append_assoc]; exact nodup_append_fresh hnd hlt h3) _ hb,
    hK.inds, DeclD.recShape, List.length_append, h4]
  cases D.validD (bu.length + (stripPis B).1.length) (stripPis B).2 D.inds 0 <;> rfl

theorem take_succ_nth' : ∀ (l : List Nat) (i : Nat), i < l.length → l.take (i + 1) = l.take i ++ [nth 0 l i]
  | [], _, h => absurd h (Nat.not_lt_zero _)
  | _ :: _, 0, _ => rfl
  | a :: l, i + 1, h => by
      show a :: l.take (i + 1) = a :: (l.take i ++ [nth 0 l i])
      rw [take_succ_nth' l i (Nat.lt_of_succ_lt_succ h)]

/-- The parameter steps of the constructor walk substitute the parameters. -/
theorem ctorWalk_params (C : Cfg) (K : Fixed) (hP : K.params.length = K.np) (Fs : List Expr) (R : Expr) :
    ∀ (A : List Expr) (i f : Nat) (s : St) (bu u : List Nat), i + A.length = K.np →
      ctorWalk C K (f + A.length) i s (op (K.params.take i) (pis (A ++ Fs) R)) bu u =
        ctorWalk C K f K.np s (op K.params (pis Fs R)) bu u
  | [], i, f, s, bu, u, hi => by
      simp only [List.length_nil, Nat.add_zero] at hi; subst hi
      rw [← hP, take_all, List.nil_append]; rfl
  | A0 :: A, i, f, s, bu, u, hi => by
      have hlt : i < K.np := by
        rw [← hi, List.length_cons]
        exact Nat.lt_of_lt_of_le (Nat.lt_succ_self i) (Nat.add_le_add_left (Nat.succ_le_succ (Nat.zero_le _)) i)
      rw [List.cons_append, op_pis, List.length_cons, ← Nat.add_assoc]
      simp only [ctorWalk, if_pos hlt]
      rw [open1_op, ← take_succ_nth' _ _ (hP ▸ hlt)]
      exact ctorWalk_params C K hP Fs R A (i + 1) f s bu u (by rw [← hi, List.length_cons]; simp +arith)

theorem ctorWalk_nonpi (C : Cfg) (K : Fixed) {t : Expr} (h : NotPi t) (f i : Nat) (s : St) (bu u : List Nat) :
    ctorWalk C K f i s t bu u = some ((bu, u, t), s) := by
  cases t with
  | pi d b => exact absurd rfl (h d b)
  | _ => cases f <;> rfl

/-- The field steps of the constructor walk: fresh fields with the documented types, and the
recursive ones are those of `recFields`. -/
theorem ctorWalk_fields (C : Cfg) (hW : ∀ Γ e, C.whnf Γ e = e) {K : Fixed} {D : DeclD} (hK : Rel K D)
    (R : Expr) (hR : NotPi R) :
    ∀ (Fs : List Expr) (f i : Nat) (s : St) (bu u : List Nat), Fs.length ≤ f → K.np ≤ i →
      (∀ B ∈ Fs, hasFVar B = false ∧ (stripPis B).1.length ≤ C.fuel) →
      (K.params ++ bu).Nodup → (∀ y ∈ K.params ++ bu, y < s.next) →
    ∃ bu' s', ctorWalk C K f i s (op (K.params ++ bu) (pis Fs R)) bu u =
        some ((bu ++ bu', u ++ (D.recFields bu.length Fs).map (fun h => nth 0 (bu ++ bu') h.1),
          op (K.params ++ bu ++ bu') R), s') ∧
      Ext s s' ∧ Tel s' (K.params ++ bu) bu' (Fs.map cta) ∧ Fr s.next s'.next bu' ∧ bu'.length = Fs.length
  | [], f, i, s, bu, u, _, _, _, _, _ =>
    ⟨[], s, by rw [show pis [] R = R from rfl, ctorWalk_nonpi C K (op_notPi _ hR)]; simp [DeclD.recFields],
      ext_refl s, trivial, fr_nil _ _, rfl⟩
  | F :: Fs, f, i, s, bu, u, hf, hi, hF, hnd, hlt => by
    obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, (Nat.sub_add_cancel (Nat.le_trans (Nat.succ_le_succ (Nat.zero_le _)) hf)).symm⟩
    have hs1 := ext_mkLocal s (op (K.params ++ bu) F)
    obtain ⟨s2, hr, hs2⟩ := isRecArg_spec C hW hK bu F (hF F (.head _)).1 (hF F (.head _)).2
      (mkLocal s (op (K.params ++ bu) F)).2 hnd (lt_mono hlt hs1.1)
    have hnd' : (K.params ++ (bu ++ [s.next])).Nodup := by
      rw [← List.append_assoc]; exact nodup_snoc hnd hlt
    have hlt' : ∀ y ∈ K.params ++ (bu ++ [s.next]), y < s2.next := by
      rw [← List.append_assoc]
      exact lt_snoc (lt_mono hlt (Nat.le_refl _)) (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hs2.1)
    have key : ∀ (u0 : List Nat), ∃ bu' s', ctorWalk C K f (i + 1) s2 (op (K.params ++ (bu ++ [s.next])) (pis Fs R))
          (bu ++ [s.next]) u0 =
        some ((bu ++ [s.next] ++ bu', u0 ++ (D.recFields (bu.length + 1) Fs).map (fun h => nth 0 (bu ++ [s.next] ++ bu') h.1),
          op (K.params ++ (bu ++ [s.next]) ++ bu') R), s') ∧
        Ext s2 s' ∧ Tel s' (K.params ++ (bu ++ [s.next])) bu' (Fs.map cta) ∧ Fr s2.next s'.next bu' ∧
        bu'.length = Fs.length := by
      intro u0
      have := ctorWalk_fields C hW hK R hR Fs f (i + 1) s2 (bu ++ [s.next]) u0
        (Nat.le_of_succ_le_succ hf) (Nat.le_succ_of_le hi) (fun B hB => hF B (.tail _ hB)) hnd' hlt'
      simpa [List.length_append] using this
    have hstep : ∀ (r : Option Nat) (u0 : List Nat), (D.recShape bu.length F).map (fun h => h.2.1) = r →
        (match r with | some _ => u ++ [s.next] | none => u) = u0 →
        ctorWalk C K (f + 1) i s (op (K.params ++ bu) (pis (F :: Fs) R)) bu u =
          ctorWalk C K f (i + 1) s2 (op (K.params ++ (bu ++ [s.next])) (pis Fs R)) (bu ++ [s.next]) u0 := by
      intro r u0 hr' hu0
      rw [op_pis]
      simp only [ctorWalk, if_neg (Nat.not_lt_of_le hi)]
      rw [mkLocal_fst, hr, hr']
      subst hu0
      simp only
      rw [open1_op, List.append_assoc]
      cases r <;> rfl
    have e1 : bu ++ [s.next] ++ ([] : List Nat) = bu ++ [s.next] := List.append_nil _
    rcases hrs : D.recShape bu.length F with _ | ⟨ys, k, is⟩
    · obtain ⟨bu', s', h1, h2, h3, h4, h5⟩ := key u
      refine ⟨s.next :: bu', s', ?_, ext_trans hs1 (ext_trans hs2 h2), ⟨?_, ?_⟩, ?_, congrArg (· + 1) h5⟩
      · rw [hstep none u (by rw [hrs]; rfl) rfl, h1]
        simp [DeclD.recFields, hrs]
      · have := has_mkLocal s (op (K.params ++ bu) F)
        rw [cta_op] at this
        exact this.ext (ext_trans hs2 h2)
      · rw [← List.append_assoc] at h3; exact h3
      · exact fr_cons rfl (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_trans hs2.1 h2.1))
          (h4.mono (Nat.le_trans (Nat.le_refl _) hs2.1) (Nat.le_refl _))
    · obtain ⟨bu', s', h1, h2, h3, h4, h5⟩ := key (u ++ [s.next])
      refine ⟨s.next :: bu', s', ?_, ext_trans hs1 (ext_trans hs2 h2), ⟨?_, ?_⟩, ?_, congrArg (· + 1) h5⟩
      · rw [hstep (some k) (u ++ [s.next]) (by rw [hrs]; rfl) rfl, h1]
        have hn : nth 0 (bu ++ s.next :: bu') bu.length = s.next := by
          have := nth_append_right 0 bu (s.next :: bu') 0
          rw [Nat.add_zero] at this; exact this
        simp [DeclD.recFields, hrs, hn]
      · have := has_mkLocal s (op (K.params ++ bu) F)
        rw [cta_op] at this
        exact this.ext (ext_trans hs2 h2)
      · rw [← List.append_assoc] at h3; exact h3
      · exact fr_cons rfl (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_trans hs2.1 h2.1))
          (h4.mono (Nat.le_trans (Nat.le_refl _) hs2.1) (Nat.le_refl _))

/-- The parameters: `check_inductive_types` on the first type opens its first `np` binders. -/
theorem paramWalk_spec (C : Cfg) (hW : ∀ Γ e, C.whnf Γ e = e) (np : Nat) (X : List Expr) (b : Expr) :
    ∀ (A : List Expr) (f i : Nat) (s : St) (ps : List Nat), i + A.length = np → A.length ≤ f →
    ∃ xs s', paramWalk C np f i s (op ps (pis (A ++ X) b)) ps = some (ps ++ xs, s') ∧
      Ext s s' ∧ Tel s' ps xs (A.map cta) ∧ Fr s.next s'.next xs ∧ xs.length = A.length
  | [], f, i, s, ps, hi, _ => by
    simp only [List.length_nil, Nat.add_zero] at hi
    subst hi
    refine ⟨[], s, ?_, ext_refl s, trivial, fr_nil _ _, rfl⟩
    rw [List.nil_append, List.append_nil]
    generalize op ps (pis X b) = t
    cases t with
    | pi d b' => cases f <;> simp [paramWalk]
    | _ => cases f <;> simp [paramWalk]
  | A0 :: A, f, i, s, ps, hi, hf => by
    obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, (Nat.sub_add_cancel (Nat.le_trans (Nat.succ_le_succ (Nat.zero_le _)) hf)).symm⟩
    have hlt : i < np := by
      rw [← hi, List.length_cons]
      exact Nat.lt_of_lt_of_le (Nat.lt_succ_self i) (Nat.add_le_add_left (Nat.succ_le_succ (Nat.zero_le _)) i)
    obtain ⟨xs, s', h1, h2, h3, h4, h5⟩ := paramWalk_spec C hW np X b A f (i + 1) (mkLocal s (op ps A0)).2
      (ps ++ [s.next]) (by rw [← hi, List.length_cons]; simp +arith) (Nat.le_of_succ_le_succ hf)
    refine ⟨s.next :: xs, s', ?_, ext_trans (ext_mkLocal _ _) h2, ⟨?_, h3⟩, ?_, congrArg (· + 1) h5⟩
    · rw [List.cons_append, op_pis]
      simp only [paramWalk, if_pos hlt]
      rw [hW, open1_op, mkLocal_fst, h1]
      simp
    · have := has_mkLocal s (op ps A0)
      rw [cta_op] at this
      exact this.ext h2
    · exact fr_cons rfl (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) h2.1) h4

theorem typeWalk_params (C : Cfg) (hW : ∀ Γ e, C.whnf Γ e = e) (K : Fixed) (hP : K.params.length = K.np)
    (X : List Expr) (b : Expr) :
    ∀ (A : List Expr) (i f : Nat) (s : St) (is : List Nat), i + A.length = K.np →
      typeWalk C K (f + A.length) i s (op (K.params.take i) (pis (A ++ X) b)) is =
        typeWalk C K f K.np s (op K.params (pis X b)) is
  | [], i, f, s, is, hi => by
      simp only [List.length_nil, Nat.add_zero] at hi; subst hi
      rw [← hP, take_all, List.nil_append]; rfl
  | A0 :: A, i, f, s, is, hi => by
      have hlt : i < K.np := by
        rw [← hi, List.length_cons]
        exact Nat.lt_of_lt_of_le (Nat.lt_succ_self i) (Nat.add_le_add_left (Nat.succ_le_succ (Nat.zero_le _)) i)
      rw [List.cons_append, op_pis, List.length_cons, ← Nat.add_assoc]
      simp only [typeWalk, if_pos hlt]
      rw [hW, open1_op, ← take_succ_nth' _ _ (hP ▸ hlt)]
      exact typeWalk_params C hW K hP X b A (i + 1) f s is (by rw [← hi, List.length_cons]; simp +arith)

theorem typeWalk_nonpi (C : Cfg) (K : Fixed) {t : Expr} (h : NotPi t) (f i : Nat) (s : St) (is : List Nat) :
    typeWalk C K f i s t is = some ((is, t), s) := by
  cases t with
  | pi d b => exact absurd rfl (h d b)
  | _ => cases f <;> rfl

theorem typeWalk_indices (C : Cfg) (hW : ∀ Γ e, C.whnf Γ e = e) (K : Fixed) (b : Expr) (hb : NotPi b) :
    ∀ (X : List Expr) (ctx : List Nat) (f i : Nat) (s : St) (acc : List Nat), X.length ≤ f → K.np ≤ i →
    ∃ xs s', typeWalk C K f i s (op ctx (pis X b)) acc = some ((acc ++ xs, op (ctx ++ xs) b), s') ∧
      Ext s s' ∧ Tel s' ctx xs (X.map cta) ∧ Fr s.next s'.next xs ∧ xs.length = X.length ∧
      s'.next = s.next + xs.length
  | [], ctx, f, i, s, acc, _, _ =>
    ⟨[], s, by rw [show pis [] b = b from rfl, typeWalk_nonpi C K (op_notPi ctx hb)]; simp, ext_refl s, trivial,
      fr_nil _ _, rfl, rfl⟩
  | Y :: Ys, ctx, f, i, s, acc, hf, hi => by
    obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, (Nat.sub_add_cancel (Nat.le_trans (Nat.succ_le_succ (Nat.zero_le _)) hf)).symm⟩
    obtain ⟨xs, s', h1, h2, h3, h4, h5, h6⟩ := typeWalk_indices C hW K b hb Ys (ctx ++ [s.next]) f (i + 1)
      (mkLocal s (op ctx Y)).2 (acc ++ [s.next]) (Nat.le_of_succ_le_succ hf) (Nat.le_succ_of_le hi)
    refine ⟨s.next :: xs, s', ?_, ext_trans (ext_mkLocal _ _) h2, ⟨?_, h3⟩, ?_, congrArg (· + 1) h5, ?_⟩
    · rw [op_pis]
      simp only [typeWalk, if_neg (Nat.not_lt_of_le hi)]
      rw [hW, open1_op, mkLocal_fst, h1]
      simp
    · have := has_mkLocal s (op ctx Y)
      rw [cta_op] at this
      exact this.ext h2
    · exact fr_cons rfl (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (h2.1)) h4
    · rw [h6, mkLocal_next, List.length_cons, Nat.add_assoc, Nat.add_comm 1]

/-! ## Scoping of the specification's pieces -/

theorem good_bvar {R i : Nat} (h : i < R) : Good R (.bvar i) := ⟨h, rfl⟩
theorem good_const (R : Nat) (n : Name) (ls : List Level) : Good R (.const n ls) := ⟨Nat.zero_le _, rfl⟩
theorem good_sort (R : Nat) (l : Level) : Good R (.sort l) := ⟨Nat.zero_le _, rfl⟩

theorem Good.mono {R R' : Nat} {e : Expr} (h : Good R e) (hR : R ≤ R') : Good R' e := ⟨Nat.le_trans h.1 hR, h.2⟩

theorem good_app {R : Nat} {f a : Expr} (hf : Good R f) (ha : Good R a) : Good R (.app f a) :=
  ⟨Nat.max_le.2 ⟨hf.1, ha.1⟩, by simp only [hasFVar, anyFVar, Bool.or_eq_false_iff]; exact ⟨hf.2, ha.2⟩⟩

theorem good_app_iff {R : Nat} {f a : Expr} : Good R (.app f a) ↔ Good R f ∧ Good R a := by
  constructor
  · intro h
    have h1 := Nat.max_le.1 h.1
    simp only [Good, hasFVar, anyFVar, Bool.or_eq_false_iff] at h ⊢
    exact ⟨⟨h1.1, h.2.1⟩, ⟨h1.2, h.2.2⟩⟩
  · exact fun h => good_app h.1 h.2

theorem good_mkAppN {R : Nat} : ∀ {f : Expr} {as : List Expr}, Good R f → (∀ a ∈ as, Good R a) → Good R (mkAppN f as)
  | _, [], hf, _ => hf
  | f, a :: _, hf, ha => good_mkAppN (f := .app f a) (good_app hf (ha a (List.mem_cons_self))) (fun x hx => ha x (List.mem_cons_of_mem a hx))

theorem good_pi_iff {R : Nat} {t b : Expr} : Good R (.pi t b) ↔ Good R t ∧ Good (R + 1) b := by
  simp only [Good, hasFVar, anyFVar, Bool.or_eq_false_iff, range]
  constructor
  · intro ⟨h1, h2⟩
    have h3 := Nat.max_le.1 h1
    exact ⟨⟨h3.1, h2.1⟩, ⟨Nat.le_add_of_sub_le h3.2, h2.2⟩⟩
  · intro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
    exact ⟨Nat.max_le.2 ⟨h1, Nat.sub_le_of_le_add h3⟩, ⟨h2, h4⟩⟩

theorem good_lam_iff {R : Nat} {t b : Expr} : Good R (.lam t b) ↔ Good R t ∧ Good (R + 1) b := by
  simp only [Good, hasFVar, anyFVar, Bool.or_eq_false_iff, range]
  constructor
  · intro ⟨h1, h2⟩
    have h3 := Nat.max_le.1 h1
    exact ⟨⟨h3.1, h2.1⟩, ⟨Nat.le_add_of_sub_le h3.2, h2.2⟩⟩
  · intro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
    exact ⟨Nat.max_le.2 ⟨h1, Nat.sub_le_of_le_add h3⟩, ⟨h2, h4⟩⟩

theorem good_binds (isLam : Bool) : ∀ {R : Nat} {ts : List Expr} {b : Expr}, GoodTel R ts →
    Good (R + ts.length) b → Good R (binds isLam ts b)
  | _, [], _, _, hb => hb
  | R, t :: ts, b, ht, hb => by
      have e1 : R + (ts.length + 1) = R + 1 + ts.length := by simp +arith
      have hrest := good_binds isLam ht.2 (by rw [List.length_cons, e1] at hb; exact hb)
      cases isLam
      · exact good_pi_iff.2 ⟨ht.1, hrest⟩
      · exact good_lam_iff.2 ⟨ht.1, hrest⟩

theorem goodTel_pis : ∀ {R : Nat} {ts : List Expr} {b : Expr}, Good R (pis ts b) →
    GoodTel R ts ∧ Good (R + ts.length) b
  | _, [], _, h => ⟨trivial, h⟩
  | R, t :: ts, b, h => by
      have h1 := good_pi_iff.1 h
      have h2 := goodTel_pis h1.2
      refine ⟨⟨h1.1, h2.1⟩, ?_⟩
      have e1 : R + (ts.length + 1) = R + 1 + ts.length := by simp +arith
      rw [List.length_cons, e1]; exact h2.2

theorem goodTel_append : ∀ {R : Nat} {l l' : List Expr}, GoodTel R l → GoodTel (R + l.length) l' →
    GoodTel R (l ++ l')
  | _, [], _, _, h => by simpa using h
  | R, t :: l, l', h, h' => ⟨h.1, goodTel_append h.2 (by
      have e1 : R + (l.length + 1) = R + 1 + l.length := by simp +arith
      rw [List.length_cons, e1] at h'; exact h')⟩

theorem goodTel_of_nth : ∀ {R : Nat} {l : List Expr}, (∀ q, q < l.length → Good (R + q) (nth (.bvar 0) l q)) →
    GoodTel R l
  | _, [], _ => trivial
  | R, t :: l, h => ⟨h 0 (Nat.zero_lt_succ _), goodTel_of_nth (fun q hq => by
      have := h (q + 1) (Nat.succ_lt_succ hq)
      rwa [← Nat.add_assoc, Nat.add_right_comm] at this)⟩

theorem good_sh {R : Nat} {e : Expr} (h : Good R e) (s d : Nat) : Good (R + d) (sh s d e) := by
  refine ⟨range_rename_le e _ _ (fun i hi => ?_), ?_⟩
  · have hi' := Nat.lt_of_lt_of_le (looseIn_range hi) h.1
    unfold liftRen
    split
    · exact Nat.lt_of_lt_of_le hi' (Nat.le_add_right _ _)
    · exact Nat.add_lt_add_right hi' d
  · rw [sh, hasFVar, anyFVar_rename]; exact h.2

theorem good_bvars {R k : Nat} : ∀ {a : Nat}, k + a ≤ R → ∀ e ∈ bvars k a, Good R e
  | 0, _, _, h => absurd h List.not_mem_nil
  | a + 1, h, e, he => by
      cases he with
      | head => exact good_bvar (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (by rw [← Nat.add_assoc] at h; exact h))
      | tail _ he => exact good_bvars (Nat.le_trans (Nat.add_le_add_left (Nat.le_succ a) k) h) e he

/-- `cta` keeps scoping (it returns the term or a subterm). -/
theorem good_cta {R : Nat} : ∀ {e : Expr}, Good R e → Good R (cta e)
  | .app (.app (.const n ls) a) b, h => by
      unfold cta
      split
      · exact good_cta (good_app_iff.1 (good_app_iff.1 h).1).2
      · exact h
  | .app (.const n ls) a, h => by
      unfold cta
      split
      · exact good_cta (good_app_iff.1 h).2
      · exact h
  | .app (.app (.bvar _) _) _, h | .app (.app (.fvar _) _) _, h | .app (.app (.sort _) _) _, h
  | .app (.app (.app _ _) _) _, h | .app (.app (.lam _ _) _) _, h | .app (.app (.pi _ _) _) _, h
  | .app (.app (.letE _ _ _) _) _, h | .app (.app (.lit _) _) _, h | .app (.app (.mdata _) _) _, h
  | .app (.app (.proj _ _ _) _) _, h => h
  | .app (.bvar _) _, h | .app (.fvar _) _, h | .app (.sort _) _, h | .app (.lam _ _) _, h
  | .app (.pi _ _) _, h | .app (.letE _ _ _) _, h | .app (.lit _) _, h | .app (.mdata _) _, h
  | .app (.proj _ _ _) _, h => h
  | .bvar _, h | .fvar _, h | .sort _, h | .const _ _, h | .lam _ _, h | .pi _ _, h | .letE _ _ _, h
  | .lit _, h | .mdata _, h | .proj _ _ _, h => h

theorem goodTel_cta : ∀ {R : Nat} {l : List Expr}, GoodTel R l → GoodTel R (l.map cta)
  | _, [], _ => trivial
  | _, _ :: _, h => ⟨good_cta h.1, goodTel_cta h.2⟩

theorem goodTel_mapFrom (g : Nat → Expr → Expr) : ∀ {R R' k : Nat} {l : List Expr}, GoodTel R l →
    (∀ q e, Good (R + q) e → Good (R' + q) (g (k + q) e)) → GoodTel R' (mapFrom g k l)
  | _, _, _, [], _, _ => trivial
  | R, R', k, t :: l, h, hg => by
      refine ⟨?_, goodTel_mapFrom g h.2 (fun q e he => ?_)⟩
      · have := hg 0 t (by simpa using h.1); simpa using this
      · have e1 : R + 1 + q = R + (q + 1) := by simp +arith
        have e2 : R' + 1 + q = R' + (q + 1) := by simp +arith
        have e3 : k + 1 + q = k + (q + 1) := by simp +arith
        rw [e1] at he; rw [e2, e3]; exact hg (q + 1) e he

/-- The annotation names. -/
def annotNames : List Name := [optParamN, autoParamN, outParamN, semiOutParamN]

/-- `cta` is the identity on a term whose head is not an annotation constant. -/
theorem cta_of_head : ∀ (e : Expr), (∀ n ls, getAppFn e = .const n ls → n ∉ annotNames) → cta e = e
  | .app (.app (.const n ls) a) b, h => by
      have hn := h n ls rfl
      unfold cta
      rw [if_neg]
      intro hc
      apply hn
      simp only [Bool.or_eq_true, beq_iff_eq] at hc
      rcases hc with hc | hc <;> simp [annotNames, hc]
  | .app (.const n ls) a, h => by
      have hn := h n ls rfl
      unfold cta
      rw [if_neg]
      intro hc
      apply hn
      simp only [Bool.or_eq_true, beq_iff_eq] at hc
      rcases hc with hc | hc <;> simp [annotNames, hc]
  | .app (.app (.bvar _) _) _, _ | .app (.app (.fvar _) _) _, _ | .app (.app (.sort _) _) _, _
  | .app (.app (.app _ _) _) _, _ | .app (.app (.lam _ _) _) _, _ | .app (.app (.pi _ _) _) _, _
  | .app (.app (.letE _ _ _) _) _, _ | .app (.app (.lit _) _) _, _ | .app (.app (.mdata _) _) _, _
  | .app (.app (.proj _ _ _) _) _, _ => rfl
  | .app (.bvar _) _, _ | .app (.fvar _) _, _ | .app (.sort _) _, _ | .app (.lam _ _) _, _
  | .app (.pi _ _) _, _ | .app (.letE _ _ _) _, _ | .app (.lit _) _, _ | .app (.mdata _) _, _
  | .app (.proj _ _ _) _, _ => rfl
  | .bvar _, _ | .fvar _, _ | .sort _, _ | .const _ _, _ | .lam _ _, _ | .pi _ _, _ | .letE _ _ _, _
  | .lit _, _ | .mdata _, _ | .proj _ _ _, _ => rfl

theorem cta_pi (t b : Expr) : cta (.pi t b) = .pi t b := rfl

theorem cta_mkAppN_var (i : Nat) (as : List Expr) : cta (mkAppN (.bvar i) as) = mkAppN (.bvar i) as :=
  cta_of_head _ (fun n ls h => by rw [getAppFn_mkAppN] at h; cases h)

theorem cta_mkAppN_fvar (x : Nat) (as : List Expr) : cta (mkAppN (.fvar x) as) = mkAppN (.fvar x) as :=
  cta_of_head _ (fun n ls h => by rw [getAppFn_mkAppN] at h; cases h)

theorem cta_mkAppN_const {I : Name} (hI : I ∉ annotNames) (ls : List Level) (as : List Expr) :
    cta (mkAppN (.const I ls) as) = mkAppN (.const I ls) as :=
  cta_of_head _ (fun n ls' h => by rw [getAppFn_mkAppN] at h; cases h; exact hI)

/-! ## Moving telescope declarations to another context -/

theorem tel_map (s : St) (ctx ctx' : List Nat) (g : Nat → Expr → Expr)
    (H : ∀ (L : List Nat) (U : Expr), op (ctx' ++ L) (g L.length U) = op (ctx ++ L) U) :
    ∀ (pre xs : List Nat) (Us : List Expr), Tel s (ctx ++ pre) xs Us →
      Tel s (ctx' ++ pre) xs (mapFrom g pre.length Us)
  | _, [], [], _ => trivial
  | _, [], _ :: _, h => h.elim
  | _, _ :: _, [], h => h.elim
  | pre, x :: xs, U :: Us, h => by
      refine ⟨?_, ?_⟩
      · show Has s x (op (ctx' ++ pre) (g pre.length U))
        rw [H]; exact h.1
      · have := tel_map s ctx ctx' g H (pre ++ [x]) xs Us (by rw [← List.append_assoc]; exact h.2)
        rw [List.length_append, List.length_singleton, ← List.append_assoc] at this
        exact this

theorem tel_map0 (s : St) (ctx ctx' : List Nat) (g : Nat → Expr → Expr)
    (H : ∀ (L : List Nat) (U : Expr), op (ctx' ++ L) (g L.length U) = op (ctx ++ L) U)
    (xs : List Nat) (Us : List Expr) (h : Tel s ctx xs Us) : Tel s ctx' xs (mapFrom g 0 Us) := by
  have := tel_map s ctx ctx' g H [] xs Us (by rw [List.append_nil]; exact h)
  rwa [List.append_nil] at this

/-! ## Well-formed declarations -/

/-- What the main theorem assumes of a declaration in telescope form: at least one type, distinct
type names that are not annotation names, every piece well scoped and without free variables, each
constructor's result indices as many as its type's indices and free of the block's types, and fuel
for every telescope. -/
structure WF (C : Cfg) (D : DeclD) : Prop where
  ne : D.types ≠ []
  names : D.names.Nodup
  annot : ∀ T ∈ D.types, T.name ∉ annotNames
  params : GoodTel 0 D.params
  idx : ∀ T ∈ D.types, GoodTel D.np T.idx
  fields : ∀ T ∈ D.types, ∀ c ∈ T.ctors, GoodTel D.np c.fields
  resLen : ∀ T ∈ D.types, ∀ c ∈ T.ctors, c.res.length = T.idx.length
  res : ∀ T ∈ D.types, ∀ c ∈ T.ctors, ∀ e ∈ c.res,
    Good (D.np + c.fields.length) e ∧ anyConst (fun n => D.names.any (· == n)) e = false
  fuelT : ∀ T ∈ D.types, D.np + T.idx.length ≤ C.fuel
  fuelC : ∀ T ∈ D.types, ∀ c ∈ T.ctors, D.np + c.fields.length ≤ C.fuel
  fuelF : ∀ T ∈ D.types, ∀ c ∈ T.ctors, ∀ B ∈ c.fields, (stripPis B).1.length ≤ C.fuel

theorem eqList_self : ∀ l : List Expr, eqList l l = true
  | [] => rfl
  | a :: l => by simp [eqList, Formalization.Kernel.Whnf.eqE_self, eqList_self l]

theorem take_append_len {α : Type} : ∀ (l l' : List α) {n : Nat}, n = l.length → (l ++ l').take n = l
  | l, l', _, rfl => Formalization.Kernel.DeBruijn.take_left l l'

theorem drop_append_len {α : Type} : ∀ (l l' : List α) {n : Nat}, n = l.length → (l ++ l').drop n = l'
  | l, l', _, rfl => Formalization.Kernel.DeBruijn.drop_left l l'

theorem getAppFn_mkAppN_const' (n : Name) (ls : List Level) (as : List Expr) :
    getAppFn (mkAppN (.const n ls) as) = .const n ls := getAppFn_mkAppN _ _

theorem getAppArgs_mkAppN_const' (n : Name) (ls : List Level) (as : List Expr) :
    getAppArgs (mkAppN (.const n ls) as) = as := by rw [getAppArgs_mkAppN]; rfl

theorem eqE_const_const (n m : Name) (ls : List Level) (h : n ≠ m) :
    eqE (.const n ls) (.const m ls) = false := by
  cases hc : eqE (.const n ls) (.const m ls)
  · rfl
  · exact absurd (by cases Formalization.Kernel.Whnf.eqE_iff.1 hc; rfl) h

/-- A constructor's result is a valid application of its own type, found at its position. -/
theorem validD_ctor (D : DeclD) (I : Name) (k : Nat) (res : List Expr)
    (hres : ∀ e ∈ res, anyConst (fun n => D.names.any (· == n)) e = false) :
    ∀ (pre : List (Name × Nat)) (post : List (Name × Nat)) (i : Nat), (∀ p ∈ pre, p.1 ≠ I) →
      D.validD k (mkAppN (.const I D.lvls) (bvars k D.np ++ res)) (pre ++ (I, res.length) :: post) i =
        some (i + pre.length, res)
  | [], post, i, _ => by
      simp only [List.nil_append, DeclD.validD, getAppFn_mkAppN_const', getAppArgs_mkAppN_const',
        Formalization.Kernel.Whnf.eqE_self, List.length_append, bvars_length, beq_self_eq_true,
        Bool.true_and, take_append_len _ _ (bvars_length k D.np).symm, eqList_self,
        drop_append_len _ _ (bvars_length k D.np).symm, List.length_nil, Nat.add_zero]
      have : (res.all fun a => !anyConst (fun n => D.names.any (· == n)) a) = true := by
        rw [List.all_eq_true]; intro e he; rw [hres e he]; rfl
      rw [this]; rfl
  | (I', ni') :: pre, post, i, hpre => by
      have hne : I' ≠ I := hpre (I', ni') (.head _)
      simp only [List.cons_append, DeclD.validD, getAppFn_mkAppN_const', eqE_const_const I I' D.lvls (Ne.symm hne),
        Bool.false_and, Bool.false_eq_true, ite_false]
      rw [validD_ctor D I k res hres pre post (i + 1) (fun p hp => hpre p (.tail _ hp)), List.length_cons]
      simp +arith

theorem validD_some (D : DeclD) (kk : Nat) (t : Expr) : ∀ (inds : List (Name × Nat)) (i k : Nat) (is : List Expr),
    D.validD kk t inds i = some (k, is) →
      i ≤ k ∧ k < i + inds.length ∧ (∃ I ni, (I, ni) ∈ inds ∧ getAppFn t = .const I D.lvls) ∧
        is = (getAppArgs t).drop D.np
  | [], _, _, _, h => by cases h
  | (I, ni) :: inds, i, k, is, h => by
      simp only [DeclD.validD] at h
      split at h
      · next hc =>
        cases h
        simp only [Bool.and_eq_true] at hc
        refine ⟨Nat.le_refl _, Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (by simp +arith), ⟨I, ni, .head _,
          Formalization.Kernel.Whnf.eqE_iff.1 hc.1.1.1⟩, rfl⟩
      · obtain ⟨h1, h2, ⟨I', ni', hm, hf⟩, h4⟩ := validD_some D kk t inds (i + 1) k is h
        refine ⟨Nat.le_of_succ_le h1, by simpa [Nat.add_assoc, Nat.add_comm 1] using h2, ⟨I', ni', .tail _ hm, hf⟩, h4⟩

theorem good_stripPis : ∀ {R : Nat} {B : Expr}, Good R B →
    GoodTel R (stripPis B).1 ∧ Good (R + (stripPis B).1.length) (stripPis B).2
  | R, B, h => by
      have := goodTel_pis (ts := (stripPis B).1) (b := (stripPis B).2) (by rw [pis_stripPis]; exact h)
      exact this

theorem good_args : ∀ {R : Nat} {t : Expr}, Good R t → ∀ a ∈ getAppArgs t, Good R a
  | R, .app f a, h, x, hx => by
      have h' := good_app_iff.1 h
      rcases List.mem_append.1 hx with hx | hx
      · exact good_args h'.1 x hx
      · rw [List.mem_singleton.1 hx]; exact h'.2
  | _, .bvar _, _, _, hx | _, .fvar _, _, _, hx | _, .sort _, _, _, hx | _, .const _ _, _, _, hx
  | _, .lam _ _, _, _, hx | _, .pi _ _, _, _, hx | _, .letE _ _ _, _, _, hx | _, .lit _, _, _, hx
  | _, .mdata _, _, _, hx | _, .proj _ _ _, _, _, hx => absurd hx List.not_mem_nil

theorem mem_drop' {α : Type} {a : α} : ∀ {l : List α} {n : Nat}, a ∈ l.drop n → a ∈ l
  | [], 0, h => h
  | [], _ + 1, h => h
  | _ :: _, 0, h => h
  | _ :: l, n + 1, h => .tail _ (mem_drop' (l := l) (n := n) h)

/-- What a recursive field's shape gives: its telescope and end, the type's position (below the
number of types), a head that is a block type, and well-scoped index arguments. -/
theorem recShape_facts {D : DeclD} {f : Nat} {B : Expr} {ys : List Expr} {k : Nat} {is : List Expr}
    (h : D.recShape f B = some (ys, k, is)) (hB : Good (D.np + f) B) :
    ys = (stripPis B).1 ∧ D.validD (f + ys.length) (stripPis B).2 D.inds 0 = some (k, is) ∧
      k < D.types.length ∧ (∃ T ∈ D.types, getAppFn (stripPis B).2 = .const T.name D.lvls) ∧
      GoodTel (D.np + f) ys ∧ (∀ e ∈ is, Good (D.np + f + ys.length) e) ∧
      is = (getAppArgs (stripPis B).2).drop D.np := by
  unfold DeclD.recShape at h
  split at h
  · next k' is' hv =>
    cases h
    obtain ⟨_, h2, ⟨I, ni, hm, hf⟩, h4⟩ := validD_some D _ _ _ 0 k is hv
    have hg := good_stripPis hB
    refine ⟨rfl, hv, by simpa [DeclD.inds] using h2, ?_, hg.1, fun e he => ?_, h4⟩
    · simp only [DeclD.inds, List.mem_map] at hm
      obtain ⟨T, hT, he⟩ := hm
      cases he
      exact ⟨T, hT, hf⟩
    · rw [h4] at he
      exact good_args hg.2 e (mem_drop' he)
  · cases h

/-! ## `mk_rec_infos`, first loop: motives -/

/-- A type of the declaration, as `encode` hands it to the kernel. -/
def encT (D : DeclD) (T : TypeD) : IndType :=
  ⟨T.name, D.indType T, T.ctors.map (fun c => (c.name, D.ctorType T c))⟩

theorem encode_types (D : DeclD) : D.encode.types = D.types.map (encT D) := rfl

/-- The major premise's type over the parameters and indices: `I params is`. -/
def majorD (D : DeclD) (T : TypeD) : Expr :=
  mkAppN (.const T.name D.lvls) (bvars T.idx.length D.np ++ bvars 0 T.idx.length)

theorem op_appRefs (P is : List Nat) (I : Name) (ls : List Level) :
    mkAppN (mkAppN (.const I ls) (fvars P)) (fvars is) =
      op (P ++ is) (mkAppN (.const I ls) (bvars is.length P.length ++ bvars 0 is.length)) := by
  rw [op_mkAppN, op_const, List.map_append, mkAppN_append,
    show P ++ is = [] ++ P ++ is by simp, op_bvars is [] P rfl rfl,
    show [] ++ P ++ is = P ++ is ++ [] by simp, op_bvars [] P is (k := 0) (a := is.length) rfl rfl]

theorem good_majorD (D : DeclD) (T : TypeD) : Good (D.np + T.idx.length) (majorD D T) := by
  refine good_mkAppN (good_const _ _ _) (fun e he => ?_)
  rcases List.mem_append.1 he with he | he
  · exact good_bvars (Nat.le_of_eq (Nat.add_comm _ _)) e he
  · exact good_bvars (by rw [Nat.zero_add]; exact Nat.le_add_left _ _) e he

theorem fr_lt {lo hi : Nat} {xs : List Nat} (h : Fr lo hi xs) {L : List Nat} (hL : ∀ y ∈ L, y < lo) :
    ∀ x ∈ xs, x ∉ L := fun x hx hxL => Nat.lt_irrefl x (Nat.lt_of_lt_of_le (hL x hxL) (h.2 x hx).1)

theorem mkInfo_spec (C : Cfg) (hW : ∀ Γ e, C.whnf Γ e = e) (D : DeclD) (hD : WF C D) (K : Fixed)
    (hP : K.params.length = D.np) (hnp : K.np = D.np) (hl : K.lvls = D.lvls)
    (elim : Level) (T : TypeD) (hT : T ∈ D.types) (s : St) (hlt : ∀ y ∈ K.params, y < s.next) :
    ∃ is s', mkInfo C K elim (encT D T) s =
        some (⟨s.next + T.idx.length + 1, is, s.next + T.idx.length⟩, s') ∧
      Ext s s' ∧ s'.next = s.next + T.idx.length + 2 ∧ Fr s.next (s.next + T.idx.length) is ∧
      is.length = T.idx.length ∧ Tel s' K.params is (T.idx.map cta) ∧
      Has s' (s.next + T.idx.length) (op (K.params ++ is) (majorD D T)) ∧
      Has s' (s.next + T.idx.length + 1) (op K.params (D.motiveTy elim T)) := by
  have hfuel := hD.fuelT T hT
  have hF : C.fuel = (C.fuel - D.np) + D.params.length := (Nat.sub_add_cancel (Nat.le_trans (Nat.le_add_right _ _) hfuel)).symm
  have hwalk := typeWalk_params C hW K (hP.trans hnp.symm) T.idx (.sort T.level) D.params 0 (C.fuel - D.np) s []
    (by rw [Nat.zero_add, hnp]; rfl)
  rw [List.take_zero, op_nil, ← hF] at hwalk
  obtain ⟨is, s1, h1, h2, h3, h4, h5, h6⟩ := typeWalk_indices C hW K (.sort T.level) (fun _ _ h => Expr.noConfusion h)
    T.idx K.params (C.fuel - D.np) K.np s [] (Nat.le_sub_of_add_le (by rw [Nat.add_comm]; exact hfuel)) (Nat.le_refl _)
  rw [hnp] at h1
  have hmaj := op_appRefs K.params is T.name K.lvls
  rw [h5, hP] at hmaj
  -- the walk
  have hw : typeWalk C K C.fuel 0 s (C.whnf s.lctx (encT D T).type) [] = some ((is, op (K.params ++ is) (.sort T.level)), s1) := by
    rw [hW]; show typeWalk C K C.fuel 0 s (D.indType T) [] = _
    rw [DeclD.indType, hwalk, hnp]; simpa using h1
  obtain ⟨s2, hs2def⟩ : ∃ s2, s2 = (mkLocal s1 (mkAppN (mkAppN (.const T.name K.lvls) (fvars K.params)) (fvars is))).2 :=
    ⟨_, rfl⟩
  have hs2 : Ext s1 s2 := by rw [hs2def]; exact ext_mkLocal _ _
  have ht : Has s2 s1.next (op (K.params ++ is) (majorD D T)) := by
    have := has_mkLocal s1 (mkAppN (mkAppN (.const T.name K.lvls) (fvars K.params)) (fvars is))
    have e : cta (mkAppN (mkAppN (.const T.name K.lvls) (fvars K.params)) (fvars is)) =
        op (K.params ++ is) (mkAppN (.const T.name K.lvls) (bvars T.idx.length D.np ++ bvars 0 T.idx.length)) := by
      rw [hmaj, cta_op, cta_mkAppN_const (hD.annot T hT)]
    rw [e, ← hs2def] at this
    rw [majorD, ← hl]; exact this
  have hn1 : s1.next = s.next + T.idx.length := by rw [h6, h5]
  -- closing the motive's type
  have hlt1 : ∀ y ∈ K.params ++ is, y < s1.next := by
    intro y hy
    rcases List.mem_append.1 hy with hy | hy
    · exact Nat.lt_of_lt_of_le (hlt y hy) h2.1
    · exact (h4.2 y hy).2
  have hc1 := close false s2 (K.params ++ is) [s1.next] [majorD D T] (.sort elim) ⟨ht, trivial⟩
    (List.nodup_cons.2 ⟨List.not_mem_nil, List.nodup_nil⟩)
    (fun x hx hxL => by rw [List.mem_singleton.1 hx] at hxL; exact Nat.lt_irrefl _ (hlt1 _ hxL))
    ⟨by rw [List.length_append, hP, h5]; exact good_majorD D T, trivial⟩ (good_sort _ _)
  rw [op_sort] at hc1
  have hgidx := goodTel_cta (hD.idx T hT)
  have hc2 := close false s2 K.params is (T.idx.map cta) (binds false [majorD D T] (.sort elim)) (h3.ext hs2) h4.nodup
    (fr_lt h4 hlt) (by rw [hP]; exact hgidx)
    (by
      rw [hP, h5]
      exact good_binds false (ts := [majorD D T]) ⟨good_majorD D T, trivial⟩ (good_sort _ _))
  have hmot : binds false (T.idx.map cta) (binds false [majorD D T] (.sort elim)) = D.motiveTy elim T := by
    rw [binds_false, binds_false]; rfl
  rw [hmot] at hc2
  have hfr : Fr s.next (s.next + T.idx.length) is := by
    rw [← hn1]; exact h4.mono (Nat.le_refl _) (Nat.le_refl _)
  refine ⟨is, (mkLocal s2 (op K.params (D.motiveTy elim T))).2, ?_, ?_, ?_, hfr, h5, ?_, ?_, ?_⟩
  · simp only [mkInfo]
    rw [hw]
    simp only [mkPi, mkLocal_fst, encT]
    have e2 : mkBinding false false s2.lctx is (mkBinding false false s2.lctx [s1.next] (Expr.sort elim)) =
        op K.params (D.motiveTy elim T) := by rw [hc1, hc2]
    have hs2n : s2.next = s.next + T.idx.length + 1 := by rw [hs2def, mkLocal_next, hn1]
    rw [← hs2def, e2, hs2n, hn1]
  · exact ext_trans h2 (ext_trans hs2 (ext_mkLocal _ _))
  · rw [mkLocal_next, hs2def, mkLocal_next, hn1]
  · exact (h3.ext hs2).ext (ext_mkLocal _ _)
  · rw [← hn1]; exact ht.ext (ext_mkLocal _ _)
  · have := has_mkLocal s2 (op K.params (D.motiveTy elim T))
    rw [cta_op] at this
    have hc : cta (D.motiveTy elim T) = D.motiveTy elim T := by
      unfold DeclD.motiveTy
      cases T.idx.map cta <;> rfl
    rw [hc, show s2.next = s.next + T.idx.length + 1 by rw [hs2def, mkLocal_next, hn1]] at this
    exact this

/-- What `mk_rec_infos`' first loop leaves, type by type: the indices, major premise and motive of
each type, allocated in order from `lo`, below `hi`, declared with their documented types. -/
def InfosOK (D : DeclD) (elim : Level) (P : List Nat) (s : St) (hi : Nat) : Nat → List TypeD → List Info → Prop
  | lo, [], [] => lo ≤ hi
  | lo, T :: Ts, i :: is =>
    i.C = lo + T.idx.length + 1 ∧ i.major = lo + T.idx.length ∧ Fr lo (lo + T.idx.length) i.indices ∧
    i.indices.length = T.idx.length ∧ Tel s P i.indices (T.idx.map cta) ∧
    Has s i.major (op (P ++ i.indices) (majorD D T)) ∧ Has s i.C (op P (D.motiveTy elim T)) ∧
    InfosOK D elim P s hi (lo + T.idx.length + 2) Ts is
  | _, _, _ => False

theorem InfosOK.ext {D : DeclD} {elim : Level} {P : List Nat} {s s' : St} {hi : Nat} (he : Ext s s') :
    ∀ {lo : Nat} {Ts : List TypeD} {is : List Info}, InfosOK D elim P s hi lo Ts is → InfosOK D elim P s' hi lo Ts is
  | _, [], [], h => h
  | _, [], _ :: _, h => h.elim
  | _, _ :: _, [], h => h.elim
  | _, _ :: _, _ :: _, h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1.ext he, h.2.2.2.2.2.1.ext he,
      h.2.2.2.2.2.2.1.ext he, InfosOK.ext he h.2.2.2.2.2.2.2⟩

theorem InfosOK.lo_le {D : DeclD} {elim : Level} {P : List Nat} {s : St} {hi : Nat} :
    ∀ {lo : Nat} {Ts : List TypeD} {is : List Info}, InfosOK D elim P s hi lo Ts is → lo ≤ hi
  | _, [], [], h => h
  | _, [], _ :: _, h => h.elim
  | _, _ :: _, [], h => h.elim
  | lo, T :: _, _ :: _, h => Nat.le_trans (Nat.le_add_right lo (T.idx.length + 2))
      (by rw [← Nat.add_assoc]; exact InfosOK.lo_le h.2.2.2.2.2.2.2)

theorem mkInfos_spec (C : Cfg) (hW : ∀ Γ e, C.whnf Γ e = e) (D : DeclD) (hD : WF C D) (K : Fixed)
    (hP : K.params.length = D.np) (hnp : K.np = D.np) (hl : K.lvls = D.lvls) (elim : Level) :
    ∀ (Ts : List TypeD), (∀ T ∈ Ts, T ∈ D.types) → ∀ (s : St), (∀ y ∈ K.params, y < s.next) →
    ∃ infos s', mkInfos C K elim (Ts.map (encT D)) s = some (infos, s') ∧ Ext s s' ∧
      InfosOK D elim K.params s' s'.next s.next Ts infos
  | [], _, s, _ => ⟨[], s, rfl, ext_refl s, Nat.le_refl _⟩
  | T :: Ts, hTs, s, hlt => by
    obtain ⟨is, s1, h1, h2, h3, h4, h5, h6, h7, h8⟩ := mkInfo_spec C hW D hD K hP hnp hl elim T (hTs T (.head _)) s hlt
    obtain ⟨infos, s', h1', h2', h3'⟩ := mkInfos_spec C hW D hD K hP hnp hl elim Ts (fun T h => hTs T (.tail _ h)) s1
      (lt_mono hlt h2.1)
    refine ⟨⟨s.next + T.idx.length + 1, is, s.next + T.idx.length⟩ :: infos, s', ?_, ext_trans h2 h2', ⟨rfl, rfl, h4, h5, h6.ext h2', h7.ext h2', h8.ext h2', ?_⟩⟩
    · simp only [List.map_cons, mkInfos]
      rw [h1]; simp only; rw [h1']
    · rw [h3] at h3'; exact h3'

/-! ## `mk_rec_infos`, second loop: inductive hypotheses and minor premises -/

theorem len_drop {α : Type} : ∀ (l : List α) (n : Nat), (l.drop n).length = l.length - n
  | [], 0 => rfl
  | [], _ + 1 => (Nat.zero_sub _).symm
  | _ :: _, 0 => rfl
  | _ :: l, n + 1 => by rw [List.drop_succ_cons, len_drop l n, List.length_cons, Nat.add_sub_add_right]

/-- A recursive field's telescope, moved past the block `CM` after the parameters and past the
fields after it, opened over the full context, is the telescope opened over its own context. -/
theorem op_tr (P CM bu L : List Nat) (f : Nat) (hf : f ≤ bu.length) (e : Expr) :
    op (P ++ CM ++ bu ++ L) (sh L.length (bu.length - f) (sh (f + L.length) CM.length e)) =
      op (P ++ bu.take f ++ L) e := by
  have e1 : P ++ CM ++ bu ++ L = (P ++ CM ++ bu.take f) ++ bu.drop f ++ L := by
    conv => lhs; rw [← List.take_append_drop f bu]
    simp only [List.append_assoc]
  rw [e1, op_sh _ (bu.drop f) L _ rfl (by rw [len_drop])]
  have e2 : P ++ CM ++ bu.take f ++ L = P ++ CM ++ (bu.take f ++ L) := by simp only [List.append_assoc]
  rw [e2, op_sh P CM _ _ (by rw [List.length_append, len_take _ _ hf]) rfl, List.append_assoc]

theorem arith_tr {np n nf f q : Nat} (hf : f ≤ nf) : np + f + q + n + (nf - f) = np + n + nf + q := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hf
  rw [Nat.add_sub_cancel_left]; simp +arith

theorem good_tr {np n nf f q : Nat} (hf : f ≤ nf) {e : Expr} (he : Good (np + f + q) e) :
    Good (np + n + nf + q) (sh q (nf - f) (sh (f + q) n e)) := by
  have := good_sh (good_sh he (f + q) n) q (nf - f)
  rwa [arith_tr hf] at this

theorem sub_one_sub_lt' {n k : Nat} (h : k < n) : n - 1 - k < n := Formalization.Kernel.DeBruijn.sub_one_sub_lt h

theorem cta_pis_head {b : Expr} (hb : ∀ n ls, getAppFn b ≠ .const n ls) : ∀ (Ts : List Expr), cta (pis Ts b) = pis Ts b
  | [] => cta_of_head b (fun n ls h => absurd h (hb n ls))
  | _ :: _ => rfl

/-- `cta` leaves a recursive field's type alone. -/
theorem cta_rec {C : Cfg} {D : DeclD} (hD : WF C D) {f : Nat} {B : Expr} {ys : List Expr} {k : Nat} {is : List Expr}
    (h : D.recShape f B = some (ys, k, is)) (hB : Good (D.np + f) B) : cta B = B := by
  obtain ⟨_, _, _, ⟨T, hT, hhead⟩, _⟩ := recShape_facts h hB
  refine cta_of_head B (fun n ls hn => ?_)
  cases B with
  | pi d b => cases hn
  | _ =>
    rw [show stripPis _ = ([], _) from rfl] at hhead
    rw [hhead] at hn
    cases hn
    exact hD.annot T hT

theorem nth_map_cta (F : List Expr) (f : Nat) : nth (.bvar 0) (F.map cta) f = cta (nth (.bvar 0) F f) := by
  induction F generalizing f with
  | nil => rfl
  | cons a F ih => cases f with
    | zero => rfl
    | succ f => exact ih f

theorem inferFVar_has {s : St} {x : Nat} {T : Expr} (h : Has s x T) : inferFVar s.lctx x = some T := by
  rw [inferFVar, h.2]

/-- `u_i_ty := whnf(infer_type(u_i))`, its telescope and `get_I_indices`, for a recursive field. -/
theorem ihHead_spec (C : Cfg) (hW : ∀ Γ e, C.whnf Γ e = e) {D : DeclD} (hD : WF C D) {K : Fixed} (hK : Rel K D)
    (F : List Expr) (hF : GoodTel D.np F) (hFf : ∀ B ∈ F, (stripPis B).1.length ≤ C.fuel)
    (bu : List Nat) (s : St) (hbu : Tel s K.params bu (F.map cta))
    (hnd : (K.params ++ bu).Nodup) (hlt : ∀ y ∈ K.params ++ bu, y < s.next)
    {f : Nat} (hf : f < F.length) {ys : List Expr} {k : Nat} {is : List Expr}
    (hr : D.recShape f (nth (.bvar 0) F f) = some (ys, k, is)) :
    ∃ xs s1, ihHead C K s (nth 0 bu f) = some ((xs, k, is.map (op (K.params ++ bu.take f ++ xs))), s1) ∧
      Ext s s1 ∧ Fr s.next s1.next xs ∧ Tel s1 (K.params ++ bu.take f) xs (ys.map cta) ∧ xs.length = ys.length := by
  obtain ⟨hlen, hhas⟩ := tel_nth hbu
  have hf' : f < bu.length := by rw [hlen, len_map]; exact hf
  have hB : Good (D.np + f) (nth (.bvar 0) F f) := goodTel_nth hF f hf
  obtain ⟨hys, hv, _, _, _, _, _⟩ := recShape_facts hr hB
  have hinf := inferFVar_has (hhas f hf')
  rw [nth_map_cta, cta_rec hD hr hB] at hinf
  have hpis := pis_stripPis (nth (.bvar 0) F f)
  rw [← hys] at hpis
  have hfuel : ys.length ≤ C.fuel := by
    rw [hys]; exact hFf _ (Formalization.Kernel.DeBruijn.mem_nth _ F f hf)
  obtain ⟨xs, s1, h1, h2, h3, h4, h5, _⟩ := ihWalk_spec C hW _ (stripPis_notPi _) ys (K.params ++ bu.take f)
    C.fuel s [] hfuel
  refine ⟨xs, s1, ?_, h2, h4, h3, h5⟩
  have hgB := good_stripPis hB
  have hnd2 : (K.params ++ (bu.take f ++ xs)).Nodup := by
    rw [← List.append_assoc]
    refine nodup_append_fresh ?_ (fun y hy => hlt y ?_) h4
    · exact List.Nodup.sublist (List.Sublist.append_left (List.take_sublist f bu) _) hnd
    · rcases List.mem_append.1 hy with hy | hy
      · exact List.mem_append_left _ hy
      · exact List.mem_append_right _ (List.mem_of_mem_take hy)
  have hgi := getIIndices_op hK (bu.take f ++ xs) hnd2 _ hgB.2.2
  rw [List.length_append, len_take _ _ (Nat.le_of_lt hf'), h5, hv] at hgi
  have hw : ihWalk C C.fuel s (op (K.params ++ bu.take f) (nth (.bvar 0) F f)) [] =
      some ((xs, op (K.params ++ bu.take f ++ xs) (stripPis (nth (.bvar 0) F f)).2), s1) := by
    conv => lhs; rw [← hpis]
    rw [h1, List.nil_append]
  rw [ihHead, hinf]
  simp only
  rw [hW, hw]
  simp only
  rw [List.append_assoc, hgi]
  rfl

theorem lt_of_lt_add {x n : Nat} (h : x < n) {A B : Nat} (hB : A + n ≤ B) : A + x < B :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_left h A) hB

theorem disj_fresh {L xs : List Nat} {lo hi : Nat} (hL : ∀ y ∈ L, y < lo) (hx : Fr lo hi xs) : ∀ x ∈ xs, x ∉ L :=
  fr_lt hx hL

/-- The type of the inductive-hypothesis variable `mk_rec_infos` builds for a recursive field. -/
theorem ihTy_close (P Cs bu xs : List Nat) (s1 : St) {np : Nat} (hP : P.length = np) (D : DeclD)
    {f : Nat} {ys : List Expr} {k : Nat} {is : List Expr} (hf : f < bu.length) (hk : k < Cs.length)
    (htel : Tel s1 (P ++ bu.take f) xs (ys.map cta)) (hxs : xs.length = ys.length)
    (hnd : xs.Nodup) (hdis : ∀ x ∈ xs, x ∉ P ++ Cs ++ bu)
    (hys : GoodTel (np + f) ys) (his : ∀ e ∈ is, Good (np + f + ys.length) e) :
    mkPi s1 xs (.app (mkAppN (.fvar (nth 0 Cs k)) (is.map (op (P ++ bu.take f ++ xs))))
        (mkAppN (.fvar (nth 0 bu f)) (fvars xs))) =
      op (P ++ Cs ++ bu) (DeclD.ihTy Cs.length bu.length (f, ys, k, is)) := by
  have hb : Expr.app (mkAppN (.fvar (nth 0 Cs k)) (is.map (op (P ++ bu.take f ++ xs))))
        (mkAppN (.fvar (nth 0 bu f)) (fvars xs)) =
      op (P ++ Cs ++ bu ++ xs) (.app (mkAppN (.bvar (bu.length + ys.length + (Cs.length - 1 - k)))
          (is.map (fun e => sh ys.length (bu.length - f) (sh (f + ys.length) Cs.length e))))
        (mkAppN (.bvar (ys.length + (bu.length - 1 - f))) (bvars 0 ys.length))) := by
    rw [op_app, op_mkAppN, op_mkAppN, List.map_map]
    congr 1
    · congr 1
      · rw [List.append_assoc (P ++ Cs) bu xs,
          op_ref P Cs (bu ++ xs) hk (by rw [List.length_append, hxs])]
      · refine List.map_congr_left (fun e _ => ?_)
        show _ = op (P ++ Cs ++ bu ++ xs) (sh ys.length (bu.length - f) (sh (f + ys.length) Cs.length e))
        rw [← hxs, op_tr P Cs bu xs f (Nat.le_of_lt hf) e]
    · congr 1
      · rw [op_ref (P ++ Cs) bu xs hf (by rw [hxs])]
      · rw [show P ++ Cs ++ bu ++ xs = P ++ Cs ++ bu ++ xs ++ [] by simp,
          op_bvars [] (P ++ Cs ++ bu) xs (k := 0) (a := ys.length) hxs.symm rfl]
  have ht' := tel_map0 s1 (P ++ bu.take f) (P ++ Cs ++ bu)
    (fun q e => sh q (bu.length - f) (sh (f + q) Cs.length e))
    (fun L U => op_tr P Cs bu L f (Nat.le_of_lt hf) U) xs (ys.map cta) htel
  have hlen3 : (P ++ Cs ++ bu).length = np + Cs.length + bu.length := by simp [hP, Nat.add_assoc]
  have hc := close false s1 (P ++ Cs ++ bu) xs _
    (.app (mkAppN (.bvar (bu.length + ys.length + (Cs.length - 1 - k)))
          (is.map (fun e => sh ys.length (bu.length - f) (sh (f + ys.length) Cs.length e))))
        (mkAppN (.bvar (ys.length + (bu.length - 1 - f))) (bvars 0 ys.length))) ht' hnd hdis
    (by
      rw [hlen3]
      refine goodTel_mapFrom _ (goodTel_cta hys) (fun q e he => ?_)
      rw [Nat.zero_add]; exact good_tr (Nat.le_of_lt hf) he)
    (by
      rw [hlen3, hxs]
      refine good_app (good_mkAppN (good_bvar ?_) (fun e he => ?_)) (good_mkAppN (good_bvar ?_) (fun e he => ?_))
      · exact lt_of_lt_add (sub_one_sub_lt' hk) (by simp +arith)
      · obtain ⟨e', he', rfl⟩ := List.mem_map.1 he
        exact good_tr (Nat.le_of_lt hf) (his e' he')
      · exact lt_of_lt_add (sub_one_sub_lt' hf) (by simp +arith)
      · exact good_bvars (by simp +arith) e he)
  rw [mkPi, hb, hc, binds_false]
  rfl

theorem recFields_mem (D : DeclD) : ∀ (Fs : List Expr) (f0 : Nat) (h : Nat × List Expr × Nat × List Expr),
    h ∈ D.recFields f0 Fs → f0 ≤ h.1 ∧ h.1 < f0 + Fs.length ∧ D.recShape h.1 (nth (.bvar 0) Fs (h.1 - f0)) = some h.2
  | [], _, _, hm => absurd hm List.not_mem_nil
  | B :: Fs, f0, h, hm => by
      simp only [DeclD.recFields] at hm
      split at hm
      · next ys k is hr =>
        rcases List.mem_cons.1 hm with rfl | hm
        · refine ⟨Nat.le_refl _, Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (by simp +arith), ?_⟩
          rw [Nat.sub_self]; exact hr
        · obtain ⟨h1, h2, h3⟩ := recFields_mem D Fs (f0 + 1) h hm
          refine ⟨Nat.le_of_succ_le h1, by simpa [Nat.add_assoc, Nat.add_comm 1] using h2, ?_⟩
          obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le h1
          rw [hd, Nat.add_sub_cancel_left] at h3
          rw [hd, show f0 + 1 + d - f0 = d + 1 by rw [Nat.add_assoc, Nat.add_sub_cancel_left, Nat.add_comm]]
          exact h3
      · obtain ⟨h1, h2, h3⟩ := recFields_mem D Fs (f0 + 1) h hm
        refine ⟨Nat.le_of_succ_le h1, by simpa [Nat.add_assoc, Nat.add_comm 1] using h2, ?_⟩
        obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le h1
        rw [hd, Nat.add_sub_cancel_left] at h3
        rw [hd, show f0 + 1 + d - f0 = d + 1 by rw [Nat.add_assoc, Nat.add_sub_cancel_left, Nat.add_comm]]
        exact h3

theorem getAppFn_ihTy_body (n nf : Nat) (h : Nat × List Expr × Nat × List Expr) :
    ∀ nn ls, getAppFn (.app (mkAppN (.bvar (nf + h.2.1.length + (n - 1 - h.2.2.1)))
        (h.2.2.2.map (fun e => sh h.2.1.length (nf - h.1) (sh (h.1 + h.2.1.length) n e))))
      (mkAppN (.bvar (h.2.1.length + (nf - 1 - h.1))) (bvars 0 h.2.1.length))) ≠ .const nn ls := by
  intro nn ls hc
  rw [getAppFn_app, getAppFn_mkAppN] at hc
  cases hc

theorem cta_ihTy (n nf : Nat) (h : Nat × List Expr × Nat × List Expr) : cta (DeclD.ihTy n nf h) = DeclD.ihTy n nf h :=
  cta_pis_head (getAppFn_ihTy_body n nf h) _

/-- The `v` loop of `mk_rec_infos`: one hypothesis per recursive field, declared with its type. -/
theorem mkIHs_spec (C : Cfg) (hW : ∀ Γ e, C.whnf Γ e = e) {D : DeclD} (hD : WF C D) {K : Fixed} (hK : Rel K D)
    (Cs : List Nat) (F : List Expr) (hF : GoodTel D.np F) (hFf : ∀ B ∈ F, (stripPis B).1.length ≤ C.fuel)
    (bu : List Nat) (hbuF : bu.length = F.length) (hnd : (K.params ++ bu).Nodup) :
    ∀ (hs : List (Nat × List Expr × Nat × List Expr)) (s : St) (pre : List Nat),
      (∀ h ∈ hs, h.1 < F.length ∧ D.recShape h.1 (nth (.bvar 0) F h.1) = some h.2 ∧ h.2.2.1 < Cs.length) →
      Tel s K.params bu (F.map cta) → (∀ y ∈ K.params ++ Cs ++ bu, y < s.next) →
    ∃ v s', mkIHs C K Cs s (hs.map (fun h => nth 0 bu h.1)) = some (v, s') ∧ Ext s s' ∧
      Fr s.next s'.next v ∧ v.length = hs.length ∧
      Tel s' (K.params ++ Cs ++ bu ++ pre) v (DeclD.ihTys Cs.length bu.length pre.length hs)
  | [], s, _, _, _, _ => ⟨[], s, rfl, ext_refl s, fr_nil _ _, rfl, trivial⟩
  | ⟨f, ys, k, is⟩ :: hs, s, pre, hhs, htel, hlt => by
    obtain ⟨hf, hr, hk⟩ := hhs _ (.head _)
    have hlt' : ∀ y ∈ K.params ++ bu, y < s.next := fun y hy => hlt y (by
      rcases List.mem_append.1 hy with hy | hy
      · exact List.mem_append_left _ (List.mem_append_left _ hy)
      · exact List.mem_append_right _ hy)
    obtain ⟨xs, s1, h1, h2, h3, h4, h5⟩ := ihHead_spec C hW hD hK F hF hFf bu s htel hnd hlt' hf hr
    have hB : Good (D.np + f) (nth (.bvar 0) F f) := goodTel_nth hF f hf
    obtain ⟨hys, _, _, _, hgys, his, _⟩ := recShape_facts hr hB
    have hP : K.params.length = D.np := hK.plen
    have hcl := ihTy_close K.params Cs bu xs s1 hP D (hbuF ▸ hf) hk h4 h5 h3.nodup (fr_lt h3 hlt) hgys his
    let s2 := (mkLocal s1 (op (K.params ++ Cs ++ bu) (DeclD.ihTy Cs.length bu.length (f, ys, k, is)))).2
    have hs2 : Ext s1 s2 := ext_mkLocal _ _
    obtain ⟨v, s', h1', h2', h3', h4', h5'⟩ := mkIHs_spec C hW hD hK Cs F hF hFf bu hbuF hnd hs s2 (pre ++ [s1.next])
      (fun h hm => hhs h (.tail _ hm)) ((htel.ext h2).ext hs2) (lt_mono hlt (Nat.le_trans h2.1 hs2.1))
    refine ⟨s1.next :: v, s', ?_, ext_trans h2 (ext_trans hs2 h2'), ?_, congrArg (· + 1) h4', ⟨?_, ?_⟩⟩
    · simp only [List.map_cons, mkIHs]
      rw [h1]
      simp only
      rw [hcl, mkLocal_fst]
      rw [h1']
    · exact fr_cons rfl (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) h2'.1)
        (h3'.mono (Nat.le_trans (Nat.le_refl _) (Nat.le_of_eq (mkLocal_next _ _).symm)) (Nat.le_refl _)) |>.mono
        h2.1 (Nat.le_refl _)
    · have := has_mkLocal s1 (op (K.params ++ Cs ++ bu) (DeclD.ihTy Cs.length bu.length (f, ys, k, is)))
      rw [cta_op, cta_ihTy] at this
      rw [op_sh0 _ pre _ rfl]
      exact this.ext h2'
    · rw [List.length_append, List.length_singleton, ← List.append_assoc] at h5'; exact h5'

theorem goodTel_mem : ∀ {R : Nat} {l : List Expr}, GoodTel R l → ∀ B ∈ l, hasFVar B = false
  | _, [], _, _, hB => absurd hB List.not_mem_nil
  | _, _ :: _, h, B, hB => by
      rcases List.mem_cons.1 hB with rfl | hB
      · exact h.1.2
      · exact goodTel_mem h.2 B hB

theorem notPi_mkAppN_const (n : Name) (ls : List Level) : ∀ (as : List Expr), NotPi (mkAppN (.const n ls) as) := by
  intro as t b h
  have := congrArg getAppFn h
  rw [getAppFn_mkAppN] at this
  cases this

theorem pis_append (l l' : List Expr) (b : Expr) : pis (l ++ l') b = pis l (pis l' b) := by
  rw [← binds_false, binds_append, binds_false, binds_false]

theorem good_ihTy {np n nf : Nat} {h : Nat × List Expr × Nat × List Expr} (hf : h.1 < nf) (hk : h.2.2.1 < n)
    (hys : GoodTel (np + h.1) h.2.1) (his : ∀ e ∈ h.2.2.2, Good (np + h.1 + h.2.1.length) e) :
    Good (np + n + nf) (DeclD.ihTy n nf h) := by
  unfold DeclD.ihTy
  rw [← binds_false]
  refine good_binds false ?_ ?_
  · refine goodTel_mapFrom _ (goodTel_cta hys) (fun q e he => ?_)
    rw [Nat.zero_add]; exact good_tr (Nat.le_of_lt hf) he
  · rw [len_mapFrom, List.length_map]
    refine good_app (good_mkAppN (good_bvar ?_) (fun e he => ?_)) (good_mkAppN (good_bvar ?_) (fun e he => ?_))
    · exact lt_of_lt_add (sub_one_sub_lt' hk) (by simp +arith)
    · obtain ⟨e', he', rfl⟩ := List.mem_map.1 he
      exact good_tr (Nat.le_of_lt hf) (his e' he')
    · exact lt_of_lt_add (sub_one_sub_lt' hf) (by simp +arith)
    · exact good_bvars (by simp +arith) e he

theorem goodTel_ihTys (n nf B0 : Nat) : ∀ (hs : List (Nat × List Expr × Nat × List Expr)) (r : Nat),
    (∀ h ∈ hs, Good B0 (DeclD.ihTy n nf h)) → GoodTel (B0 + r) (DeclD.ihTys n nf r hs)
  | [], _, _ => trivial
  | h :: hs, r, hh => ⟨good_sh (hh h (.head _)) 0 r,
      by rw [Nat.add_assoc]; exact goodTel_ihTys n nf B0 hs (r + 1) (fun h hm => hh h (.tail _ hm))⟩

theorem len_ihTys (n nf : Nat) : ∀ (hs : List (Nat × List Expr × Nat × List Expr)) (r : Nat),
    (DeclD.ihTys n nf r hs).length = hs.length
  | [], _ => rfl
  | _ :: hs, r => congrArg (· + 1) (len_ihTys n nf hs (r + 1))

theorem minorBody_head (D : DeclD) (n j : Nat) (c : CtorD) (nf nR : Nat) :
    ∀ nn ls, getAppFn (Expr.app (mkAppN (.bvar (nf + nR + (n - 1 - j)))
        (c.res.map (fun e => sh 0 nR (sh nf n e))))
      (mkAppN (.const c.name D.lvls) (bvars (n + nf + nR) D.np ++ bvars nR nf))) ≠ .const nn ls := by
  intro nn ls hc
  rw [getAppFn_app, getAppFn_mkAppN] at hc
  cases hc

theorem cta_minorTy (D : DeclD) (n j : Nat) (c : CtorD) : cta (D.minorTy n j c) = D.minorTy n j c :=
  cta_pis_head (minorBody_head D n j c _ _) _

theorem recFields_ok {C : Cfg} {D : DeclD} (hD : WF C D) {F : List Expr} (hF : GoodTel D.np F) :
    ∀ h ∈ D.recFields 0 F, h.1 < F.length ∧ D.recShape h.1 (nth (.bvar 0) F h.1) = some h.2 ∧
      h.2.2.1 < D.types.length := by
  intro h hm
  obtain ⟨_, h2, h3⟩ := recFields_mem D F 0 h hm
  rw [Nat.zero_add] at h2
  rw [Nat.sub_zero] at h3
  refine ⟨h2, h3, ?_⟩
  exact (recShape_facts h3 (goodTel_nth hF _ h2)).2.2.1

/-- The minor premise of one constructor, declared with its documented type. -/
theorem mkMinor_spec (C : Cfg) (hW : ∀ Γ e, C.whnf Γ e = e) (hv : C.variant = .faithful) {D : DeclD} (hD : WF C D) {K : Fixed} (hK : Rel K D)
    (Cs : List Nat) (hCs : Cs.length = D.types.length) (hPnd : K.params.Nodup)
    (Tpre : List TypeD) (T : TypeD) (Tpost : List TypeD) (hTs : D.types = Tpre ++ T :: Tpost)
    (c : CtorD) (hc : c ∈ T.ctors) (s : St) (hlt : ∀ y ∈ K.params ++ Cs, y < s.next) :
    ∃ s', mkMinor C K Cs s (c.name, D.ctorType T c) = some (s'.next - 1, s') ∧ Ext s s' ∧
      s.next < s'.next ∧ Has s' (s'.next - 1) (op (K.params ++ Cs) (D.minorTy Cs.length Tpre.length c)) := by
  have hT : T ∈ D.types := by rw [hTs]; exact List.mem_append_right _ (.head _)
  have hP : K.params.length = D.np := hK.plen
  have hF := hD.fields T hT c hc
  have hfuel := hD.fuelC T hT c hc
  -- the constructor walk
  have hF' : C.fuel = (C.fuel - D.np) + D.params.length := (Nat.sub_add_cancel (Nat.le_trans (Nat.le_add_right _ _) hfuel)).symm
  have hwp := ctorWalk_params C K (hP.trans hK.np.symm) c.fields
    (mkAppN (.const T.name D.lvls) (bvars c.fields.length D.np ++ c.res)) D.params 0 (C.fuel - D.np) s [] []
    (by rw [Nat.zero_add, hK.np]; rfl)
  rw [List.take_zero, op_nil, ← hF'] at hwp
  have hlt0 : ∀ y ∈ K.params ++ [], y < s.next := by
    rw [List.append_nil]; exact fun y hy => hlt y (List.mem_append_left _ hy)
  obtain ⟨bu, s1, h1, h2, h3, h4, h5⟩ := ctorWalk_fields C hW hK _ (notPi_mkAppN_const _ _ _) c.fields
    (C.fuel - D.np) K.np s [] [] (Nat.le_sub_of_add_le (by rw [Nat.add_comm]; exact hfuel)) (Nat.le_refl _)
    (fun B hB => ⟨goodTel_mem hF B hB, hD.fuelF T hT c hc B hB⟩) (by rw [List.append_nil]; exact hPnd) hlt0
  simp only [List.append_nil, List.nil_append] at h1 h3
  have hbuF : bu.length = c.fields.length := by rw [h5]
  have hnd : (K.params ++ bu).Nodup := nodup_append_fresh hPnd (fun y hy => hlt y (List.mem_append_left _ hy)) h4
  -- the result's indices
  have hres := hD.res T hT c hc
  have hRg : Good (D.np + c.fields.length) (mkAppN (.const T.name D.lvls) (bvars c.fields.length D.np ++ c.res)) := by
    refine good_mkAppN (good_const _ _ _) (fun e he => ?_)
    rcases List.mem_append.1 he with he | he
    · exact good_bvars (Nat.le_of_eq (Nat.add_comm _ _)) e he
    · exact (hres e he).1
  have hgi := getIIndices_op hK bu hnd _ hRg.2
  have hinds : D.inds = Tpre.map (fun T => (T.name, T.idx.length)) ++ (T.name, c.res.length) ::
      Tpost.map (fun T => (T.name, T.idx.length)) := by
    rw [DeclD.inds, hTs, List.map_append, List.map_cons, hD.resLen T hT c hc]
  have hpre : ∀ p ∈ Tpre.map (fun T => (T.name, T.idx.length)), p.1 ≠ T.name := by
    intro p hp heq
    obtain ⟨T', hT', rfl⟩ := List.mem_map.1 hp
    have hnodup := hD.names
    rw [DeclD.names, hTs, List.map_append, List.map_cons, List.nodup_append] at hnodup
    exact hnodup.2.2 _ (List.mem_map_of_mem hT') _ (.head _) heq
  rw [hbuF, hinds, validD_ctor D T.name c.fields.length c.res (fun e he => (hres e he).2) _ _ 0 hpre,
    List.length_map, Nat.zero_add] at hgi
  -- the hypotheses
  have hok := recFields_ok hD hF
  obtain ⟨v, s2, h1', h2', h3', h4', h5'⟩ := mkIHs_spec C hW hD hK Cs c.fields hF (hD.fuelF T hT c hc) bu hbuF hnd
    (D.recFields 0 c.fields) s1 [] (fun h hm => by rw [hCs]; exact hok h hm) h3
    (by
      intro y hy
      rcases List.mem_append.1 hy with hy | hy
      · exact Nat.lt_of_lt_of_le (hlt y hy) h2.1
      · exact (h4.2 y hy).2)
  simp only [List.append_nil, List.length_nil] at h5'
  -- the conclusion's body
  have hj : Tpre.length < Cs.length := by
    rw [hCs, hTs, List.length_append, List.length_cons]; exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (by simp +arith)
  obtain ⟨bodyM, hbM⟩ : ∃ b, b = Expr.app (mkAppN (.bvar (c.fields.length + (D.recFields 0 c.fields).length +
          (Cs.length - 1 - Tpre.length))) (c.res.map (fun e => sh 0 (D.recFields 0 c.fields).length (sh c.fields.length Cs.length e))))
        (mkAppN (.const c.name D.lvls) (bvars (Cs.length + c.fields.length + (D.recFields 0 c.fields).length) D.np ++
          bvars (D.recFields 0 c.fields).length c.fields.length)) := ⟨_, rfl⟩
  have hbody : Expr.app (mkAppN (.fvar (nth 0 Cs Tpre.length)) (c.res.map (op (K.params ++ bu))))
        (mkAppN (mkAppN (.const c.name K.lvls) (fvars K.params)) (fvars bu)) =
      op (K.params ++ Cs ++ bu ++ v) bodyM := by
    rw [hbM, op_app, op_mkAppN, op_mkAppN, op_const, List.map_map, List.map_append, mkAppN_append, hK.lvls]
    congr 1
    · congr 1
      · rw [List.append_assoc (K.params ++ Cs) bu v, op_ref K.params Cs (bu ++ v) hj
          (by rw [List.length_append, hbuF, h4'])]
      · refine List.map_congr_left (fun e _ => ?_)
        show _ = op (K.params ++ Cs ++ bu ++ v) (sh 0 (D.recFields 0 c.fields).length (sh c.fields.length Cs.length e))
        rw [op_sh0 _ v _ h4'.symm, op_sh K.params Cs bu e hbuF.symm rfl]
    · congr 1
      · rw [show K.params ++ Cs ++ bu ++ v = [] ++ K.params ++ (Cs ++ bu ++ v) by simp,
          op_bvars (Cs ++ bu ++ v) [] K.params hP.symm (by simp [hbuF, h4', Nat.add_assoc])]
      · rw [op_bvars v (K.params ++ Cs) bu hbuF.symm h4'.symm]
  -- closing
  have hgfs : GoodTel D.np (c.fields.map cta) := goodTel_cta hF
  have hlenPC : (K.params ++ Cs).length = D.np + Cs.length := by rw [List.length_append, hP]
  have hgih : ∀ h ∈ D.recFields 0 c.fields, Good (D.np + Cs.length + c.fields.length) (DeclD.ihTy Cs.length c.fields.length h) := by
    intro h hm
    obtain ⟨hf, hr, hk⟩ := hok h hm
    obtain ⟨_, _, _, _, hgys, his, _⟩ := recShape_facts hr (goodTel_nth hF _ hf)
    exact good_ihTy hf (hCs ▸ hk) hgys his
  have hgihs : GoodTel (D.np + Cs.length + c.fields.length) (DeclD.ihTys Cs.length c.fields.length 0 (D.recFields 0 c.fields)) := by
    have := goodTel_ihTys Cs.length c.fields.length (D.np + Cs.length + c.fields.length) _ 0 hgih
    simpa using this
  have hgb : Good (D.np + Cs.length + c.fields.length + (D.recFields 0 c.fields).length) bodyM := by
    rw [hbM]
    refine good_app (good_mkAppN (good_bvar ?_) (fun e he => ?_)) (good_mkAppN (good_const _ _ _) (fun e he => ?_))
    · exact lt_of_lt_add (sub_one_sub_lt' hj) (by simp +arith)
    · obtain ⟨e', he', rfl⟩ := List.mem_map.1 he
      have := good_sh (good_sh (hres e' he').1 c.fields.length Cs.length) 0 (D.recFields 0 c.fields).length
      exact this.mono (by simp +arith)
    · rcases List.mem_append.1 he with he | he
      · exact good_bvars (by simp +arith) e he
      · exact good_bvars (by simp +arith) e he
  have hlt1 : ∀ y ∈ K.params ++ Cs ++ bu, y < s1.next := by
    intro y hy
    rcases List.mem_append.1 hy with hy | hy
    · exact Nat.lt_of_lt_of_le (hlt y hy) h2.1
    · exact (h4.2 y hy).2
  have hci := close false s2 (K.params ++ Cs ++ bu) v _ bodyM (by rw [hbuF] at h5'; exact h5') h3'.nodup
    (fr_lt h3' hlt1)
    (by rw [List.length_append, hlenPC, hbuF]; exact hgihs)
    (by rw [List.length_append, hlenPC, hbuF, h4']; exact hgb)
  have hco := close false s2 (K.params ++ Cs) bu (mapFrom (fun q e => sh q Cs.length e) 0 (c.fields.map cta))
    (binds false (DeclD.ihTys Cs.length c.fields.length 0 (D.recFields 0 c.fields)) bodyM)
    (tel_map0 s2 K.params (K.params ++ Cs) (fun q e => sh q Cs.length e) (fun L U => op_sh K.params Cs L U rfl rfl)
      bu _ (h3.ext h2'))
    h4.nodup (fr_lt h4 hlt)
    (by
      rw [hlenPC]
      refine goodTel_mapFrom _ hgfs (fun q e he => ?_)
      rw [Nat.zero_add]
      exact (good_sh he q Cs.length).mono (by simp +arith))
    (by
      rw [hlenPC, hbuF]
      refine good_binds false hgihs ?_
      rw [len_ihTys]; exact hgb)
  have hmin : mkPi s2 bu (mkPi s2 v (Expr.app (mkAppN (.fvar (nth 0 Cs Tpre.length)) (c.res.map (op (K.params ++ bu))))
        (mkAppN (mkAppN (.const c.name K.lvls) (fvars K.params)) (fvars bu)))) =
      op (K.params ++ Cs) (D.minorTy Cs.length Tpre.length c) := by
    rw [mkPi, mkPi, hbody, hci, hco, binds_false, binds_false, ← pis_append, hbM]
    rfl
  refine ⟨(mkLocal s2 (op (K.params ++ Cs) (D.minorTy Cs.length Tpre.length c))).2, ?_, ?_, ?_, ?_⟩
  · simp only [mkMinor]
    rw [show D.ctorType T c = pis (D.params ++ c.fields) (mkAppN (.const T.name D.lvls)
      (bvars c.fields.length D.np ++ c.res)) from rfl, hwp, h1]
    simp only [List.length_nil]
    rw [hgi]
    try simp only
    rw [hv]
    try simp only
    rw [h1']
    simp only [Option.map]
    rw [hmin, mkLocal_next, Nat.add_sub_cancel]
    rfl
  · exact ext_trans h2 (ext_trans h2' (ext_mkLocal _ _))
  · rw [mkLocal_next]; exact Nat.lt_succ_of_le (Nat.le_trans h2.1 h2'.1)
  · have := has_mkLocal s2 (op (K.params ++ Cs) (D.minorTy Cs.length Tpre.length c))
    rw [cta_op, cta_minorTy] at this
    rw [mkLocal_next, Nat.add_sub_cancel]; exact this

theorem fr_cons' {lo hi x : Nat} {xs : List Nat} (hx : lo ≤ x) (hxh : x < hi) (h : Fr (x + 1) hi xs) :
    Fr lo hi (x :: xs) :=
  (fr_cons rfl hxh h).mono hx (Nat.le_refl _)

theorem tel_append {s : St} : ∀ {ctx xs ys : List Nat} {Us Vs : List Expr},
    Tel s ctx xs Us → Tel s (ctx ++ xs) ys Vs → Tel s ctx (xs ++ ys) (Us ++ Vs)
  | _, [], _, [], _, _, h => by simpa using h
  | _, [], _, _ :: _, _, h, _ => h.elim
  | _, _ :: _, _, [], _, h, _ => h.elim
  | ctx, x :: xs, ys, U :: Us, Vs, h, h' => ⟨h.1, tel_append h.2 (by simpa [List.append_assoc] using h')⟩

theorem minors_append (D : DeclD) (n : Nat) : ∀ (l l' : List (Nat × CtorD)) (m : Nat),
    D.minors n m (l ++ l') = D.minors n m l ++ D.minors n (m + l.length) l'
  | [], l', m => by simp [DeclD.minors]
  | (j, c) :: l, l', m => by
      simp only [List.cons_append, DeclD.minors, List.length_cons]
      rw [minors_append D n l l' (m + 1), Nat.add_assoc, Nat.add_comm 1]

/-- The minor premises of one type's constructors. -/
theorem mkMinors_spec (C : Cfg) (hW : ∀ Γ e, C.whnf Γ e = e) (hv : C.variant = .faithful) {D : DeclD} (hD : WF C D)
    {K : Fixed} (hK : Rel K D) (Cs : List Nat) (hCs : Cs.length = D.types.length) (hPnd : K.params.Nodup)
    (Tpre : List TypeD) (T : TypeD) (Tpost : List TypeD) (hTs : D.types = Tpre ++ T :: Tpost) :
    ∀ (cs : List CtorD), (∀ c ∈ cs, c ∈ T.ctors) → ∀ (s : St) (pre : List Nat), (∀ y ∈ K.params ++ Cs, y < s.next) →
    ∃ ms s', mkMinors C K Cs s (cs.map (fun c => (c.name, D.ctorType T c))) = some (ms, s') ∧ Ext s s' ∧
      Fr s.next s'.next ms ∧ ms.length = cs.length ∧
      Tel s' (K.params ++ Cs ++ pre) ms (D.minors Cs.length pre.length (cs.map (fun c => (Tpre.length, c))))
  | [], _, s, _, _ => ⟨[], s, rfl, ext_refl s, fr_nil _ _, rfl, trivial⟩
  | c :: cs, hcs, s, pre, hlt => by
    obtain ⟨s1, h1, h2, h3, h4⟩ := mkMinor_spec C hW hv hD hK Cs hCs hPnd Tpre T Tpost hTs c (hcs c (.head _)) s hlt
    obtain ⟨ms, s', h1', h2', h3', h4', h5'⟩ := mkMinors_spec C hW hv hD hK Cs hCs hPnd Tpre T Tpost hTs cs
      (fun c h => hcs c (.tail _ h)) s1 (pre ++ [s1.next - 1]) (lt_mono hlt h2.1)
    have hm : s1.next - 1 + 1 = s1.next := Nat.sub_add_cancel (Nat.lt_of_le_of_lt (Nat.zero_le _) h3)
    refine ⟨(s1.next - 1) :: ms, s', ?_, ext_trans h2 h2', ?_, congrArg (· + 1) h4', ⟨?_, ?_⟩⟩
    · simp only [List.map_cons, mkMinors]
      rw [h1]; simp only; rw [h1']
    · refine fr_cons' (Nat.le_sub_one_of_lt h3) (Nat.lt_of_lt_of_le (Nat.sub_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) h3)
        Nat.one_pos) h2'.1) ?_
      rw [hm]; exact h3'
    · show Has s' (s1.next - 1) (op (K.params ++ Cs ++ pre) (sh 0 pre.length (D.minorTy Cs.length Tpre.length c)))
      rw [op_sh0 _ pre _ rfl]; exact h4.ext h2'
    · rw [List.length_append, List.length_singleton, ← List.append_assoc] at h5'
      exact h5'

theorem len_minors (D : DeclD) (n : Nat) : ∀ (l : List (Nat × CtorD)) (m : Nat), (D.minors n m l).length = l.length
  | [], _ => rfl
  | (_, _) :: l, m => congrArg (· + 1) (len_minors D n l (m + 1))

theorem len_allCtors : ∀ (j : Nat) (Ts : List TypeD), (allCtors j Ts).length = (Ts.map (fun T => T.ctors.length)).sum
  | _, [] => rfl
  | j, T :: Ts => by simp [allCtors, len_allCtors (j + 1) Ts]

/-- The minor premises of all types (`collect_minor_premises`). -/
theorem mkMinorsAll_spec (C : Cfg) (hW : ∀ Γ e, C.whnf Γ e = e) (hv : C.variant = .faithful) {D : DeclD} (hD : WF C D)
    {K : Fixed} (hK : Rel K D) (Cs : List Nat) (hCs : Cs.length = D.types.length) (hPnd : K.params.Nodup) :
    ∀ (Tpre Ts : List TypeD), D.types = Tpre ++ Ts → ∀ (s : St) (pre : List Nat), (∀ y ∈ K.params ++ Cs, y < s.next) →
    ∃ mss s', mkMinorsAll C K Cs s (Ts.map (encT D)) = some (mss, s') ∧ Ext s s' ∧
      Fr s.next s'.next mss.flatten ∧ mss.flatten.length = (allCtors Tpre.length Ts).length ∧
      Tel s' (K.params ++ Cs ++ pre) mss.flatten (D.minors Cs.length pre.length (allCtors Tpre.length Ts))
  | _, [], _, s, _, _ => ⟨[], s, rfl, ext_refl s, fr_nil _ _, rfl, trivial⟩
  | Tpre, T :: Ts, hTs, s, pre, hlt => by
    obtain ⟨ms, s1, h1, h2, h3, h4, h5⟩ := mkMinors_spec C hW hv hD hK Cs hCs hPnd Tpre T Ts hTs T.ctors
      (fun c h => h) s pre hlt
    obtain ⟨mss, s', h1', h2', h3', h4', h5'⟩ := mkMinorsAll_spec C hW hv hD hK Cs hCs hPnd (Tpre ++ [T]) Ts
      (by rw [hTs]; simp) s1 (pre ++ ms) (lt_mono hlt h2.1)
    refine ⟨ms :: mss, s', ?_, ext_trans h2 h2', ?_, ?_, ?_⟩
    · simp only [List.map_cons, mkMinorsAll]
      rw [show (encT D T).ctors = T.ctors.map (fun c => (c.name, D.ctorType T c)) from rfl, h1]
      simp only
      rw [h1', hv]
    · exact fr_append h2.1 h2'.1 h3 h3'
    · rw [List.flatten_cons, List.length_append, h4, h4', List.length_append, List.length_singleton]
      simp [allCtors]
    · rw [List.flatten_cons, allCtors, minors_append]
      refine tel_append ?_ ?_
      · exact h5.ext h2'
      · have e1 : (Tpre ++ [T]).length = Tpre.length + 1 := by simp
        rw [e1, List.length_append] at h5'
        rw [List.length_map, ← h4, List.append_assoc]
        exact h5'

/-! ## `mk_rec_rules` -/

/-- The recursive call `mk_rec_rules` builds for a recursive field. -/
theorem ihVal_close (P Cs ms bu xs : List Nat) (s1 : St) {np : Nat} (hP : P.length = np) (D : DeclD)
    (hnp : D.np = np) (rlvls : List Level)
    {f : Nat} {ys : List Expr} {k : Nat} {is : List Expr} (hf : f < bu.length)
    (htel : Tel s1 (P ++ bu.take f) xs (ys.map cta)) (hxs : xs.length = ys.length)
    (hnd : xs.Nodup) (hdis : ∀ x ∈ xs, x ∉ P ++ Cs ++ ms ++ bu)
    (hys : GoodTel (np + f) ys) (his : ∀ e ∈ is, Good (np + f + ys.length) e) :
    mkLam s1 xs (mkAppN (.const (recName (nth [] D.names k)) rlvls)
        (fvars P ++ fvars Cs ++ fvars ms ++ is.map (op (P ++ bu.take f ++ xs)) ++ [mkAppN (.fvar (nth 0 bu f)) (fvars xs)])) =
      op (P ++ Cs ++ ms ++ bu) (D.ihVal rlvls Cs.length ms.length bu.length (f, ys, k, is)) := by
  have hCM : (Cs ++ ms).length = Cs.length + ms.length := List.length_append
  obtain ⟨bodyV, hbV⟩ : ∃ b, b = mkAppN (.const (recName (nth [] D.names k)) rlvls)
        (bvars (Cs.length + ms.length + bu.length + ys.length) D.np ++ bvars (ms.length + bu.length + ys.length) Cs.length ++
          bvars (bu.length + ys.length) ms.length ++
          is.map (fun e => sh ys.length (bu.length - f) (sh (f + ys.length) (Cs.length + ms.length) e)) ++
          [mkAppN (.bvar (ys.length + (bu.length - 1 - f))) (bvars 0 ys.length)]) := ⟨_, rfl⟩
  have hb : mkAppN (.const (recName (nth [] D.names k)) rlvls)
        (fvars P ++ fvars Cs ++ fvars ms ++ is.map (op (P ++ bu.take f ++ xs)) ++ [mkAppN (.fvar (nth 0 bu f)) (fvars xs)]) =
      op (P ++ Cs ++ ms ++ bu ++ xs) bodyV := by
    rw [hbV]
    have hPm : (bvars (Cs.length + ms.length + bu.length + ys.length) D.np).map (op (P ++ Cs ++ ms ++ bu ++ xs)) = fvars P := by
      rw [show P ++ Cs ++ ms ++ bu ++ xs = [] ++ P ++ (Cs ++ ms ++ bu ++ xs) by simp,
        op_bvars (Cs ++ ms ++ bu ++ xs) [] P (by rw [hP, hnp]) (by simp [hxs, Nat.add_assoc])]
    have hCm : (bvars (ms.length + bu.length + ys.length) Cs.length).map (op (P ++ Cs ++ ms ++ bu ++ xs)) = fvars Cs := by
      rw [show P ++ Cs ++ ms ++ bu ++ xs = P ++ Cs ++ (ms ++ bu ++ xs) by simp,
        op_bvars (ms ++ bu ++ xs) P Cs rfl (by simp [hxs, Nat.add_assoc])]
    have hMm : (bvars (bu.length + ys.length) ms.length).map (op (P ++ Cs ++ ms ++ bu ++ xs)) = fvars ms := by
      rw [show P ++ Cs ++ ms ++ bu ++ xs = (P ++ Cs) ++ ms ++ (bu ++ xs) by simp,
        op_bvars (bu ++ xs) (P ++ Cs) ms rfl (by simp [hxs])]
    have hIs : (is.map (fun e => sh ys.length (bu.length - f) (sh (f + ys.length) (Cs.length + ms.length) e))).map
        (op (P ++ Cs ++ ms ++ bu ++ xs)) = is.map (op (P ++ bu.take f ++ xs)) := by
      rw [List.map_map]
      refine List.map_congr_left (fun e _ => ?_)
      show op (P ++ Cs ++ ms ++ bu ++ xs) (sh ys.length (bu.length - f) (sh (f + ys.length) (Cs.length + ms.length) e)) = _
      rw [← hCM, ← hxs, show P ++ Cs ++ ms ++ bu ++ xs = P ++ (Cs ++ ms) ++ bu ++ xs by simp,
        op_tr P (Cs ++ ms) bu xs f (Nat.le_of_lt hf) e]
    have hY : op (P ++ Cs ++ ms ++ bu ++ xs) (mkAppN (.bvar (ys.length + (bu.length - 1 - f))) (bvars 0 ys.length)) =
        mkAppN (.fvar (nth 0 bu f)) (fvars xs) := by
      rw [op_mkAppN, op_ref (P ++ Cs ++ ms) bu xs hf (by rw [hxs]),
        show P ++ Cs ++ ms ++ bu ++ xs = P ++ Cs ++ ms ++ bu ++ xs ++ [] by simp,
        op_bvars [] (P ++ Cs ++ ms ++ bu) xs (k := 0) (a := ys.length) hxs.symm rfl]
    rw [op_mkAppN, op_const]
    simp only [List.map_append, List.map_cons, List.map_nil, hPm, hCm, hMm, hIs, hY]
  have ht' := tel_map0 s1 (P ++ bu.take f) (P ++ Cs ++ ms ++ bu)
    (fun q e => sh q (bu.length - f) (sh (f + q) (Cs.length + ms.length) e))
    (fun L U => by
      rw [← hCM, show P ++ Cs ++ ms ++ bu ++ L = P ++ (Cs ++ ms) ++ bu ++ L by simp]
      exact op_tr P (Cs ++ ms) bu L f (Nat.le_of_lt hf) U) xs (ys.map cta) htel
  have hlen4 : (P ++ Cs ++ ms ++ bu).length = np + (Cs.length + ms.length) + bu.length := by
    simp [hP, Nat.add_assoc]
  have hc := close true s1 (P ++ Cs ++ ms ++ bu) xs _ bodyV ht' hnd hdis
    (by
      rw [hlen4]
      refine goodTel_mapFrom _ (goodTel_cta hys) (fun q e he => ?_)
      rw [Nat.zero_add]; exact good_tr (Nat.le_of_lt hf) he)
    (by
      rw [hlen4, hxs, hbV]
      refine good_mkAppN (good_const _ _ _) (fun e he => ?_)
      simp only [List.mem_append, List.mem_singleton] at he
      rcases he with (((he | he) | he) | he) | rfl
      · exact good_bvars (by rw [hnp]; simp +arith) e he
      · exact good_bvars (by simp +arith) e he
      · exact good_bvars (by simp +arith) e he
      · obtain ⟨e', he', rfl⟩ := List.mem_map.1 he
        exact good_tr (Nat.le_of_lt hf) (his e' he')
      · refine good_mkAppN (good_bvar ?_) (fun e he => good_bvars (by simp +arith) e he)
        exact lt_of_lt_add (sub_one_sub_lt' hf) (by simp +arith))
  rw [mkLam, hb, hc, binds_true, hbV]
  rfl

/-! ### Scoping of the header -/

theorem goodTel_split : ∀ {R : Nat} {l l' : List Expr}, GoodTel R (l ++ l') → GoodTel R l ∧ GoodTel (R + l.length) l'
  | _, [], _, h => ⟨trivial, by simpa using h⟩
  | R, t :: l, l', h => by
      have := goodTel_split h.2
      refine ⟨⟨h.1, this.1⟩, ?_⟩
      have e1 : R + (l.length + 1) = R + 1 + l.length := by simp +arith
      rw [List.length_cons, e1]; exact this.2

theorem good_motiveTy {C : Cfg} {D : DeclD} (hD : WF C D) (elim : Level) {T : TypeD} (hT : T ∈ D.types) :
    Good D.np (D.motiveTy elim T) := by
  unfold DeclD.motiveTy
  rw [← binds_false]
  refine good_binds false (goodTel_cta (hD.idx T hT)) ?_
  rw [List.length_map]
  exact good_pi_iff.2 ⟨good_majorD D T, good_sort _ _⟩

theorem goodTel_motives {C : Cfg} {D : DeclD} (hD : WF C D) (elim : Level) :
    ∀ (Ts : List TypeD) (j : Nat), (∀ T ∈ Ts, T ∈ D.types) → GoodTel (D.np + j) (D.motives elim j Ts)
  | [], _, _ => trivial
  | T :: Ts, j, h => ⟨good_sh (good_motiveTy hD elim (h T (.head _))) 0 j,
      by rw [Nat.add_assoc]; exact goodTel_motives hD elim Ts (j + 1) (fun T hT => h T (.tail _ hT))⟩

theorem good_minorTy {C : Cfg} {D : DeclD} (hD : WF C D) {T : TypeD} (hT : T ∈ D.types) {c : CtorD}
    (hc : c ∈ T.ctors) {j : Nat} (hj : j < D.types.length) :
    Good (D.np + D.types.length) (D.minorTy D.types.length j c) := by
  have hF := hD.fields T hT c hc
  have hres := hD.res T hT c hc
  have hok := recFields_ok hD hF
  have hgih : ∀ h ∈ D.recFields 0 c.fields,
      Good (D.np + D.types.length + c.fields.length) (DeclD.ihTy D.types.length c.fields.length h) := by
    intro h hm
    obtain ⟨hf, hr, hk⟩ := hok h hm
    obtain ⟨_, _, _, _, hgys, his, _⟩ := recShape_facts hr (goodTel_nth hF _ hf)
    exact good_ihTy hf hk hgys his
  have hgihs : GoodTel (D.np + D.types.length + c.fields.length)
      (DeclD.ihTys D.types.length c.fields.length 0 (D.recFields 0 c.fields)) := by
    have := goodTel_ihTys D.types.length c.fields.length (D.np + D.types.length + c.fields.length) _ 0 hgih
    simpa using this
  unfold DeclD.minorTy
  simp only
  rw [pis_append, ← binds_false, ← binds_false]
  refine good_binds false ?_ (good_binds false ?_ ?_)
  · refine goodTel_mapFrom _ (goodTel_cta hF) (fun q e he => ?_)
    rw [Nat.zero_add]
    exact (good_sh he q D.types.length).mono (by simp +arith)
  · rw [len_mapFrom, List.length_map]; exact hgihs
  · rw [len_mapFrom, List.length_map, len_ihTys]
    refine good_app (good_mkAppN (good_bvar ?_) (fun e he => ?_)) (good_mkAppN (good_const _ _ _) (fun e he => ?_))
    · exact lt_of_lt_add (sub_one_sub_lt' hj) (by simp +arith)
    · obtain ⟨e', he', rfl⟩ := List.mem_map.1 he
      have := good_sh (good_sh (hres e' he').1 c.fields.length D.types.length) 0 (D.recFields 0 c.fields).length
      exact this.mono (by simp +arith)
    · rcases List.mem_append.1 he with he | he
      · exact good_bvars (by simp +arith) e he
      · exact good_bvars (by simp +arith) e he

theorem allCtors_mem : ∀ (j0 : Nat) (Ts : List TypeD) (j : Nat) (c : CtorD), (j, c) ∈ allCtors j0 Ts →
    j0 ≤ j ∧ j < j0 + Ts.length ∧ ∃ T ∈ Ts, c ∈ T.ctors
  | _, [], _, _, h => absurd h List.not_mem_nil
  | j0, T :: Ts, j, c, h => by
      rcases List.mem_append.1 h with h | h
      · obtain ⟨c', hc', he⟩ := List.mem_map.1 h
        cases he
        exact ⟨Nat.le_refl _, Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (by simp +arith), T, .head _, hc'⟩
      · obtain ⟨h1, h2, T', hT', hc⟩ := allCtors_mem (j0 + 1) Ts j c h
        exact ⟨Nat.le_of_succ_le h1, by simpa [Nat.add_assoc, Nat.add_comm 1] using h2, T', .tail _ hT', hc⟩

theorem goodTel_minors {C : Cfg} {D : DeclD} (hD : WF C D) :
    ∀ (l : List (Nat × CtorD)) (m : Nat), (∀ p ∈ l, p ∈ D.ctors) →
      GoodTel (D.np + D.types.length + m) (D.minors D.types.length m l)
  | [], _, _ => trivial
  | (j, c) :: l, m, h => by
      obtain ⟨_, hj, T, hT, hc⟩ := allCtors_mem 0 D.types j c (h _ (.head _))
      rw [Nat.zero_add] at hj
      exact ⟨good_sh (good_minorTy hD hT hc hj) 0 m,
        by rw [Nat.add_assoc]; exact goodTel_minors hD l (m + 1) (fun p hp => h p (.tail _ hp))⟩

theorem len_motives (D : DeclD) (elim : Level) : ∀ (j : Nat) (Ts : List TypeD), (D.motives elim j Ts).length = Ts.length
  | _, [] => rfl
  | j, _ :: Ts => congrArg (· + 1) (len_motives D elim (j + 1) Ts)

theorem goodTel_header {C : Cfg} {D : DeclD} (hD : WF C D) (elim : Level) :
    GoodTel 0 (D.header elim) := by
  unfold DeclD.header
  refine goodTel_append (goodTel_append (goodTel_cta hD.params) ?_) ?_
  · rw [Nat.zero_add, List.length_map]
    have := goodTel_motives hD elim D.types 0 (fun T h => h)
    simpa [DeclD.np] using this
  · rw [Nat.zero_add, List.length_append, List.length_map, len_motives D elim 0 D.types]
    have := goodTel_minors hD D.ctors 0 (fun p h => h)
    simpa [DeclD.np] using this

theorem good_ihVal (D : DeclD) (rlvls : List Level) {np n M nf : Nat} (hnp : D.np = np)
    {h : Nat × List Expr × Nat × List Expr} (hf : h.1 < nf)
    (hys : GoodTel (np + h.1) h.2.1) (his : ∀ e ∈ h.2.2.2, Good (np + h.1 + h.2.1.length) e) :
    Good (np + (n + M) + nf) (D.ihVal rlvls n M nf h) := by
  unfold DeclD.ihVal
  rw [← binds_true]
  refine good_binds true ?_ ?_
  · refine goodTel_mapFrom _ (goodTel_cta hys) (fun q e he => ?_)
    rw [Nat.zero_add]; exact good_tr (Nat.le_of_lt hf) he
  · rw [len_mapFrom, List.length_map]
    refine good_mkAppN (good_const _ _ _) (fun e he => ?_)
    simp only [List.mem_append, List.mem_singleton] at he
    rcases he with (((he | he) | he) | he) | rfl
    · exact good_bvars (by rw [hnp]; simp +arith) e he
    · exact good_bvars (by simp +arith) e he
    · exact good_bvars (by simp +arith) e he
    · obtain ⟨e', he', rfl⟩ := List.mem_map.1 he
      exact good_tr (Nat.le_of_lt hf) (his e' he')
    · refine good_mkAppN (good_bvar ?_) (fun e he => good_bvars (by simp +arith) e he)
      exact lt_of_lt_add (sub_one_sub_lt' hf) (by simp +arith)

/-- The `v` loop of `mk_rec_rules`. -/
theorem mkRecArgs_spec (C : Cfg) (hW : ∀ Γ e, C.whnf Γ e = e) {D : DeclD} (hD : WF C D) {K : Fixed} (hK : Rel K D)
    (names : List Name) (hnames : names = D.names) (rlvls : List Level) (Cs ms : List Nat)
    (F : List Expr) (hF : GoodTel D.np F) (hFf : ∀ B ∈ F, (stripPis B).1.length ≤ C.fuel)
    (bu : List Nat) (hbuF : bu.length = F.length) (hnd : (K.params ++ bu).Nodup) :
    ∀ (hs : List (Nat × List Expr × Nat × List Expr)) (s : St),
      (∀ h ∈ hs, h.1 < F.length ∧ D.recShape h.1 (nth (.bvar 0) F h.1) = some h.2) →
      Tel s K.params bu (F.map cta) → (∀ y ∈ K.params ++ Cs ++ ms ++ bu, y < s.next) →
    ∃ s', mkRecArgs C K names rlvls Cs ms s (hs.map (fun h => nth 0 bu h.1)) =
        some (hs.map (fun h => op (K.params ++ Cs ++ ms ++ bu) (D.ihVal rlvls Cs.length ms.length bu.length h)), s') ∧
      Ext s s'
  | [], s, _, _, _ => ⟨s, rfl, ext_refl s⟩
  | ⟨f, ys, k, is⟩ :: hs, s, hhs, htel, hlt => by
    obtain ⟨hf, hr⟩ := hhs _ (.head _)
    have hlt' : ∀ y ∈ K.params ++ bu, y < s.next := fun y hy => hlt y (by
      rcases List.mem_append.1 hy with hy | hy
      · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hy))
      · exact List.mem_append_right _ hy)
    obtain ⟨xs, s1, h1, h2, h3, h4, h5⟩ := ihHead_spec C hW hD hK F hF hFf bu s htel hnd hlt' hf hr
    have hB : Good (D.np + f) (nth (.bvar 0) F f) := goodTel_nth hF f hf
    obtain ⟨_, _, _, _, hgys, his, _⟩ := recShape_facts hr hB
    have hcl := ihVal_close K.params Cs ms bu xs s1 hK.plen D rfl rlvls (k := k) (hbuF ▸ hf) h4 h5 h3.nodup
      (fr_lt h3 hlt) hgys his
    obtain ⟨s', h1', h2'⟩ := mkRecArgs_spec C hW hD hK names hnames rlvls Cs ms F hF hFf bu hbuF hnd hs s1
      (fun h hm => hhs h (.tail _ hm)) (htel.ext h2) (lt_mono hlt h2.1)
    refine ⟨s', ?_, ext_trans h2 h2'⟩
    simp only [List.map_cons, mkRecArgs, mkRecArg]
    rw [h1]
    simp only
    rw [hnames] at h1'
    rw [hnames, hcl, h1']


/-- The whole constructor walk on a constructor of the declaration. -/
theorem ctorWalk_full (C : Cfg) (hW : ∀ Γ e, C.whnf Γ e = e) {D : DeclD} (hD : WF C D) {K : Fixed} (hK : Rel K D)
    (hPnd : K.params.Nodup) {T : TypeD} (hT : T ∈ D.types) {c : CtorD} (hc : c ∈ T.ctors) (s : St)
    (hlt : ∀ y ∈ K.params, y < s.next) :
    ∃ bu s1, ctorWalk C K C.fuel 0 s (D.ctorType T c) [] [] =
        some ((bu, (D.recFields 0 c.fields).map (fun h => nth 0 bu h.1),
          op (K.params ++ bu) (mkAppN (.const T.name D.lvls) (bvars c.fields.length D.np ++ c.res))), s1) ∧
      Ext s s1 ∧ Tel s1 K.params bu (c.fields.map cta) ∧ Fr s.next s1.next bu ∧ bu.length = c.fields.length := by
  have hP : K.params.length = D.np := hK.plen
  have hF := hD.fields T hT c hc
  have hfuel := hD.fuelC T hT c hc
  have hF' : C.fuel = (C.fuel - D.np) + D.params.length := (Nat.sub_add_cancel (Nat.le_trans (Nat.le_add_right _ _) hfuel)).symm
  have hwp := ctorWalk_params C K (hP.trans hK.np.symm) c.fields
    (mkAppN (.const T.name D.lvls) (bvars c.fields.length D.np ++ c.res)) D.params 0 (C.fuel - D.np) s [] []
    (by rw [Nat.zero_add, hK.np]; rfl)
  rw [List.take_zero, op_nil, ← hF'] at hwp
  obtain ⟨bu, s1, h1, h2, h3, h4, h5⟩ := ctorWalk_fields C hW hK _ (notPi_mkAppN_const _ _ _) c.fields
    (C.fuel - D.np) K.np s [] [] (Nat.le_sub_of_add_le (by rw [Nat.add_comm]; exact hfuel)) (Nat.le_refl _)
    (fun B hB => ⟨goodTel_mem hF B hB, hD.fuelF T hT c hc B hB⟩) (by rw [List.append_nil]; exact hPnd)
    (by rw [List.append_nil]; exact hlt)
  simp only [List.append_nil, List.nil_append, List.length_nil] at h1 h3
  refine ⟨bu, s1, ?_, h2, h3, h4, h5⟩
  rw [show D.ctorType T c = pis (D.params ++ c.fields) (mkAppN (.const T.name D.lvls)
    (bvars c.fields.length D.np ++ c.res)) from rfl, hwp, h1]

/-- The header: parameters, motives and minor premises, declared as the specification says. -/
structure HeaderOK (D : DeclD) (elim : Level) (s : St) (P Cs ms : List Nat) : Prop where
  params : Tel s [] P (D.params.map cta)
  motives : Tel s P Cs (D.motives elim 0 D.types)
  minors : Tel s (P ++ Cs) ms (D.minors D.types.length 0 D.ctors)
  plen : P.length = D.np
  clen : Cs.length = D.types.length
  mlen : ms.length = D.ctors.length
  nodup : (P ++ Cs ++ ms).Nodup

theorem HeaderOK.ext {D : DeclD} {elim : Level} {s s' : St} {P Cs ms : List Nat} (h : HeaderOK D elim s P Cs ms)
    (he : Ext s s') : HeaderOK D elim s' P Cs ms :=
  ⟨h.params.ext he, h.motives.ext he, h.minors.ext he, h.plen, h.clen, h.mlen, h.nodup⟩

/-- Closing the header around a body (`mk_pi`/`mk_lambda` of params, `Cs`, minors). -/
theorem close_header (isLam : Bool) {C : Cfg} {D : DeclD} (hD : WF C D) {elim : Level} {s : St} {P Cs ms : List Nat}
    (h : HeaderOK D elim s P Cs ms) (b : Expr) (hb : Good (D.np + D.types.length + D.ctors.length) b) :
    mkBinding isLam false s.lctx P (mkBinding isLam false s.lctx Cs (mkBinding isLam false s.lctx ms
      (op (P ++ Cs ++ ms) b))) = binds isLam (D.header elim) b := by
  have hnd := h.nodup
  rw [List.nodup_append] at hnd
  have hnd1 := hnd.1
  rw [List.nodup_append] at hnd1
  have hgh := goodTel_header hD elim
  unfold DeclD.header at hgh
  have hs1 := goodTel_split hgh
  have hs2 := goodTel_split hs1.1
  have c3 := close isLam s (P ++ Cs) ms _ b h.minors hnd.2.1
    (fun x hx hxL => hnd.2.2 x hxL x hx rfl)
    (by
      rw [List.length_append, h.plen, h.clen]
      have := hs1.2; simpa [List.length_append, len_motives, DeclD.np] using this)
    (by rw [List.length_append, h.plen, h.clen, h.mlen]; exact hb)
  have c2 := close isLam s P Cs _ (binds isLam (D.minors D.types.length 0 D.ctors) b) h.motives hnd1.2.1
    (fun x hx hxL => hnd1.2.2 x hxL x hx rfl)
    (by rw [h.plen]; have := hs2.2; simpa [DeclD.np] using this)
    (by
      rw [h.plen, h.clen]
      refine good_binds isLam ?_ ?_
      · have := hs1.2; simpa [List.length_append, len_motives, DeclD.np] using this
      · rw [len_minors]; exact hb)
  have c1 := close isLam s [] P _ (binds isLam (D.motives elim 0 D.types) (binds isLam (D.minors D.types.length 0 D.ctors) b))
    h.params hnd1.1 (fun _ _ h => absurd h List.not_mem_nil) (by simpa using hs2.1)
    (by
      rw [List.length_nil, Nat.zero_add, h.plen]
      refine good_binds isLam ?_ (good_binds isLam ?_ ?_)
      · have := hs2.2; simpa [DeclD.np] using this
      · have := hs1.2; simpa [List.length_append, len_motives, DeclD.np] using this
      · rw [len_motives, len_minors]; exact hb)
  rw [c3, c2, List.nil_append] at *
  rw [c1, op_nil, DeclD.header, binds_append, binds_append]

/-- The rule of one constructor. -/
theorem mkRule_spec (C : Cfg) (hW : ∀ Γ e, C.whnf Γ e = e) (hv : C.variant = .faithful) {D : DeclD} (hD : WF C D)
    {K : Fixed} (hK : Rel K D) (names : List Name) (hnames : names = D.names) (elim : Level) (rlvls : List Level)
    {s : St} {Cs ms : List Nat} (hH : HeaderOK D elim s K.params Cs ms)
    (hlt : ∀ y ∈ K.params ++ Cs ++ ms, y < s.next)
    {T : TypeD} (hT : T ∈ D.types) {c : CtorD} (hc : c ∈ T.ctors) {mi : Nat} (hmi : mi < D.ctors.length) :
    ∃ s', mkRule C K names rlvls Cs ms mi s (c.name, D.ctorType T c) =
        some (⟨c.name, c.fields.length, D.ruleRhs elim rlvls mi c⟩, s') ∧ Ext s s' := by
  have hPnd : K.params.Nodup := by
    have := hH.nodup; rw [List.append_assoc] at this; exact (List.nodup_append.1 this).1
  have hF := hD.fields T hT c hc
  obtain ⟨bu, s1, h1, h2, h3, h4, h5⟩ := ctorWalk_full C hW hD hK hPnd hT hc s
    (fun y hy => hlt y (List.mem_append_left _ (List.mem_append_left _ hy)))
  have hnd : (K.params ++ bu).Nodup := nodup_append_fresh hPnd
    (fun y hy => hlt y (List.mem_append_left _ (List.mem_append_left _ hy))) h4
  have hlt1 : ∀ y ∈ K.params ++ Cs ++ ms ++ bu, y < s1.next := by
    intro y hy
    rcases List.mem_append.1 hy with hy | hy
    · exact Nat.lt_of_lt_of_le (hlt y hy) h2.1
    · exact (h4.2 y hy).2
  have hok := recFields_ok hD hF
  obtain ⟨s2, h1', h2'⟩ := mkRecArgs_spec C hW hD hK names hnames rlvls Cs ms c.fields hF (hD.fuelF T hT c hc) bu h5 hnd
    (D.recFields 0 c.fields) s1 (fun h hm => ⟨(hok h hm).1, (hok h hm).2.1⟩) h3 hlt1
  have hmi' : mi < ms.length := by rw [hH.mlen]; exact hmi
  obtain ⟨bodyR, hbR⟩ : ∃ b, b = mkAppN (.bvar (c.fields.length + (D.ctors.length - 1 - mi)))
      (bvars 0 c.fields.length ++ (D.recFields 0 c.fields).map (D.ihVal rlvls D.types.length D.ctors.length c.fields.length)) :=
    ⟨_, rfl⟩
  have he : mkAppN (.fvar (nth 0 ms mi)) (fvars bu ++
      (D.recFields 0 c.fields).map (fun h => op (K.params ++ Cs ++ ms ++ bu)
        (D.ihVal rlvls D.types.length D.ctors.length c.fields.length h))) =
      op (K.params ++ Cs ++ ms ++ bu) bodyR := by
    rw [hbR, op_mkAppN, op_ref (K.params ++ Cs) ms bu hmi' (by rw [h5, hH.mlen]), List.map_append, List.map_map,
      show K.params ++ Cs ++ ms ++ bu = K.params ++ Cs ++ ms ++ bu ++ [] by simp,
      op_bvars [] (K.params ++ Cs ++ ms) bu (k := 0) h5.symm rfl]
    rfl
  have hlenH : (K.params ++ Cs ++ ms).length = D.np + D.types.length + D.ctors.length := by
    simp [hH.plen, hH.clen, hH.mlen, Nat.add_assoc]
  have hgih : ∀ h ∈ D.recFields 0 c.fields,
      Good (D.np + (D.types.length + D.ctors.length) + c.fields.length) (D.ihVal rlvls D.types.length D.ctors.length c.fields.length h) := by
    intro h hm
    obtain ⟨hf, hr, _⟩ := hok h hm
    obtain ⟨_, _, _, _, hgys, his, _⟩ := recShape_facts hr (goodTel_nth hF _ hf)
    exact good_ihVal D rlvls rfl hf hgys his
  have hgb : Good (D.np + D.types.length + D.ctors.length + c.fields.length) bodyR := by
    rw [hbR]
    refine good_mkAppN (good_bvar ?_) (fun e he => ?_)
    · exact lt_of_lt_add (sub_one_sub_lt' hmi) (by simp +arith)
    · rcases List.mem_append.1 he with he | he
      · exact good_bvars (by simp +arith) e he
      · obtain ⟨h, hm, rfl⟩ := List.mem_map.1 he
        exact (hgih h hm).mono (by simp +arith)
  have hcl := close true s2 (K.params ++ Cs ++ ms) bu (mapFrom (fun q e => sh q (D.types.length + D.ctors.length) e) 0
      (c.fields.map cta)) bodyR
    (tel_map0 s2 K.params (K.params ++ Cs ++ ms) (fun q e => sh q (D.types.length + D.ctors.length) e)
      (fun L U => by
        rw [show K.params ++ Cs ++ ms ++ L = K.params ++ (Cs ++ ms) ++ L by simp]
        exact op_sh K.params (Cs ++ ms) L U rfl (by simp [hH.clen, hH.mlen])) bu _ (h3.ext h2'))
    h4.nodup (fr_lt h4 (fun y hy => hlt y hy))
    (by
      rw [hlenH]
      refine goodTel_mapFrom _ (goodTel_cta hF) (fun q e he => ?_)
      rw [Nat.zero_add]
      exact (good_sh he q _).mono (by simp +arith))
    (by rw [hlenH, h5]; exact hgb)
  have hhd := close_header true hD (hH.ext (ext_trans h2 h2'))
    (binds true (mapFrom (fun q e => sh q (D.types.length + D.ctors.length) e) 0 (c.fields.map cta)) bodyR)
    (by
      refine good_binds true ?_ ?_
      · refine goodTel_mapFrom _ (goodTel_cta hF) (fun q e he => ?_)
        rw [Nat.zero_add]
        exact (good_sh he q _).mono (by simp +arith)
      · rw [len_mapFrom, List.length_map]; exact hgb)
  refine ⟨s2, ?_, ext_trans h2 h2'⟩
  simp only [mkRule]
  rw [h1]
  simp only
  rw [hv]
  simp only
  rw [h1']
  simp only
  rw [h5]
  congr 3
  rw [hH.clen, hH.mlen, he, mkLam, mkLam, mkLam, mkLam, hcl, hhd, DeclD.ruleRhs, ← binds_true, binds_append, hbR]

/-- The rules of one type, the minor-premise index advancing by one per constructor. -/
theorem mkRules_spec (C : Cfg) (hW : ∀ Γ e, C.whnf Γ e = e) (hv : C.variant = .faithful) {D : DeclD} (hD : WF C D)
    {K : Fixed} (hK : Rel K D) (names : List Name) (hnames : names = D.names) (elim : Level) (rlvls : List Level)
    {Cs ms : List Nat} {T : TypeD} (hT : T ∈ D.types) :
    ∀ (cs : List CtorD) (mi : Nat) (s : St), (∀ c ∈ cs, c ∈ T.ctors) → mi + cs.length ≤ D.ctors.length →
      HeaderOK D elim s K.params Cs ms → (∀ y ∈ K.params ++ Cs ++ ms, y < s.next) →
    ∃ s', mkRules C K names rlvls Cs ms mi s (cs.map (fun c => (c.name, D.ctorType T c))) =
        some (D.rules elim rlvls mi cs, s') ∧ Ext s s'
  | [], _, s, _, _, _, _ => ⟨s, rfl, ext_refl s⟩
  | c :: cs, mi, s, hcs, hlen, hH, hlt => by
    obtain ⟨s1, h1, h2⟩ := mkRule_spec C hW hv hD hK names hnames elim rlvls hH hlt hT (hcs c (.head _))
      (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (by rw [List.length_cons] at hlen; simpa [Nat.add_assoc] using
        (Nat.le_trans (Nat.le_add_right (mi + 1) cs.length) (by simpa [Nat.add_assoc, Nat.add_comm 1] using hlen))))
    obtain ⟨s', h1', h2'⟩ := mkRules_spec C hW hv hD hK names hnames elim rlvls hT cs (mi + 1) s1
      (fun c h => hcs c (.tail _ h)) (by rw [List.length_cons] at hlen; simpa [Nat.add_assoc, Nat.add_comm 1] using hlen)
      (hH.ext h2) (lt_mono hlt h2.1)
    refine ⟨s', ?_, ext_trans h2 h2'⟩
    simp only [List.map_cons, mkRules]
    rw [h1]; simp only; rw [h1']; rfl

/-! ## `declare_recursors` -/

/-- The recursor's type, closed from the variables `mk_rec_infos` made. -/
theorem recTy_close {C : Cfg} {D : DeclD} (hD : WF C D) {elim : Level} {s : St} {P Cs ms : List Nat}
    (hH : HeaderOK D elim s P Cs ms) {T : TypeD} (hT : T ∈ D.types) {d : Nat} (hd : d < D.types.length)
    (is : List Nat) (t : Nat) (htel : Tel s P is (T.idx.map cta)) (hlen : is.length = T.idx.length)
    (ht : Has s t (op (P ++ is) (majorD D T))) (hnd : (is ++ [t]).Nodup) (hdis : ∀ x ∈ is ++ [t], x ∉ P ++ Cs ++ ms) :
    mkPi s P (mkPi s Cs (mkPi s ms (mkPi s is (mkPi s [t]
      (.app (mkAppN (.fvar (nth 0 Cs d)) (fvars is)) (.fvar t)))))) = D.recTy elim d T := by
  have hd' : d < Cs.length := by rw [hH.clen]; exact hd
  have hndis := (List.nodup_append.1 hnd)
  obtain ⟨bodyT, hbT⟩ : ∃ b, b = Expr.app (mkAppN (.bvar (D.ctors.length + T.idx.length + 1 + (D.types.length - 1 - d)))
      (bvars 1 T.idx.length)) (.bvar 0) := ⟨_, rfl⟩
  obtain ⟨majR, hmR⟩ : ∃ b, b = mkAppN (.const T.name D.lvls)
      (bvars (D.types.length + D.ctors.length + T.idx.length) D.np ++ bvars 0 T.idx.length) := ⟨_, rfl⟩
  have hcapp : Expr.app (mkAppN (.fvar (nth 0 Cs d)) (fvars is)) (.fvar t) = op (P ++ Cs ++ ms ++ is ++ [t]) bodyT := by
    rw [hbT, op_app, op_mkAppN]
    congr 1
    · congr 1
      · rw [show P ++ Cs ++ ms ++ is ++ [t] = P ++ Cs ++ (ms ++ is ++ [t]) by simp,
          op_ref P Cs (ms ++ is ++ [t]) hd' (by simp [hH.mlen, hH.clen, hlen, Nat.add_assoc])]
      · rw [op_bvars [t] (P ++ Cs ++ ms) is (k := 1) hlen.symm rfl]
    · have := op_ref (P ++ Cs ++ ms ++ is) [t] [] (i := 0) (k := 0) (Nat.zero_lt_succ _) rfl
      rw [List.append_nil] at this; rw [this]; rfl
  have hmaj : op (P ++ Cs ++ ms ++ is) majR = op (P ++ is) (majorD D T) := by
    rw [hmR, majorD, op_mkAppN, op_mkAppN, op_const, op_const, List.map_append, List.map_append,
      show P ++ Cs ++ ms ++ is = [] ++ P ++ (Cs ++ ms ++ is) by simp,
      op_bvars (Cs ++ ms ++ is) [] P hH.plen.symm (by simp [hH.mlen, hH.clen, hlen, Nat.add_assoc]),
      show [] ++ P ++ (Cs ++ ms ++ is) = (P ++ Cs ++ ms) ++ is ++ [] by simp,
      op_bvars [] (P ++ Cs ++ ms) is (k := 0) hlen.symm rfl,
      show P ++ is = [] ++ P ++ is by simp, op_bvars is [] P hH.plen.symm hlen.symm,
      show [] ++ P ++ is = P ++ is ++ [] by simp, op_bvars [] P is (k := 0) hlen.symm rfl]
  have hlenH : (P ++ Cs ++ ms).length = D.np + D.types.length + D.ctors.length := by
    simp [hH.plen, hH.clen, hH.mlen, Nat.add_assoc]
  have hgmaj : Good (D.np + D.types.length + D.ctors.length + T.idx.length) majR := by
    rw [hmR]
    refine good_mkAppN (good_const _ _ _) (fun e he => ?_)
    rcases List.mem_append.1 he with he | he
    · exact good_bvars (by simp +arith) e he
    · exact good_bvars (by simp +arith) e he
  have hgb : Good (D.np + D.types.length + D.ctors.length + T.idx.length + 1) bodyT := by
    rw [hbT]
    refine good_app (good_mkAppN (good_bvar ?_) (fun e he => good_bvars (by simp +arith) e he)) (good_bvar (by simp +arith))
    exact lt_of_lt_add (sub_one_sub_lt' hd) (by simp +arith)
  have c5 := close false s (P ++ Cs ++ ms ++ is) [t] [majR] bodyT ⟨by rw [hmaj]; exact ht, trivial⟩
    (List.nodup_cons.2 ⟨List.not_mem_nil, List.nodup_nil⟩)
    (fun x hx hxL => by
      rw [List.mem_singleton.1 hx] at hxL
      rcases List.mem_append.1 hxL with h | h
      · exact hdis t (List.mem_append_right _ (.head _)) h
      · exact hndis.2.2 t h t (.head _) rfl)
    ⟨by rw [List.length_append, hlenH, hlen]; exact hgmaj, trivial⟩
    (by rw [List.length_append, hlenH, hlen]; exact hgb)
  have hgidx : GoodTel (D.np + D.types.length + D.ctors.length)
      (mapFrom (fun q e => sh q (D.types.length + D.ctors.length) e) 0 (T.idx.map cta)) := by
    refine goodTel_mapFrom _ (goodTel_cta (hD.idx T hT)) (fun q e he => ?_)
    rw [Nat.zero_add]
    exact (good_sh he q _).mono (by simp +arith)
  have c4 := close false s (P ++ Cs ++ ms) is _ (binds false [majR] bodyT)
    (tel_map0 s P (P ++ Cs ++ ms) (fun q e => sh q (D.types.length + D.ctors.length) e)
      (fun L U => by
        rw [show P ++ Cs ++ ms ++ L = P ++ (Cs ++ ms) ++ L by simp]
        exact op_sh P (Cs ++ ms) L U rfl (by simp [hH.clen, hH.mlen])) is _ htel)
    hndis.1 (fun x hx => hdis x (List.mem_append_left _ hx))
    (by rw [hlenH]; exact hgidx)
    (by
      rw [hlenH, hlen]
      exact good_binds false (ts := [majR]) ⟨hgmaj, trivial⟩ (by simpa using hgb))
  have hhd := close_header false hD hH
    (binds false (mapFrom (fun q e => sh q (D.types.length + D.ctors.length) e) 0 (T.idx.map cta))
      (binds false [majR] bodyT))
    (good_binds false hgidx (by rw [len_mapFrom, List.length_map]; exact good_binds false (ts := [majR]) ⟨hgmaj, trivial⟩ (by simpa using hgb)))
  simp only [mkPi]
  rw [hcapp, c5, c4, hhd, DeclD.recTy, ← binds_false, binds_append, binds_append, hbT, hmR]

theorem InfosOK.C_ge {D : DeclD} {elim : Level} {P : List Nat} {s : St} {hi : Nat} :
    ∀ {lo : Nat} {Ts : List TypeD} {is : List Info}, InfosOK D elim P s hi lo Ts is → ∀ j ∈ is, lo ≤ j.C
  | _, [], [], _, _, hj => absurd hj List.not_mem_nil
  | _, [], _ :: _, h, _, _ => h.elim
  | _, _ :: _, [], h, _, _ => h.elim
  | lo, T :: _, i :: _, h, j, hj => by
      rcases List.mem_cons.1 hj with rfl | hj
      · rw [h.1]; exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_succ _)
      · exact Nat.le_trans (Nat.le_trans (Nat.le_add_right lo (T.idx.length + 2)) (Nat.le_of_eq (Nat.add_assoc _ _ _).symm))
          (InfosOK.C_ge h.2.2.2.2.2.2.2 j hj)

theorem allCtors_append : ∀ (A B : List TypeD) (j : Nat), allCtors j (A ++ B) = allCtors j A ++ allCtors (j + A.length) B
  | [], B, j => by simp [allCtors]
  | T :: A, B, j => by
      simp only [List.cons_append, allCtors, List.append_assoc, List.length_cons]
      rw [allCtors_append A B (j + 1), Nat.add_assoc, Nat.add_comm 1]

theorem encode_names (D : DeclD) : (D.types.map (encT D)).map (·.name) = D.names := by
  rw [List.map_map]; rfl

/-- The loop of `declare_recursors`: each type's recursor is the specification's. -/
theorem declRecs_spec (C : Cfg) (hW : ∀ Γ e, C.whnf Γ e = e) (hv : C.variant = .faithful) {D : DeclD} (hD : WF C D)
    {K : Fixed} (hK : Rel K D) (elim : Level) (rlps : List Nat) {Cs ms : List Nat} {hi : Nat}
    (allI : List Info) (hCs : Cs = allI.map (·.C)) (hPlo : ∀ y ∈ K.params, ∀ i ∈ allI, y < i.C)
    (hms : ∀ y ∈ ms, hi ≤ y) :
    ∀ (Tpre Ts : List TypeD) (ipre is : List Info) (lo : Nat) (s : St) (mi : Nat),
      D.types = Tpre ++ Ts → allI = ipre ++ is → ipre.length = Tpre.length →
      InfosOK D elim K.params s hi lo Ts is → (∀ i ∈ ipre, i.C < lo) → (∀ y ∈ K.params, y < lo) →
      mi = (allCtors 0 Tpre).length → HeaderOK D elim s K.params Cs ms → (∀ y ∈ K.params ++ Cs ++ ms, y < s.next) →
    ∃ s', declRecs C K D.encode rlps (rlps.map Level.param) Cs ms mi s ((Ts.map (encT D)).zip is) =
        some (D.recs elim rlps C.kTarget Tpre.length mi Ts, s')
  | _, [], _, [], _, s, _, _, _, _, _, _, _, _, _, _ => ⟨s, rfl⟩
  | _, [], _, _ :: _, _, _, _, _, _, _, h, _, _, _, _, _ => h.elim
  | _, _ :: _, _, [], _, _, _, _, _, _, h, _, _, _, _, _ => h.elim
  | Tpre, T :: Ts, ipre, i :: is, lo, s, mi, hTs, hall, hlen, hok, hpre, hP, hmi, hH, hlt => by
    obtain ⟨hC, hmaj, hfr, hilen, htel, hhmaj, _, hrest⟩ := hok
    have hT : T ∈ D.types := by rw [hTs]; exact List.mem_append_right _ (.head _)
    have hd : Tpre.length < D.types.length := by
      rw [hTs, List.length_append, List.length_cons]; exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (by simp +arith)
    have hhi := InfosOK.lo_le hrest
    have hrestC := InfosOK.C_ge hrest
    have hnth : nth 0 Cs Tpre.length = i.C := by
      rw [hCs, hall, List.map_append, List.map_cons, ← hlen, ← List.length_map (f := fun i : Info => i.C)]
      have := nth_append_right 0 (ipre.map (·.C)) (i.C :: is.map (·.C)) 0
      rw [Nat.add_zero] at this; exact this
    -- the indices and the major premise are fresh against the header
    have hmem : ∀ x ∈ i.indices ++ [i.major], lo ≤ x ∧ x ≤ lo + T.idx.length := by
      intro x hx
      rcases List.mem_append.1 hx with hx | hx
      · exact ⟨(hfr.2 x hx).1, Nat.le_of_lt (hfr.2 x hx).2⟩
      · rw [List.mem_singleton.1 hx, hmaj]; exact ⟨Nat.le_add_right _ _, Nat.le_refl _⟩
    have hdis : ∀ x ∈ i.indices ++ [i.major], x ∉ K.params ++ Cs ++ ms := by
      intro x hx hxL
      obtain ⟨h1, h2⟩ := hmem x hx
      rcases List.mem_append.1 hxL with hxL | hxL
      · rcases List.mem_append.1 hxL with hxL | hxL
        · exact Nat.lt_irrefl x (Nat.lt_of_lt_of_le (hP x hxL) h1)
        · rw [hCs, hall] at hxL
          obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hxL
          rcases List.mem_append.1 hj with hj | hj
          · exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (hpre j hj) h1)
          · rcases List.mem_cons.1 hj with rfl | hj
            · rw [hC] at h2; exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) h2)
            · have := hrestC j hj
              exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt h2 (by simp +arith)) this)
      · have := hms x hxL
        exact Nat.lt_irrefl x (Nat.lt_of_le_of_lt h2 (Nat.lt_of_lt_of_le (by simp +arith) (Nat.le_trans hhi this)))
    have hnd : (i.indices ++ [i.major]).Nodup :=
      nodup_append_fresh hfr.nodup (fun y hy => by rw [hmaj]; exact (hfr.2 y hy).2) (fr_cons rfl (Nat.lt_succ_self _) (fr_nil _ _))
    have hty := recTy_close hD hH hT hd i.indices i.major htel hilen hhmaj hnd hdis
    -- the rules
    have hmiC : mi + T.ctors.length ≤ D.ctors.length := by
      rw [hmi, DeclD.ctors, hTs, allCtors_append, List.length_append, allCtors, List.length_append, List.length_map]
      simp +arith
    obtain ⟨s1, h1, h2⟩ := mkRules_spec C hW hv hD hK (D.types.map (·.name)) rfl elim (rlps.map Level.param) hT T.ctors mi s
      (fun c h => h) hmiC hH hlt
    obtain ⟨s', h1'⟩ := declRecs_spec C hW hv hD hK elim rlps allI hCs hPlo hms (Tpre ++ [T]) Ts (ipre ++ [i]) is
      (lo + T.idx.length + 2) s1 (mi + T.ctors.length) (by rw [hTs]; simp) (by rw [hall]; simp)
      (by simp [hlen]) (hrest.ext h2)
      (by
        intro j hj
        rcases List.mem_append.1 hj with hj | hj
        · exact Nat.lt_of_lt_of_le (hpre j hj) (by simp +arith)
        · rw [List.mem_singleton.1 hj, hC]; simp +arith)
      (fun y hy => Nat.lt_of_lt_of_le (hP y hy) (by simp +arith))
      (by rw [hmi, allCtors_append, List.length_append]; simp [allCtors])
      (hH.ext h2) (lt_mono hlt h2.1)
    refine ⟨s', ?_⟩
    simp only [List.map_cons, List.zip_cons_cons, declRecs]
    rw [show (encT D T).ctors = T.ctors.map (fun c => (c.name, D.ctorType T c)) from rfl,
      show D.encode.types.map (·.name) = D.types.map (·.name) from encode_names D, h1]
    simp only
    rw [List.length_map, h1']
    simp only [DeclD.recs]
    rw [← hnth, hty, hilen, hH.clen, hH.mlen, List.length_append, List.length_singleton]
    rfl

/-! ## The construction is the specification -/

theorem InfosOK.len {D : DeclD} {elim : Level} {P : List Nat} {s : St} {hi : Nat} :
    ∀ {lo : Nat} {Ts : List TypeD} {is : List Info}, InfosOK D elim P s hi lo Ts is → is.length = Ts.length
  | _, [], [], _ => rfl
  | _, [], _ :: _, h => h.elim
  | _, _ :: _, [], h => h.elim
  | _, _ :: _, _ :: _, h => congrArg (· + 1) (InfosOK.len h.2.2.2.2.2.2.2)

theorem InfosOK.inds {D : DeclD} {elim : Level} {P : List Nat} {s : St} {hi : Nat} :
    ∀ {lo : Nat} {Ts : List TypeD} {is : List Info}, InfosOK D elim P s hi lo Ts is →
      ((Ts.map (encT D)).zip is).map (fun p => (p.1.name, p.2.indices.length)) = Ts.map (fun T => (T.name, T.idx.length))
  | _, [], [], _ => rfl
  | _, [], _ :: _, h => h.elim
  | _, _ :: _, [], h => h.elim
  | _, T :: _, _ :: _, h => by
      simp only [List.map_cons, List.zip_cons_cons]
      rw [h.2.2.2.1, InfosOK.inds h.2.2.2.2.2.2.2]; rfl

theorem InfosOK.Cs {D : DeclD} {elim : Level} {P : List Nat} {s : St} {hi : Nat} :
    ∀ {lo : Nat} {Ts : List TypeD} {is : List Info}, InfosOK D elim P s hi lo Ts is → Fr lo hi (is.map (·.C))
  | _, [], [], _ => fr_nil _ _
  | _, [], _ :: _, h => h.elim
  | _, _ :: _, [], h => h.elim
  | lo, T :: _, i :: _, h => by
      have hhi := InfosOK.lo_le h.2.2.2.2.2.2.2
      show Fr lo hi (i.C :: _)
      refine fr_cons' (show lo ≤ i.C by rw [h.1]; exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_succ _))
        (show i.C < hi by rw [h.1]; exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hhi) ?_
      rw [h.1]
      exact (InfosOK.Cs h.2.2.2.2.2.2.2).mono (Nat.le_refl _) (Nat.le_refl _)

theorem InfosOK.motives {D : DeclD} {elim : Level} {P : List Nat} {s : St} {hi : Nat} :
    ∀ {lo : Nat} {Ts : List TypeD} {is : List Info} (pre : List Nat), InfosOK D elim P s hi lo Ts is →
      Tel s (P ++ pre) (is.map (·.C)) (D.motives elim pre.length Ts)
  | _, [], [], _, _ => trivial
  | _, [], _ :: _, _, h => h.elim
  | _, _ :: _, [], _, h => h.elim
  | _, _ :: _, i :: _, pre, h => by
      refine ⟨?_, ?_⟩
      · rw [op_sh0 P pre _ rfl]; exact h.2.2.2.2.2.2.1
      · have := InfosOK.motives (pre ++ [i.C]) h.2.2.2.2.2.2.2
        rw [List.length_append, List.length_singleton, ← List.append_assoc] at this; exact this

theorem specElim_eq {C : Cfg} (hv : C.variant = .faithful) (lps : List Nat) : elimLevel C lps = specElim C lps := by
  unfold elimLevel specElim; rw [hv]

/-- **Main theorem.** On a well-formed declaration in telescope form, with `whnf` returning its
argument (the declaration's telescopes are already in weak head normal form), the kernel's
recursor construction produces exactly the specification's recursors: names, universe
parameters, types, counts, rules, K and unsafe flags. -/
theorem build_encode (C : Cfg) (hW : ∀ Γ e, C.whnf Γ e = e) (hv : C.variant = .faithful) (D : DeclD) (hD : WF C D)
    (s : St) : build C D.encode s = some (spec C D) := by
  obtain ⟨T0, Ts0, hT0⟩ : ∃ T0 Ts0, D.types = T0 :: Ts0 := by
    cases h : D.types with
    | nil => exact absurd h hD.ne
    | cons T0 Ts0 => exact ⟨T0, Ts0, rfl⟩
  have hT0m : T0 ∈ D.types := by rw [hT0]; exact .head _
  -- parameters
  obtain ⟨P, s1, h1, h2, h3, h4, h5⟩ := paramWalk_spec C hW D.np T0.idx (.sort T0.level) D.params C.fuel 0 s []
    (Nat.zero_add _) (Nat.le_trans (Nat.le_add_right _ _) (hD.fuelT T0 hT0m))
  rw [List.nil_append, op_nil] at h1
  have hP : P.length = D.np := h5
  -- motives
  obtain ⟨K0, hK0⟩ : ∃ K0 : Fixed, K0 = ⟨D.lvls, D.np, P, []⟩ := ⟨_, rfl⟩
  obtain ⟨infos, s2, h1', h2', h3'⟩ := mkInfos_spec C hW D hD K0 (by rw [hK0]; exact hP) (by rw [hK0]) (by rw [hK0])
    (specElim C D.lparams) D.types (fun T h => h) s1 (fun y hy => (h4.2 y (by rw [hK0] at hy; exact hy)).2)
  rw [hK0] at h3'
  have hlenI := InfosOK.len h3'
  obtain ⟨K, hKd⟩ : ∃ K : Fixed,
      K = ⟨D.lvls, D.np, P, ((D.types.map (encT D)).zip infos).map (fun p => (p.1.name, p.2.indices.length))⟩ :=
    ⟨_, rfl⟩
  have hK : Rel K D := by
    rw [hKd]; exact ⟨rfl, rfl, hP, by show ((D.types.map (encT D)).zip infos).map _ = D.inds; rw [InfosOK.inds h3']; rfl⟩
  have hKp : K.params = P := by rw [hKd]
  have hCfr := InfosOK.Cs h3'
  have hPnd : P.Nodup := h4.nodup
  -- minor premises
  obtain ⟨mss, s3, h1'', h2'', h3'', h4'', h5''⟩ := mkMinorsAll_spec C hW hv hD hK (infos.map (·.C))
    (by rw [List.length_map, hlenI]) (by rw [hKp]; exact hPnd) [] D.types (by simp) s2 []
    (by
      rw [hKp]
      intro y hy
      rcases List.mem_append.1 hy with hy | hy
      · exact Nat.lt_of_lt_of_le (h4.2 y hy).2 h2'.1
      · exact (hCfr.2 y hy).2)
  simp only [List.length_nil, List.append_nil] at h5''
  rw [hKp, List.length_map, hlenI] at h5''
  -- the header
  have hH : HeaderOK D (specElim C D.lparams) s3 K.params (infos.map (·.C)) mss.flatten := by
    rw [hKp]
    refine ⟨((h3.ext h2').ext h2''), ?_, h5'', hP, by rw [List.length_map, hlenI], h4'', ?_⟩
    · have := InfosOK.motives [] (h3'.ext h2'')
      simpa using this
    · refine List.nodup_append.2 ⟨List.nodup_append.2 ⟨hPnd, hCfr.nodup, ?_⟩, h3''.nodup, ?_⟩
      · intro a ha b hb hab
        exact Nat.lt_irrefl a (Nat.lt_of_lt_of_le (h4.2 a ha).2 (hab ▸ (hCfr.2 b hb).1))
      · intro a ha b hb hab
        rcases List.mem_append.1 ha with ha | ha
        · exact Nat.lt_irrefl a (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (h4.2 a ha).2 h2'.1) (hab ▸ (h3''.2 b hb).1))
        · exact Nat.lt_irrefl a (Nat.lt_of_lt_of_le (hCfr.2 a ha).2 (hab ▸ (h3''.2 b hb).1))
  -- recursors
  obtain ⟨s4, h1'''⟩ := declRecs_spec C hW hv hD hK (specElim C D.lparams) (recLParams (specElim C D.lparams) D.lparams)
    (hi := s2.next) infos rfl
    (fun y hy i hi => Nat.lt_of_lt_of_le (h4.2 y (by rw [hKp] at hy; exact hy)).2 (InfosOK.C_ge h3' i hi))
    (fun y hy => (h3''.2 y hy).1)
    [] D.types [] infos s1.next s3 0 rfl rfl rfl (by rw [hKp]; exact h3'.ext h2'') (fun _ h => absurd h List.not_mem_nil)
    (fun y hy => (h4.2 y (by rw [hKp] at hy; exact hy)).2) rfl hH
    (by
      rw [hKp]
      intro y hy
      rcases List.mem_append.1 hy with hy | hy
      · rcases List.mem_append.1 hy with hy | hy
        · exact Nat.lt_of_lt_of_le (h4.2 y hy).2 (Nat.le_trans h2'.1 h2''.1)
        · exact Nat.lt_of_lt_of_le (hCfr.2 y hy).2 h2''.1
      · exact (h3''.2 y hy).2)
  unfold build
  simp only
  rw [show D.encode.lparams = D.lparams from rfl, show D.encode.types = D.types.map (encT D) from rfl,
    show D.encode.nparams = D.np from rfl, show List.map Level.param D.lparams = D.lvls from rfl, hT0]
  simp only [List.map_cons]
  rw [hW, show (encT D T0).type = pis (D.params ++ T0.idx) (.sort T0.level) from rfl, h1]
  simp only
  rw [specElim_eq hv, ← List.map_cons, ← hT0, ← hK0, h1']
  simp only
  rw [← hKd, h1'']
  simp only
  rw [show recLevels (specElim C D.lparams) D.lparams =
      (recLParams (specElim C D.lparams) D.lparams).map Level.param from rfl]
  rw [h1''']
  rfl

/-! ## The shape the iota rule relies on, and the gates -/

theorem stripPis_pis : ∀ (Ts : List Expr) (b : Expr), NotPi b → stripPis (pis Ts b) = (Ts, b)
  | [], b, hb => by
      cases b with
      | pi t b' => exact absurd rfl (hb t b')
      | _ => rfl
  | T :: Ts, b, hb => by
      show ((T :: (stripPis (pis Ts b)).1), (stripPis (pis Ts b)).2) = _
      rw [stripPis_pis Ts b hb]

theorem len_header (D : DeclD) (elim : Level) :
    (D.header elim).length = D.np + D.types.length + D.ctors.length := by
  simp [DeclD.header, len_motives, len_minors, DeclD.np, Nat.add_assoc]

/-- The recursor's type has `nparams + nmotives + nminors + nindices + 1` binders, the last the
major premise `I_d params indices`: the major premise sits at `get_major_idx()`, as
`inductive_reduce_rec` (TB-K-RECREDUCE) reads it. -/
theorem recTy_binders (D : DeclD) (elim : Level) (d : Nat) (T : TypeD) :
    ∃ L m, (stripPis (D.recTy elim d T)).1 = L ++ [m] ∧
      L.length = D.np + D.types.length + D.ctors.length + T.idx.length ∧ getAppFn m = .const T.name D.lvls := by
  unfold DeclD.recTy
  rw [stripPis_pis _ _ (fun t b h => Expr.noConfusion h)]
  exact ⟨_, _, rfl, by simp [len_header, len_mapFrom], getAppFn_mkAppN _ _⟩

/-- Each rule's right-hand side is a lambda over exactly the header and the constructor's fields,
and records that number of fields: `inductive_reduce_rec` applies it to `nparams + nmotives +
nminors` arguments of the recursor and the last `nfields` arguments of the major premise
(TB-K-RECREDUCE, `reduceRec_eq_some_iff`), so the beta reduct is the minor premise applied to the
fields and the recursive calls. -/
theorem ruleRhs_binders (D : DeclD) (elim : Level) (rlvls : List Level) (m : Nat) (c : CtorD) :
    ∃ L b, D.ruleRhs elim rlvls m c = lams L b ∧
      L.length = D.np + D.types.length + D.ctors.length + c.fields.length ∧ ∀ t b', b ≠ .lam t b' := by
  refine ⟨_, _, rfl, by simp [len_header, len_mapFrom], fun t b' h => ?_⟩
  have := congrArg getAppFn h
  rw [getAppFn_mkAppN] at this
  cases this

theorem rules_shape (D : DeclD) (elim : Level) (rlvls : List Level) :
    ∀ (m : Nat) (cs : List CtorD), (D.rules elim rlvls m cs).map (fun r => (r.cnstr, r.nfields)) =
      cs.map (fun c => (c.name, c.fields.length))
  | _, [] => rfl
  | m, c :: cs => by simp only [DeclD.rules, List.map_cons]; rw [rules_shape D elim rlvls (m + 1) cs]

/-- The motive's universe follows TB-K-INDELIM's gate: zero exactly when the gate refuses large
elimination, a fresh parameter (added first to the recursor's) otherwise. -/
theorem specElim_gate (C : Cfg) (s : Formalization.Kernel.InductiveElim.Shape)
    (hs : C.elimZero = Formalization.Kernel.InductiveElim.elimOnlyAtZero s) (lps : List Nat) :
    (specElim C lps = .zero ↔ ¬ Formalization.Kernel.InductiveElim.LargeElim s) ∧
      (Formalization.Kernel.InductiveElim.LargeElim s →
        specElim C lps = .param (elimName C.cand lps) ∧
        recLParams (specElim C lps) lps = elimName C.cand lps :: lps) := by
  have hiff := Formalization.Kernel.InductiveElim.elimOnlyAtZero_eq_false_iff s
  unfold specElim
  rw [hs]
  cases h : Formalization.Kernel.InductiveElim.elimOnlyAtZero s
  · have hl := hiff.1 h
    refine ⟨⟨fun he => Level.noConfusion he, fun hn => absurd hl hn⟩, fun _ => ⟨rfl, rfl⟩⟩
  · have hl : ¬ Formalization.Kernel.InductiveElim.LargeElim s := fun hl => by
      rw [hiff.2 hl] at h; cases h
    exact ⟨⟨fun _ => hl, fun _ => rfl⟩, fun h' => absurd h' hl⟩

/-- The K flag of every recursor is TB-K-INDELIM's `init_K_target`. -/
theorem spec_k (C : Cfg) (D : DeclD) (s : Formalization.Kernel.InductiveElim.Shape)
    (hk : C.kTarget = Formalization.Kernel.InductiveElim.kTarget s) :
    ∀ r ∈ spec C D, (r.k = true ↔ Formalization.Kernel.InductiveElim.KTarget s) := by
  intro r hr
  rw [← Formalization.Kernel.InductiveElim.kTarget_iff, ← hk]
  have : ∀ (d o : Nat) (Ts : List TypeD) (elim : Level) (rlps : List Nat), ∀ r ∈ D.recs elim rlps C.kTarget d o Ts, r.k = C.kTarget := by
    intro d o Ts elim rlps
    induction Ts generalizing d o with
    | nil => intro r h; cases h
    | cons T Ts ih =>
      intro r h
      rcases List.mem_cons.1 h with rfl | h
      · rfl
      · exact ih _ _ r h
  rw [this 0 0 D.types _ _ r hr]

/-! ## Non-degeneracy, on a concrete declaration -/

section Examples

/-- An oracle that leaves terms alone, no elimination gate, the candidates `u`, `u_1`, … as `10`,
`11`, …, enough fuel. -/
def exC : Cfg := ⟨fun _ e => e, false, false, fun i => i + 10, 20, .faithful⟩

/-- `inductive N | zero | succ (n : N)`. -/
def natD : DeclD :=
  ⟨[], [], [⟨["N"], [], .succ .zero, [⟨["N", "zero"], [], []⟩, ⟨["N", "succ"], [.const ["N"] []], []⟩]⟩], false⟩

/-- The textbook `N.rec.{u} : (motive : N → Sort u) → motive N.zero →
((n : N) → motive n → motive (N.succ n)) → (t : N) → motive t`, written by hand. -/
def natRecTy : Expr :=
  .pi (.pi (.const ["N"] []) (.sort (.param 10)))
    (.pi (.app (.bvar 0) (.const ["N", "zero"] []))
      (.pi (.pi (.const ["N"] []) (.pi (.app (.bvar 2) (.bvar 0)) (.app (.bvar 3) (.app (.const ["N", "succ"] []) (.bvar 1)))))
        (.pi (.const ["N"] []) (.app (.bvar 3) (.bvar 0)))))

/-- The textbook rule for `succ`: `fun motive zero succ n => succ n (N.rec motive zero succ n)`. -/
def natSuccRule : Expr :=
  .lam (.pi (.const ["N"] []) (.sort (.param 10)))
    (.lam (.app (.bvar 0) (.const ["N", "zero"] []))
      (.lam (.pi (.const ["N"] []) (.pi (.app (.bvar 2) (.bvar 0)) (.app (.bvar 3) (.app (.const ["N", "succ"] []) (.bvar 1)))))
        (.lam (.const ["N"] [])
          (.app (.app (.bvar 1) (.bvar 0))
            (mkAppN (.const ["N", "rec"] [.param 10]) [.bvar 3, .bvar 2, .bvar 1, .bvar 0])))))

/-- The declaration is well formed: the main theorem's hypotheses are met. -/
theorem natD_wf : WF exC natD := by
  refine ⟨by decide, by decide, by decide, trivial, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [natD, GoodTel, Good, DeclD.np, exC] <;> decide

/-- The specification gives the textbook type and rule, and so does the mirror (`build_encode`). -/
theorem natD_spec : eqList ((spec exC natD).map (·.type)) [natRecTy] = true ∧
    eqList ((spec exC natD).flatMap (fun r => r.rules.map (·.rhs))).tail [natSuccRule] = true := by
  decide

theorem natD_build : build exC natD.encode ⟨[], 0⟩ = some (spec exC natD) :=
  build_encode exC (fun _ _ => rfl) rfl natD natD_wf _

/-- The three wrong constructions are refuted on `N`: without inductive hypotheses, with the motive
universe ignoring the gate (when the gate says Prop only), with the minor premises reversed. -/
theorem noIH_refuted :
    eqList (((build { exC with variant := .noIH } natD.encode ⟨[], 0⟩).getD []).map (·.type))
      (((build exC natD.encode ⟨[], 0⟩).getD []).map (·.type)) = false := by
  decide

theorem motiveIgnoresGate_refuted :
    eqList (((build { exC with elimZero := true, variant := .motiveIgnoresGate } natD.encode ⟨[], 0⟩).getD []).map (·.type))
      (((build { exC with elimZero := true } natD.encode ⟨[], 0⟩).getD []).map (·.type)) = false := by
  decide

theorem reverseMinors_refuted :
    eqList (((build { exC with variant := .reverseMinors } natD.encode ⟨[], 0⟩).getD []).map (·.type))
      (((build exC natD.encode ⟨[], 0⟩).getD []).map (·.type)) = false := by
  decide

end Examples

end Formalization.Kernel.RecBuild
