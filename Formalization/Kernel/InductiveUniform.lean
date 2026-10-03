/-
Floor IND-UNIFORM, closed: every occurrence of a type being declared is applied to the
parameters (`check_uniform_ind_occs`, src/kernel/inductive.cpp at 470d5ce; receipt K062).

This check is the structural fix that followed #14576 (#14582, receipt K009: "check that the
parameters of a nested occurrence actually behave as parameters"). The exploit behind #14576 put
an ill-typed argument in a parameter position of a nested occurrence; nested elimination drops
those arguments from the auxiliary declaration, so nothing type-checked them (K002). The C++
comment gives the reason a syntactic check suffices: later phases look at constructor types only
up to `whnf`, which can erase an occurrence, and "reduction never creates an occurrence of a
datatype being declared".

Mirrored: the `for_each` traversal with its binder offset (`forEachOk`) and the callback
(`uniformStep`). Specified declaratively (`Uniform`): every occurrence of a declared type heads an
application spine whose first `nparams` arguments are exactly the bound variables of the
declaration's parameters, at the declaration's universe levels, and whose remaining arguments are
again uniform.

Floors (CONTRACT.md), both proved, standard axioms only, no `omega`:
* `checkUniform_sound` (with `checkUniform_spec`): the traversal accepts only uniform
  constructor types.
* `uniform_instantiate`: after the parameter binders are instantiated with the parameter free
  variables, as every later phase does (`is_valid_ind_app`, `elim_nested_inductive_fn`), every
  occurrence is applied to exactly those free variables.
* The substitution half of "reduction never creates an occurrence" is proved in
  Formalization/Kernel/Expr.lean (`anyConst_instantiate1`). The `whnf` half is not stated:
  it needs a model of delta, iota, projection, quotient and literal reduction, and of the
  environment invariant that no declared constant mentions a name not yet declared.

Scope. What the floors give is that the parameters are syntactically uniform, for the mirror.
That uniform parameters make dropping them from the auxiliary types harmless is a typing
argument (Blueprint/Kernel/InductiveNested.lean says why it is not stated), and beyond it,
metatheory. The mirror's faithfulness rests on reading the source; a differential test against
the compiled kernel, as tests/LevelPredDiff.lean does for the level predicates, is the next step.

Status: no sorry. Written in the blueprint (reports/2026-10-03-inductive-blueprint.md) and moved
to the closed library with only its namespace changed (reports/2026-10-03-expr-data.md).

Crux record (CONTRACT.md). Hard step of `checkUniform_sound`: the over-applied case, where the
traversal descends through partial application spines (`args.size() > nparams` returns true) and
the parameter check happens on a sub-spine, not on the occurrence the specification talks about.
Disposition: proved, by an inversion lemma for `Uniform` on a spine with a declared head
(`uniform_inv`): the sub-spine's derivation is extended by one argument. Hard step of
`uniform_instantiate`: the index `np + k - 1 - i` lands on `ps[i]` after `instantiate_rev`.
Disposition: proved (`instantiateRevFV_param`), by `Nat` lemmas, without `omega`.
-/
import Formalization.Kernel.Expr

namespace Formalization.Kernel.InductiveUniform

open Formalization.Kernel.Level (Level)
open Formalization.Kernel.Expr
open Formalization.Kernel.Expr.Expr

/-- `is_bvar(e, i)`: `e` is the bound variable `i` (an absent argument is not). Written by hand
rather than through `==` on `Option Expr`, whose derived instance carries a module-hygienic
auxiliary name that a challenge cannot restate. -/
def isBVarAt (i : Nat) : Option Expr → Bool
  | some (.bvar j) => j == i
  | _ => false

/-- The callback of `check_uniform_ind_occs` at a subterm `t` under `offset` binders:
`none` throws, `some true` descends into the children, `some false` stops. -/
def uniformStep (ind : List Name) (np : Nat) (lvls : List Level) (t : Expr) (offset : Nat) :
    Option Bool :=
  match getAppFn t with
  | .const n ls =>
    if ind.contains n then
      let args := getAppArgs t
      if np < args.length then some true
      else if args.length == np && np ≤ offset && ls == lvls &&
          (List.range np).all (fun i => isBVarAt (offset - 1 - i) args[i]?) then some false
      else none
    else some true
  | _ => some true

/-- Continue the traversal according to the callback's answer. -/
def visit : Option Bool → Bool → Bool
  | none, _ => false
  | some false, _ => true
  | some true, kids => kids

/-- `for_each(e, f)` with the binder offset, answering whether it finished without throwing. -/
def forEachOk (step : Expr → Nat → Option Bool) : Expr → Nat → Bool
  | e@(.app f a), k => visit (step e k) (forEachOk step f k && forEachOk step a k)
  | e@(.lam t b), k => visit (step e k) (forEachOk step t k && forEachOk step b (k + 1))
  | e@(.pi t b), k => visit (step e k) (forEachOk step t k && forEachOk step b (k + 1))
  | e@(.letE t v b), k =>
    visit (step e k) (forEachOk step t k && forEachOk step v k && forEachOk step b (k + 1))
  | e@(.mdata x), k => visit (step e k) (forEachOk step x k)
  | e@(.proj _ _ x), k => visit (step e k) (forEachOk step x k)
  | e, k => visit (step e k) true

/-- Mirror of `check_uniform_ind_occs` (the `is_small` test on `nparams` is omitted: `Nat`). -/
def checkUniform (ind : List Name) (np : Nat) (lvls : List Level) (ctorTypes : List Expr) : Bool :=
  ctorTypes.all fun c => forEachOk (uniformStep ind np lvls) c 0

/-- `e` is not an application spine headed by a declared type. -/
def NotIndHead (ind : List Name) (e : Expr) : Prop :=
  ∀ n ls, getAppFn e = .const n ls → n ∉ ind

/-- The specification: every occurrence of a declared type, at binder depth `d`, heads a spine
`I.{lvls} #(d-1) … #(d-np) as` whose remaining arguments `as` are again uniform. -/
inductive Uniform (ind : List Name) (np : Nat) (lvls : List Level) : Nat → Expr → Prop where
  | occ {d : Nat} {n : Name} {args : List Expr} :
      n ∈ ind → np ≤ d → np ≤ args.length →
      (∀ i, i < np → args[i]? = some (.bvar (d - 1 - i))) →
      (∀ a ∈ args.drop np, Uniform ind np lvls d a) →
      Uniform ind np lvls d (mkAppN (.const n lvls) args)
  | app {d : Nat} {f a : Expr} :
      NotIndHead ind f → Uniform ind np lvls d f → Uniform ind np lvls d a →
      Uniform ind np lvls d (.app f a)
  | const {d : Nat} {n : Name} {ls : List Level} : n ∉ ind → Uniform ind np lvls d (.const n ls)
  | bvar {d i : Nat} : Uniform ind np lvls d (.bvar i)
  | fvar {d x : Nat} : Uniform ind np lvls d (.fvar x)
  | sort {d : Nat} {l : Level} : Uniform ind np lvls d (.sort l)
  | lit {d v : Nat} : Uniform ind np lvls d (.lit v)
  | lam {d : Nat} {t b : Expr} :
      Uniform ind np lvls d t → Uniform ind np lvls (d + 1) b → Uniform ind np lvls d (.lam t b)
  | pi {d : Nat} {t b : Expr} :
      Uniform ind np lvls d t → Uniform ind np lvls (d + 1) b → Uniform ind np lvls d (.pi t b)
  | letE {d : Nat} {t v b : Expr} :
      Uniform ind np lvls d t → Uniform ind np lvls d v → Uniform ind np lvls (d + 1) b →
      Uniform ind np lvls d (.letE t v b)
  | mdata {d : Nat} {e : Expr} : Uniform ind np lvls d e → Uniform ind np lvls d (.mdata e)
  | proj {d i : Nat} {s : Name} {e : Expr} :
      Uniform ind np lvls d e → Uniform ind np lvls d (.proj s i e)

/-- The specification once the parameters are free variables `ps`: every occurrence is applied
to exactly `ps`. This is the form `is_valid_ind_app` and nested elimination consume. -/
inductive UniformFV (ind : List Name) (lvls : List Level) (ps : List Nat) : Expr → Prop where
  | occ {n : Name} {args : List Expr} :
      n ∈ ind → ps.length ≤ args.length →
      (∀ i, i < ps.length → args[i]? = (ps[i]?).map Expr.fvar) →
      (∀ a ∈ args.drop ps.length, UniformFV ind lvls ps a) →
      UniformFV ind lvls ps (mkAppN (.const n lvls) args)
  | app {f a : Expr} :
      NotIndHead ind f → UniformFV ind lvls ps f → UniformFV ind lvls ps a →
      UniformFV ind lvls ps (.app f a)
  | const {n : Name} {ls : List Level} : n ∉ ind → UniformFV ind lvls ps (.const n ls)
  | bvar {i : Nat} : UniformFV ind lvls ps (.bvar i)
  | fvar {x : Nat} : UniformFV ind lvls ps (.fvar x)
  | sort {l : Level} : UniformFV ind lvls ps (.sort l)
  | lit {v : Nat} : UniformFV ind lvls ps (.lit v)
  | lam {t b : Expr} : UniformFV ind lvls ps t → UniformFV ind lvls ps b →
      UniformFV ind lvls ps (.lam t b)
  | pi {t b : Expr} : UniformFV ind lvls ps t → UniformFV ind lvls ps b →
      UniformFV ind lvls ps (.pi t b)
  | letE {t v b : Expr} : UniformFV ind lvls ps t → UniformFV ind lvls ps v →
      UniformFV ind lvls ps b → UniformFV ind lvls ps (.letE t v b)
  | mdata {e : Expr} : UniformFV ind lvls ps e → UniformFV ind lvls ps (.mdata e)
  | proj {i : Nat} {s : Name} {e : Expr} : UniformFV ind lvls ps e →
      UniformFV ind lvls ps (.proj s i e)

/-! ## Proofs -/

section
variable {ind : List Name} {np : Nat} {lvls : List Level}

theorem isBVarAt_iff (i : Nat) : ∀ o : Option Expr, isBVarAt i o = true ↔ o = some (.bvar i)
  | some (.bvar j) => by simp [isBVarAt]
  | none => by simp [isBVarAt]
  | some (.fvar _) | some (.sort _) | some (.const _ _) | some (.app _ _) | some (.lam _ _)
  | some (.pi _ _) | some (.letE _ _ _) | some (.lit _) | some (.mdata _) | some (.proj _ _ _) => by
      simp [isBVarAt]

theorem uniform_inv {d : Nat} {g : Expr} (h : Uniform ind np lvls d g) {n : Name} {ls : List Level}
    (hg : getAppFn g = .const n ls) (hn : n ∈ ind) :
    ls = lvls ∧ np ≤ d ∧ np ≤ (getAppArgs g).length ∧
      (∀ i, i < np → (getAppArgs g)[i]? = some (.bvar (d - 1 - i))) ∧
      (∀ a ∈ (getAppArgs g).drop np, Uniform ind np lvls d a) := by
  cases h with
  | occ hn' hd hl hp hr =>
      rw [getAppFn_mkAppN] at hg
      simp only [getAppFn, Expr.const.injEq] at hg
      rw [getAppArgs_mkAppN]
      simp only [getAppArgs, List.nil_append]
      exact ⟨hg.2.symm, hd, hl, hp, hr⟩
  | app hf _ _ =>
      rw [getAppFn_app] at hg
      exact absurd hn (hf _ _ hg)
  | const hn' =>
      simp only [getAppFn, Expr.const.injEq] at hg
      exact absurd (hg.1 ▸ hn) hn'
  | bvar | fvar | sort | lit | lam | pi | letE | mdata | proj => simp [getAppFn] at hg

/-- The callback's verdict on a node whose head is a declared type. -/
theorem step_ind {d : Nat} {e : Expr} {n : Name} {ls : List Level} (he : getAppFn e = .const n ls)
    (hn : n ∈ ind) :
    (np < (getAppArgs e).length ∧ uniformStep ind np lvls e d = some true) ∨
    (uniformStep ind np lvls e d = some false ∧ (getAppArgs e).length = np ∧ np ≤ d ∧ ls = lvls ∧
      ∀ i, i < np → (getAppArgs e)[i]? = some (.bvar (d - 1 - i))) ∨
    uniformStep ind np lvls e d = none := by
  unfold uniformStep
  rw [he]
  simp only [List.contains_iff_mem.mpr hn, ite_true]
  by_cases h1 : np < (getAppArgs e).length
  · exact Or.inl ⟨h1, by simp [h1]⟩
  · simp only [h1, ite_false]
    split
    · rename_i h2
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true,
        List.mem_range, isBVarAt_iff] at h2
      exact Or.inr (Or.inl ⟨rfl, h2.1.1.1, h2.1.1.2, h2.1.2, h2.2⟩)
    · exact Or.inr (Or.inr rfl)

theorem step_notInd {d : Nat} {e : Expr} (he : NotIndHead ind e) :
    uniformStep ind np lvls e d = some true := by
  unfold uniformStep
  split
  · rename_i n ls h
    have := he n ls h
    simp [this]
  · rfl


theorem forEachOk_none {step : Expr → Nat → Option Bool} {e : Expr} {k : Nat}
    (hs : step e k = none) : forEachOk step e k = false := by
  cases e <;> simp [forEachOk, hs, visit]

theorem notIndHead_of {e : Expr} (hh : ¬ ∃ n ls, getAppFn e = .const n ls ∧ n ∈ ind) :
    NotIndHead ind e := fun n ls he hn => hh ⟨n, ls, he, hn⟩

theorem checkUniform_sound' :
    ∀ (e : Expr) (d : Nat), forEachOk (uniformStep ind np lvls) e d = true →
      Uniform ind np lvls d e := by
  intro e
  induction e with
  | app g a ihg iha =>
    intro d h
    by_cases hh : ∃ n ls, getAppFn (.app g a) = .const n ls ∧ n ∈ ind
    · obtain ⟨n, ls, he, hn⟩ := hh
      rcases step_ind (d := d) (lvls := lvls) (np := np) he hn with
        ⟨hlt, hs⟩ | ⟨_, hlen, hd, hls, hp⟩ | hs
      · simp only [forEachOk, hs, visit, Bool.and_eq_true] at h
        have ug := ihg d h.1
        have ua := iha d h.2
        rw [getAppFn_app] at he
        obtain ⟨hls, hd, hl, hp, hr⟩ := uniform_inv ug he hn
        have hlt' : np < (getAppArgs g).length + 1 := by
          simpa [getAppArgs] using hlt
        have hle : np ≤ (getAppArgs g).length := Nat.le_of_lt_succ hlt'
        have heq : Expr.app g a = mkAppN (.const n lvls) (getAppArgs g ++ [a]) := by
          rw [mkAppN_append, ← hls, ← he, mkAppN_getApp]; rfl
        rw [heq]
        refine Uniform.occ hn hd (by simp; exact Nat.le_succ_of_le hle) ?_ ?_
        · intro i hi
          rw [getElem?_append_left' _ _ _ (Nat.lt_of_lt_of_le hi hle)]
          exact hp i hi
        · intro x hx
          rw [drop_append_of_le' _ _ _ hle] at hx
          rcases List.mem_append.1 hx with hx | hx
          · exact hr x hx
          · rw [List.mem_singleton.1 hx]; exact ua
      · rw [← mkAppN_getApp (.app g a), he, hls]
        refine Uniform.occ hn hd (Nat.le_of_eq hlen.symm) hp ?_
        intro x hx
        rw [List.drop_eq_nil_of_le (Nat.le_of_eq hlen)] at hx
        exact absurd hx (List.not_mem_nil)
      · rw [forEachOk_none hs] at h; exact absurd h (by decide)
    · have hs := step_notInd (np := np) (lvls := lvls) (d := d) (notIndHead_of hh)
      simp only [forEachOk, hs, visit, Bool.and_eq_true] at h
      exact Uniform.app (fun n ls hg hn => hh ⟨n, ls, by rw [getAppFn_app]; exact hg, hn⟩)
        (ihg d h.1) (iha d h.2)
  | const n ls =>
    intro d h
    by_cases hn : n ∈ ind
    · rcases step_ind (d := d) (lvls := lvls) (np := np) (e := .const n ls) rfl hn with
        ⟨hlt, _⟩ | ⟨_, hlen, hd, hls, hp⟩ | hs
      · simp [getAppArgs] at hlt
      · have : Expr.const n ls = mkAppN (.const n lvls) [] := by rw [hls]; rfl
        rw [this]
        refine Uniform.occ hn hd (Nat.le_of_eq hlen.symm) hp ?_
        intro x hx
        simp at hx
      · rw [forEachOk_none hs] at h; exact absurd h (by decide)
    · exact Uniform.const hn
  | bvar => intro _ _; exact Uniform.bvar
  | fvar => intro _ _; exact Uniform.fvar
  | sort => intro _ _; exact Uniform.sort
  | lit => intro _ _; exact Uniform.lit
  | lam t b iht ihb =>
    intro d h
    have hs := step_notInd (ind := ind) (np := np) (lvls := lvls) (d := d) (e := .lam t b)
      (fun n ls hg => by simp [getAppFn] at hg)
    simp only [forEachOk, hs, visit, Bool.and_eq_true] at h
    exact Uniform.lam (iht d h.1) (ihb (d + 1) h.2)
  | pi t b iht ihb =>
    intro d h
    have hs := step_notInd (ind := ind) (np := np) (lvls := lvls) (d := d) (e := .pi t b)
      (fun n ls hg => by simp [getAppFn] at hg)
    simp only [forEachOk, hs, visit, Bool.and_eq_true] at h
    exact Uniform.pi (iht d h.1) (ihb (d + 1) h.2)
  | letE t v b iht ihv ihb =>
    intro d h
    have hs := step_notInd (ind := ind) (np := np) (lvls := lvls) (d := d) (e := .letE t v b)
      (fun n ls hg => by simp [getAppFn] at hg)
    simp only [forEachOk, hs, visit, Bool.and_eq_true] at h
    exact Uniform.letE (iht d h.1.1) (ihv d h.1.2) (ihb (d + 1) h.2)
  | mdata x ih =>
    intro d h
    have hs := step_notInd (ind := ind) (np := np) (lvls := lvls) (d := d) (e := .mdata x)
      (fun n ls hg => by simp [getAppFn] at hg)
    simp only [forEachOk, hs, visit] at h
    exact Uniform.mdata (ih d h)
  | proj s i x ih =>
    intro d h
    have hs := step_notInd (ind := ind) (np := np) (lvls := lvls) (d := d) (e := .proj s i x)
      (fun n ls hg => by simp [getAppFn] at hg)
    simp only [forEachOk, hs, visit] at h
    exact Uniform.proj (ih d h)


theorem uniform_instantiate' {ps : List Nat} (hps : ps.length = np) :
    ∀ {d : Nat} {e : Expr}, Uniform ind np lvls d e → ∀ k, d = np + k →
      UniformFV ind lvls ps (instantiateRevFV ps e k) := by
  intro d e h
  induction h with
  | @occ d n args hn hd hl hp _ ih =>
    intro k hk
    rw [instantiateRevFV_mkAppN]
    refine UniformFV.occ hn (by rw [List.length_map, hps]; exact hl) ?_ ?_
    · intro i hi
      rw [hps] at hi
      rw [getElem?_map', hp i hi, Option.map_some, hk, instantiateRevFV_param hps k hi,
        List.getElem?_eq_getElem (hps ▸ hi)]
      rfl
    · intro x hx
      rw [hps, ← List.map_drop] at hx
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
      exact ih a ha k hk
  | app hf _ _ ihf iha =>
    intro k hk
    exact UniformFV.app (fun n ls hg => hf n ls (getAppFn_instantiateRevFV_const ps k _ hg))
      (ihf k hk) (iha k hk)
  | const hn => intro k _; exact UniformFV.const hn
  | @bvar d i =>
    intro k _
    simp only [instantiateRevFV]
    split
    · exact UniformFV.bvar
    · split
      · split
        · exact UniformFV.fvar
        · exact UniformFV.bvar
      · exact UniformFV.bvar
  | fvar => intro _ _; exact UniformFV.fvar
  | sort => intro _ _; exact UniformFV.sort
  | lit => intro _ _; exact UniformFV.lit
  | lam _ _ iht ihb =>
    intro k hk
    exact UniformFV.lam (iht k hk) (ihb (k + 1) (by rw [hk]; rfl))
  | pi _ _ iht ihb =>
    intro k hk
    exact UniformFV.pi (iht k hk) (ihb (k + 1) (by rw [hk]; rfl))
  | letE _ _ _ iht ihv ihb =>
    intro k hk
    exact UniformFV.letE (iht k hk) (ihv k hk) (ihb (k + 1) (by rw [hk]; rfl))
  | mdata _ ih => intro k hk; exact UniformFV.mdata (ih k hk)
  | proj _ ih => intro k hk; exact UniformFV.proj (ih k hk)


end

/-- Floor IND-UNIFORM-1, proved: the traversal accepts only uniform terms. -/
theorem checkUniform_sound {ind : List Name} {np : Nat} {lvls : List Level} :
    ∀ (e : Expr) (d : Nat), forEachOk (uniformStep ind np lvls) e d = true →
      Uniform ind np lvls d e :=
  checkUniform_sound'

/-- `check_uniform_ind_occs` accepts only declarations whose constructor types are uniform. -/
theorem checkUniform_spec {ind : List Name} {np : Nat} {lvls : List Level} {cs : List Expr}
    (h : checkUniform ind np lvls cs = true) : ∀ c ∈ cs, Uniform ind np lvls 0 c := by
  intro c hc
  exact checkUniform_sound c 0 (List.all_eq_true.1 h c hc)

/-- Floor IND-UNIFORM-2, proved: instantiating the parameter binders (the constructor body sits
at depth `np`; `k` more binders inside) with free variables turns `Uniform` into `UniformFV`. -/
theorem uniform_instantiate {ind : List Name} {np : Nat} {lvls : List Level} {ps : List Nat}
    (hps : ps.length = np) :
    ∀ (e : Expr) (k : Nat), Uniform ind np lvls (np + k) e →
      UniformFV ind lvls ps (instantiateRevFV ps e k) :=
  fun _ k h => uniform_instantiate' hps h k rfl

/-! ## Non-degeneracy: the check accepts `List`-like and rejects the #14576 shape -/

section Examples

private def T : Name := ["T"]

/-- `T.cons : (α : Type) → α → T α → T α` with one parameter: accepted. -/
example : checkUniform [T] 1 [] [.pi (.sort (.succ .zero))
    (.pi (.bvar 0) (.pi (.app (.const T []) (.bvar 1)) (.app (.const T []) (.bvar 2))))] = true := by
  decide

/-- A field `T Nat` in place of `T α` (non-uniform parameter): rejected. -/
example : checkUniform [T] 1 [] [.pi (.sort (.succ .zero))
    (.pi (.app (.const T []) (.const ["Nat"] [])) (.app (.const T []) (.bvar 1)))] = false := by
  decide

/-- Erasable occurrence `(fun _ => Unit) (T Nat)`: still rejected, though `whnf` would erase it. -/
example : checkUniform [T] 1 [] [.pi (.sort (.succ .zero))
    (.pi (.app (.lam (.sort (.succ .zero)) (.const ["Unit"] []))
      (.app (.const T []) (.const ["Nat"] []))) (.app (.const T []) (.bvar 1)))] = false := by
  decide

/-- Over-applied occurrence with an index: `T α 0` checks the parameter on the sub-spine. -/
example : checkUniform [T] 1 [] [.pi (.sort (.succ .zero))
    (.app (.app (.const T []) (.bvar 0)) (.lit 0))] = true := by
  decide

end Examples

end Formalization.Kernel.InductiveUniform
