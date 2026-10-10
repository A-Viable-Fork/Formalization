/-
Challenge for Formalization/Kernel/RecBuildProof.lean: the statements over the mirror and the
specification of Challenges/Kernel/RecBuild.lean (see its header). Kept as a second module, as in
the solution, so that the compiled auxiliary definitions (matchers) agree.
-/
import Challenges.Kernel.RecBuild

namespace Formalization.Kernel.RecBuild

open Formalization.Kernel.Level (Level)
open Formalization.Kernel.Expr (Expr Name)
open Formalization.Kernel.Expr.Expr (getAppFn getAppArgs mkAppN anyConst anyFVar)
open Formalization.Kernel.DeBruijn (instantiate instantiateRev abstract fvars nth rename liftRen lams subst up
  upN scons instSubst range hasFVar)
open Formalization.Kernel.Infer (Decl LCtx find mkBinding mkBindingLoop)
open Formalization.Kernel.Whnf (eqE)

/-! ## Opening with free variables -/

/-- `σ ctx`: the substitution `instantiate_rev(·, ctx)` performs: bound variable `j` becomes the
`j`-th free variable of `ctx` from the end, the ones beyond drop by `|ctx|`. -/
def sig (ctx : List Nat) : Nat → Expr := scons (fvars ctx).reverse .bvar

/-- A term opened over the free variables `ctx` (`instantiate_rev(e, ctx)`). -/
def op (ctx : List Nat) (e : Expr) : Expr := instantiateRev e (fvars ctx)

/-! ### References -/

/-! ### Shifts -/

/-- Opening a term shifted past a block `B` over a context that has `B` there is opening the
term over the context without `B`. -/
theorem op_sh (A B Cc : List Nat) (e : Expr) {s d : Nat} (hs : s = Cc.length) (hd : d = B.length) :
    op (A ++ B ++ Cc) (sh s d e) = op (A ++ Cc) e := by
  sorry

/-! ### Annotations -/

/-- A substitution whose values are variables. -/
def VarSubst (σ : Nat → Expr) : Prop := ∀ i, (∃ j, σ i = .bvar j) ∨ ∃ x, σ i = .fvar x

theorem cta_op (ctx : List Nat) (e : Expr) : cta (op ctx e) = op ctx (cta e) := by
  sorry

/-! ### Free variables and ranges -/

/-- A well-scoped term without free variables: at most `R` loose bound variables. -/
def Good (R : Nat) (e : Expr) : Prop := range e ≤ R ∧ hasFVar e = false

/-! ### Closing a telescope (`local_ctx::mk_binding`) -/

/-- A Pi or a lambda. -/
def bnd (isLam : Bool) (t r : Expr) : Expr := if isLam then .lam t r else .pi t r

def binds (isLam : Bool) : List Expr → Expr → Expr
  | [], b => b
  | t :: ts, b => bnd isLam t (binds isLam ts b)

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

/-- `mk_binding` over a telescope of declarations opened over `ctx ++ xs` gives the telescope
opened over `ctx`. -/
theorem close (isLam : Bool) (s : St) (ctx xs : List Nat) (Us : List Expr) (b : Expr)
    (ht : Tel s ctx xs Us) (hnd : xs.Nodup) (hdis : ∀ x ∈ xs, x ∉ ctx)
    (hU : GoodTel ctx.length Us) (hb : Good (ctx.length + xs.length) b) :
    mkBinding isLam false s.lctx xs (op (ctx ++ xs) b) = op ctx (binds isLam Us b) := by
  sorry

/-! ## The state: the local context only grows, the name generator only advances -/

/-- `s'` extends `s`: the generator has not gone back and the old names answer as before. -/
def Ext (s s' : St) : Prop := s.next ≤ s'.next ∧ ∀ x, x < s.next → find s'.lctx x = find s.lctx x

/-- Fresh names: increasing, between `lo` and `hi`. -/
def Fr (lo hi : Nat) (xs : List Nat) : Prop := xs.Pairwise (· < ·) ∧ ∀ x ∈ xs, lo ≤ x ∧ x < hi

/-! ## The telescope walks, when `whnf` returns its argument -/

/-- Not a Pi at the top. -/
def NotPi (e : Expr) : Prop := ∀ t b, e ≠ .pi t b

/-! ## `is_valid_ind_app` on an opened term -/

/-- What the recursor construction's fixed fields say about a declaration in telescope form. -/
structure Rel (K : Fixed) (D : DeclD) : Prop where
  lvls : K.lvls = D.lvls
  np : K.np = D.np
  plen : K.params.length = D.np
  inds : K.inds = D.inds

theorem findValid_op {K : Fixed} {D : DeclD} (hK : Rel K D) (rest : List Nat)
    (hnd : (K.params ++ rest).Nodup) (t : Expr) (ht : hasFVar t = false) :
    ∀ (inds : List (Name × Nat)) (i : Nat),
      findValid K (op (K.params ++ rest) t) inds i = (D.validD rest.length t inds i).map Prod.fst := by
  sorry

theorem getIIndices_op {K : Fixed} {D : DeclD} (hK : Rel K D) (rest : List Nat)
    (hnd : (K.params ++ rest).Nodup) (t : Expr) (ht : hasFVar t = false) :
    getIIndices K (op (K.params ++ rest) t) =
      (D.validD rest.length t D.inds 0).map (fun r => (r.1, r.2.map (op (K.params ++ rest)))) := by
  sorry

/-! ## The walks over the declaration's telescopes -/

/-- `is_rec_argument` on an opened field type: its answer is the specification's `recShape`. -/
theorem isRecArg_spec (C : Cfg) (hW : ∀ Γ e, C.whnf Γ e = e) {K : Fixed} {D : DeclD} (hK : Rel K D)
    (bu : List Nat) (B : Expr) (hB : hasFVar B = false) (hfuel : (stripPis B).1.length ≤ C.fuel)
    (s : St) (hnd : (K.params ++ bu).Nodup) (hlt : ∀ y ∈ K.params ++ bu, y < s.next) :
    ∃ s', isRecArg C K s (op (K.params ++ bu) B) =
      some ((D.recShape bu.length B).map (fun h => h.2.1), s') ∧ Ext s s' := by
  sorry

/-! ## Scoping of the specification's pieces -/

/-- The annotation names. -/
def annotNames : List Name := [optParamN, autoParamN, outParamN, semiOutParamN]

/-! ## Moving telescope declarations to another context -/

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

/-! ## `mk_rec_infos`, first loop: motives -/

/-- A type of the declaration, as `encode` hands it to the kernel. -/
def encT (D : DeclD) (T : TypeD) : IndType :=
  ⟨T.name, D.indType T, T.ctors.map (fun c => (c.name, D.ctorType T c))⟩

/-- The major premise's type over the parameters and indices: `I params is`. -/
def majorD (D : DeclD) (T : TypeD) : Expr :=
  mkAppN (.const T.name D.lvls) (bvars T.idx.length D.np ++ bvars 0 T.idx.length)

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

/-! ## `mk_rec_infos`, second loop: inductive hypotheses and minor premises -/

/-! ## `mk_rec_rules` -/

/-! ### Scoping of the header -/

/-- The header: parameters, motives and minor premises, declared as the specification says. -/
structure HeaderOK (D : DeclD) (elim : Level) (s : St) (P Cs ms : List Nat) : Prop where
  params : Tel s [] P (D.params.map cta)
  motives : Tel s P Cs (D.motives elim 0 D.types)
  minors : Tel s (P ++ Cs) ms (D.minors D.types.length 0 D.ctors)
  plen : P.length = D.np
  clen : Cs.length = D.types.length
  mlen : ms.length = D.ctors.length
  nodup : (P ++ Cs ++ ms).Nodup

/-! ## `declare_recursors` -/

/-! ## The construction is the specification -/

/-- **Main theorem.** On a well-formed declaration in telescope form, with `whnf` returning its
argument (the declaration's telescopes are already in weak head normal form), the kernel's
recursor construction produces exactly the specification's recursors: names, universe
parameters, types, counts, rules, K and unsafe flags. -/
theorem build_encode (C : Cfg) (hW : ∀ Γ e, C.whnf Γ e = e) (hv : C.variant = .faithful) (D : DeclD) (hD : WF C D)
    (s : St) : build C D.encode s = some (spec C D) := by
  sorry

/-! ## The shape the iota rule relies on, and the gates -/

/-- The recursor's type has `nparams + nmotives + nminors + nindices + 1` binders, the last the
major premise `I_d params indices`: the major premise sits at `get_major_idx()`, as
`inductive_reduce_rec` (TB-K-RECREDUCE) reads it. -/
theorem recTy_binders (D : DeclD) (elim : Level) (d : Nat) (T : TypeD) :
    ∃ L m, (stripPis (D.recTy elim d T)).1 = L ++ [m] ∧
      L.length = D.np + D.types.length + D.ctors.length + T.idx.length ∧ getAppFn m = .const T.name D.lvls := by
  sorry

/-- Each rule's right-hand side is a lambda over exactly the header and the constructor's fields,
and records that number of fields: `inductive_reduce_rec` applies it to `nparams + nmotives +
nminors` arguments of the recursor and the last `nfields` arguments of the major premise
(TB-K-RECREDUCE, `reduceRec_eq_some_iff`), so the beta reduct is the minor premise applied to the
fields and the recursive calls. -/
theorem ruleRhs_binders (D : DeclD) (elim : Level) (rlvls : List Level) (m : Nat) (c : CtorD) :
    ∃ L b, D.ruleRhs elim rlvls m c = lams L b ∧
      L.length = D.np + D.types.length + D.ctors.length + c.fields.length ∧ ∀ t b', b ≠ .lam t b' := by
  sorry

theorem rules_shape (D : DeclD) (elim : Level) (rlvls : List Level) :
    ∀ (m : Nat) (cs : List CtorD), (D.rules elim rlvls m cs).map (fun r => (r.cnstr, r.nfields)) =
      cs.map (fun c => (c.name, c.fields.length)) := by
  sorry

/-- The motive's universe follows TB-K-INDELIM's gate: zero exactly when the gate refuses large
elimination, a fresh parameter (added first to the recursor's) otherwise. -/
theorem specElim_gate (C : Cfg) (s : Formalization.Kernel.InductiveElim.Shape)
    (hs : C.elimZero = Formalization.Kernel.InductiveElim.elimOnlyAtZero s) (lps : List Nat) :
    (specElim C lps = .zero ↔ ¬ Formalization.Kernel.InductiveElim.LargeElim s) ∧
      (Formalization.Kernel.InductiveElim.LargeElim s →
        specElim C lps = .param (elimName C.cand lps) ∧
        recLParams (specElim C lps) lps = elimName C.cand lps :: lps) := by
  sorry

/-- The K flag of every recursor is TB-K-INDELIM's `init_K_target`. -/
theorem spec_k (C : Cfg) (D : DeclD) (s : Formalization.Kernel.InductiveElim.Shape)
    (hk : C.kTarget = Formalization.Kernel.InductiveElim.kTarget s) :
    ∀ r ∈ spec C D, (r.k = true ↔ Formalization.Kernel.InductiveElim.KTarget s) := by
  sorry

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
  sorry

/-- The specification gives the textbook type and rule, and so does the mirror (`build_encode`). -/
theorem natD_spec : eqList ((spec exC natD).map (·.type)) [natRecTy] = true ∧
    eqList ((spec exC natD).flatMap (fun r => r.rules.map (·.rhs))).tail [natSuccRule] = true := by
  sorry

theorem natD_build : build exC natD.encode ⟨[], 0⟩ = some (spec exC natD) := by
  sorry

/-- The three wrong constructions are refuted on `N`: without inductive hypotheses, with the motive
universe ignoring the gate (when the gate says Prop only), with the minor premises reversed. -/
theorem noIH_refuted :
    eqList (((build { exC with variant := .noIH } natD.encode ⟨[], 0⟩).getD []).map (·.type))
      (((build exC natD.encode ⟨[], 0⟩).getD []).map (·.type)) = false := by
  sorry

theorem motiveIgnoresGate_refuted :
    eqList (((build { exC with elimZero := true, variant := .motiveIgnoresGate } natD.encode ⟨[], 0⟩).getD []).map (·.type))
      (((build { exC with elimZero := true } natD.encode ⟨[], 0⟩).getD []).map (·.type)) = false := by
  sorry

theorem reverseMinors_refuted :
    eqList (((build { exC with variant := .reverseMinors } natD.encode ⟨[], 0⟩).getD []).map (·.type))
      (((build exC natD.encode ⟨[], 0⟩).getD []).map (·.type)) = false := by
  sorry

end Examples

end Formalization.Kernel.RecBuild
