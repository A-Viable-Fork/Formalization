/-
Nested-inductive elimination is undone exactly by restoration, on constructor types
(src/kernel/inductive.cpp at 470d5ce: `elim_nested_inductive_fn`, `replace_if_nested`,
`replace_params`, `get_params`, `elim_nested_inductive_result::restore_nested`; receipts K062,
K063 and the pending K700 to K7xx in reports/nested/receipts-pending.json). This was blueprint
floor IND-NESTED-1 (Blueprint/Kernel/InductiveNested.lean, `restore_eliminateCtor`), paid here.

The kernel checks a nested declaration (`Tree α` with a field `List (Tree α)`) by translating it to
a mutual one: each nested occurrence `I Ds is` becomes `Iaux As is`, where `Iaux` is a fresh
`_nested.*` copy of `I` specialised to `Ds`, and `As` are the declaration's parameters. The mutual
declaration is checked, then every constant it produced is rewritten back (`restore_nested`) and
added without being checked again, apart from the defensive re-checks of #14621. What the kernel
trusts is that the declaration it adds is the declaration it checked, read back.

What is proved.
* `restore_eliminateCtor`: for a constructor type `c` with no free variable
  (`check_no_metavar_no_fvar`, #14607), no loose bound variable, and no `_nested` name
  (`check_no_nested_aux`, #14616), eliminating its nested occurrences over parameters `As` against
  the final table and restoring over fresh distinct `As'` gives back `c`.
  `restore_guarded` discharges the reserved-name hypothesis from the guard (TB-K-NESTEDGUARD).
* The parameter round trip (`restore_rewritten`): the table key is `I Ds` re-expressed over
  `m_params` (`replace_params`), and restoration reads it back over `As'`. The three
  `abstract`/`instantiate_rev` passes compose to the renaming `rn As As'` because `Ds` has no loose
  bound variable (the `is_nested_inductive_app` check, which throws otherwise) and its free
  variables are among `As`: `abstract_instRev` (instantiate then abstract distinct variables is the
  identity) and `rename_shift` (the renaming is offset-independent on terms closed above the offset).
* The simulation (`restore_replaceM`): restoration, top down, rewrites exactly the nodes
  elimination rewrote. A node elimination left alone has the head it had (`elim_head`, through
  `replaceIfNested_app`: if `I Ds is` is rewritten so is `I Ds is a`), so its head carries no
  `_nested` name and restoration leaves it alone too (`restore_kept`).
* Telescopes: opening a `Π` telescope with `ys` instantiates domain `i` with the first `i` and the
  body with all (`open_piTele`, from `instRev_inst1`); closing builds the telescope of abstracted
  domains (`close_piTele`); a successful `openBinders false` consumed a telescope (`open_shape`).

The blueprint statement was false (`blueprintStatement_false`, `blueprintStatement_false'`), on two
counts. (1) It did not ask `c` to be closed in bound variables: `openBinders` lowers a loose
variable and `closeBinders` does not raise it (`loose_breaks`: `Π (α : Sort 0), #5` comes back as
`Π (α : Sort 0), #3`). The kernel never restores such a type: a loose variable of `c` survives
elimination, and `add_inductive_fn` runs `tc().check` on every constructor type of the auxiliary
declaration (check_constructors), which rejects loose bound variables. (2) It let the
recursor-name map answer for an auxiliary type's name: with no parameters and no indices a nested
occurrence becomes the bare constant `_nested.List_1`, and restoration consults the map before
the auxiliary table (`recMap_breaks`). The kernel restores constructor types with the empty map
(`res.restore_nested(cnstr_info.get_type(), aux_env)`), and for recursors the map's keys are
`X.rec` for auxiliary `X`, never an auxiliary type's own name (whose last component ends in
`_<idx>` by `append_after`). So the corrected hypotheses `hbv` and `hrecAux` cost nothing in the
kernel. The blueprint's `hdisj` (`As` disjoint from `m_params`) is not needed and is dropped.

Modelling choices (as in the blueprint). The elimination loop is abstracted by its final state
(`NestedCtx`); where the C++ would extend the table the mirror throws. The auxiliary environment
is abstracted by the two lookups restoration makes (`aux2nested`, `auxCtor`), every name they
answer for under `_nested`. Structural equality of terms (`p.first == Iparams`) is `exprEq`,
written out, with `exprEq_iff`; the derived `DecidableEq` of `Expr` is not used. Binder names and
info are not modelled. Not covered: recursor types and rules (the next floor down, needing a mirror
of `mk_rec_infos`/`mk_rec_rules`), the typing claim of #14576, and the elimination loop that builds
the table.

No theorem here reaches `omega`, `Nat.gcd`, `Lean.Syntax` or `LawfulGetElem`
(tests/KernelExposure.lean).

Crux record (CONTRACT.md). Hard step: the parameter round trip, three `abstract`/`instantiate_rev`
passes composing to a renaming. Disposition: proved (`restore_rewritten`, by `abstract_instRev`
and `rename_shift`), by the route the blueprint planned. Second: that every node restoration
rewrites was produced by elimination. Disposition: proved (`elim_head`, `restore_kept`).
-/
import Formalization.Kernel.NestedGuard
import Formalization.Kernel.DeBruijn

namespace Formalization.Kernel.InductiveNested

open Formalization.Kernel.Level (Level)
open Formalization.Kernel.Expr
open Formalization.Kernel.Expr.Expr
open Formalization.Kernel.NestedGuard (nestedPrefix guardDecl IndType guardDecl_restore_hyp)
open Formalization.Kernel.DeBruijn (nth nth_reverse nodup_nth sub_one_sub_lt sub_one_sub_add len_reverse)

/-! ## Structural equality, written out -/

/-- Structural equality of levels. Written out: the derived instance's auxiliary definitions are
private to their module, so a challenge could not restate them. -/
def levelEq : Level → Level → Bool
  | .zero, .zero => true
  | .succ a, .succ b => levelEq a b
  | .max a b, .max c d => levelEq a c && levelEq b d
  | .imax a b, .imax c d => levelEq a c && levelEq b d
  | .param m, .param n => m == n
  | _, _ => false

/-- Structural equality of level lists. -/
def levelsEq : List Level → List Level → Bool
  | [], [] => true
  | a :: as, b :: bs => levelEq a b && levelsEq as bs
  | _, _ => false

/-- Structural equality of terms (`operator==` on `expr`, binder names and info not modelled). -/
def exprEq : Expr → Expr → Bool
  | .bvar i, .bvar j => i == j
  | .fvar i, .fvar j => i == j
  | .sort a, .sort b => levelEq a b
  | .const m as, .const n bs => m == n && levelsEq as bs
  | .app f a, .app g b => exprEq f g && exprEq a b
  | .lam f a, .lam g b => exprEq f g && exprEq a b
  | .pi f a, .pi g b => exprEq f g && exprEq a b
  | .letE t v b, .letE t' v' b' => exprEq t t' && exprEq v v' && exprEq b b'
  | .lit i, .lit j => i == j
  | .mdata e, .mdata e' => exprEq e e'
  | .proj s i e, .proj s' i' e' => s == s' && i == i' && exprEq e e'
  | _, _ => false

/-! ## The mirror (Blueprint/Kernel/InductiveNested.lean, with `==` written out) -/

/-- `replace(e, f)` with the binder offset: top down, a node the callback rewrites is not
descended into. The callback may throw. -/
def replaceM (f : Expr → Nat → Except Unit (Option Expr)) : Expr → Nat → Except Unit Expr
  | e@(.app g a), k => do
    match ← f e k with
    | some r => pure r
    | none => do let g' ← replaceM f g k; let a' ← replaceM f a k; pure (.app g' a')
  | e@(.lam t b), k => do
    match ← f e k with
    | some r => pure r
    | none => do let t' ← replaceM f t k; let b' ← replaceM f b (k + 1); pure (.lam t' b')
  | e@(.pi t b), k => do
    match ← f e k with
    | some r => pure r
    | none => do let t' ← replaceM f t k; let b' ← replaceM f b (k + 1); pure (.pi t' b')
  | e@(.letE t v b), k => do
    match ← f e k with
    | some r => pure r
    | none => do
      let t' ← replaceM f t k; let v' ← replaceM f v k; let b' ← replaceM f b (k + 1)
      pure (.letE t' v' b')
  | e@(.mdata x), k => do
    match ← f e k with
    | some r => pure r
    | none => do let x' ← replaceM f x k; pure (.mdata x')
  | e@(.proj s i x), k => do
    match ← f e k with
    | some r => pure r
    | none => do let x' ← replaceM f x k; pure (.proj s i x')
  | e, k => do
    match ← f e k with
    | some r => pure r
    | none => pure e

/-- Consume one binder per free variable, instantiating it (`get_params`; restoration also
accepts `fun` binders). Returns the binder domains and the body. -/
def openBinders (lamOk : Bool) : List Nat → Expr → Except Unit (List Expr × Expr)
  | [], e => .ok ([], e)
  | x :: xs, .pi t b => do
    let (ds, body) ← openBinders lamOk xs (instantiate1 (.fvar x) b 0)
    pure (t :: ds, body)
  | x :: xs, .lam t b =>
    if lamOk then do
      let (ds, body) ← openBinders lamOk xs (instantiate1 (.fvar x) b 0)
      pure (t :: ds, body)
    else .error ()
  | _ :: _, _ => .error ()

/-- `local_ctx::mk_pi(fvars, e)` (or `mk_lambda`): abstract the body over all free variables and
domain `i` over the first `i`, and wrap. -/
def closeBinders (isPi : Bool) (xs : List Nat) (doms : List Expr) (body : Expr) : Expr :=
  go xs.length (abstractFV xs body 0)
where
  go : Nat → Expr → Expr
    | 0, e => e
    | i + 1, e =>
      let d := abstractFV (xs.take i) (doms.getD i default) 0
      go i (if isPi then .pi d e else .lam d e)

/-- The final state of `elim_nested_inductive_fn`. -/
structure NestedCtx where
  /-- Inductive types of the environment, with their number of parameters. -/
  envNParams : Name → Option Nat
  /-- Names of every type in the auxiliary declaration (`m_new_types`). -/
  newTypes : List Name
  /-- `m_params`. -/
  params : List Nat
  /-- `m_nested_aux`: `I Ds` over `m_params`, and the auxiliary type's name. -/
  table : List (Expr × Name)
  /-- `m_lvls`. -/
  lvls : List Level

/-- `is_nested_inductive_app`: `some np` when `e` is `I Ds is` with `I` an inductive type of the
environment with `np` parameters and `Ds` mentioning a type of the declaration; throws when such
`Ds` has loose bound variables. -/
def isNestedApp (ctx : NestedCtx) (e : Expr) : Except Unit (Option Nat) :=
  match e, getAppFn e with
  | .app _ _, .const I _ =>
    match ctx.envNParams I with
    | none => .ok none
    | some np =>
      let args := getAppArgs e
      if args.length < np then .ok none
      else
        let ds := args.take np
        if ds.any (anyConst (fun n => ctx.newTypes.contains n)) then
          if ds.any hasLooseBVars then .error () else .ok (some np)
        else .ok none
  | _, _ => .ok none

/-- `replace_params(e, As)`: re-express a term over `As` as one over `m_params`. -/
def replaceParams (ctx : NestedCtx) (As : List Nat) (e : Expr) : Expr :=
  instantiateRevFV ctx.params (abstractFV As e 0) 0

/-- `replace_if_nested` against the final table. -/
def replaceIfNested (ctx : NestedCtx) (As : List Nat) (e : Expr) : Except Unit (Option Expr) := do
  match ← isNestedApp ctx e with
  | none => pure none
  | some np =>
    let args := getAppArgs e
    let key := replaceParams ctx As (mkAppN (getAppFn e) (args.take np))
    match ctx.table.find? (fun p => exprEq p.1 key) with
    | some (_, aux) =>
      pure (some (mkAppN (mkAppN (.const aux ctx.lvls) (As.map .fvar)) (args.drop np)))
    | none => .error ()  -- the C++ creates the auxiliary types here; outside this floor

/-- One constructor type through the main elimination loop: open the parameters as `As`,
replace every nested occurrence, close. -/
def eliminateCtor (ctx : NestedCtx) (As : List Nat) (c : Expr) : Except Unit Expr := do
  if As.length ≠ ctx.params.length then .error () else
  let (doms, body) ← openBinders false As c
  let body' ← replaceM (fun t _ => replaceIfNested ctx As t) body 0
  pure (closeBinders true As doms body')

/-- What restoration reads from the auxiliary environment and the recursor-name map. -/
structure RestoreCtx where
  /-- `m_aux2nested`. -/
  aux2nested : Name → Option Expr
  /-- `get_nested_if_aux_constructor`: for a constructor of an auxiliary type, the nested
  occurrence and the auxiliary type's name. -/
  auxCtor : Name → Option (Expr × Name)
  /-- `aux_rec_name_map`. -/
  recMap : Name → Option Name

/-- The `replace` callback of `restore_nested`, after the parameters are opened as `As`. -/
def restoreStep (params : List Nat) (rc : RestoreCtx) (As : List Nat) (t : Expr) :
    Except Unit (Option Expr) :=
  let np := params.length
  let viaRec : Option Expr := match t with
    | .const n ls => (rc.recMap n).map (fun r => .const r ls)
    | _ => none
  match viaRec with
  | some r => .ok (some r)
  | none =>
    match getAppFn t with
    | .const fn _ =>
      let args := getAppArgs t
      match rc.aux2nested fn with
      | some nested =>
        if args.length < np then .error ()
        else .ok (some (mkAppN (instantiateRevFV As (abstractFV params nested 0) 0) (args.drop np)))
      | none =>
        match rc.auxCtor fn with
        | some (nested, auxI) =>
          if args.length < np then .error ()
          else
            let newNested := instantiateRevFV As (abstractFV params nested 0) 0
            match getAppFn newNested with
            | .const I ls =>
              .ok (some (mkAppN (mkAppN (.const (replacePrefix fn auxI I) ls)
                (getAppArgs newNested)) (args.drop np)))
            | _ => .error ()
        | none => .ok none
    | _ => .ok none

/-- `restore_nested(e)`, opening the parameters as the fresh free variables `As`. -/
def restoreNested (params : List Nat) (rc : RestoreCtx) (As : List Nat) (e : Expr) :
    Except Unit Expr := do
  if As.length ≠ params.length then .error () else
  let isPi := match e with | .pi .. => true | _ => false
  let (doms, body) ← openBinders true As e
  let body' ← replaceM (fun t _ => restoreStep params rc As t) body 0
  pure (closeBinders isPi As doms body')

/-! ## Equality -/

theorem levelEq_iff : ∀ a b : Level, levelEq a b = true ↔ a = b := by
  intro a
  induction a with
  | zero => intro b; cases b <;> simp [levelEq]
  | succ a ih => intro b; cases b <;> simp [levelEq, ih]
  | max a a' ih ih' => intro b; cases b <;> simp [levelEq, ih, ih']
  | imax a a' ih ih' => intro b; cases b <;> simp [levelEq, ih, ih']
  | param m => intro b; cases b <;> simp [levelEq]

theorem levelsEq_iff : ∀ as bs : List Level, levelsEq as bs = true ↔ as = bs
  | [], [] => by simp [levelsEq]
  | [], _ :: _ => by simp [levelsEq]
  | _ :: _, [] => by simp [levelsEq]
  | a :: as, b :: bs => by simp [levelsEq, levelEq_iff, levelsEq_iff as bs]

theorem exprEq_iff : ∀ a b : Expr, exprEq a b = true ↔ a = b := by
  intro a
  induction a with
  | bvar i => intro b; cases b <;> simp [exprEq]
  | fvar i => intro b; cases b <;> simp [exprEq]
  | sort l => intro b; cases b <;> simp [exprEq, levelEq_iff]
  | const n ls => intro b; cases b <;> simp [exprEq, levelsEq_iff]
  | app f a ihf iha => intro b; cases b <;> simp [exprEq, ihf, iha]
  | lam f a ihf iha => intro b; cases b <;> simp [exprEq, ihf, iha]
  | pi f a ihf iha => intro b; cases b <;> simp [exprEq, ihf, iha]
  | letE t v c iht ihv ihc => intro b; cases b <;> simp [exprEq, iht, ihv, ihc, Bool.and_assoc]
  | lit i => intro b; cases b <;> simp [exprEq]
  | mdata e ih => intro b; cases b <;> simp [exprEq, ih]
  | proj s i e ih => intro b; cases b <;> simp [exprEq, ih, Bool.and_assoc]


/-! ## Positions in a list of free variables -/

theorem getElem?_nth {α : Type} (d : α) : ∀ (l : List α) (i : Nat), i < l.length → l[i]? = some (nth d l i)
  | [], _, h => absurd h (Nat.not_lt_zero _)
  | _ :: _, 0, _ => rfl
  | _ :: l, i + 1, h => by
      simp only [List.getElem?_cons_succ]
      exact getElem?_nth d l i (Nat.lt_of_succ_lt_succ h)

theorem findIdx_some {x : Nat} : ∀ (l : List Nat) (j : Nat), l.findIdx? (· == x) = some j →
    j < l.length ∧ nth 0 l j = x
  | [], _, h => by simp [List.findIdx?_nil] at h
  | a :: l, j, h => by
      rw [List.findIdx?_cons] at h
      by_cases ha : (a == x) = true
      · simp only [ha, ite_true] at h
        cases h
        exact ⟨Nat.succ_pos _, (beq_iff_eq.mp ha)⟩
      · simp only [ha, Bool.false_eq_true, ite_false] at h
        cases hl : l.findIdx? (· == x) with
        | none => rw [hl] at h; cases h
        | some j' =>
            rw [hl] at h
            cases h
            have := findIdx_some l j' hl
            exact ⟨Nat.succ_lt_succ this.1, this.2⟩

theorem findIdx_of {x : Nat} : ∀ (l : List Nat) (j : Nat), j < l.length → nth 0 l j = x →
    (∀ i, i < j → nth 0 l i ≠ x) → l.findIdx? (· == x) = some j
  | [], _, h, _, _ => absurd h (Nat.not_lt_zero _)
  | a :: l, 0, _, hx, _ => by
      have ha : (a == x) = true := beq_iff_eq.mpr (show a = x from hx)
      simp only [List.findIdx?_cons, ha, ite_true]
  | a :: l, j + 1, hj, hx, hlt => by
      have ha : ¬ (a == x) = true := fun h => hlt 0 (Nat.succ_pos _) (beq_iff_eq.mp h)
      simp only [List.findIdx?_cons, ha, Bool.false_eq_true, ite_false]
      rw [findIdx_of l j (Nat.lt_of_succ_lt_succ hj) hx
          (fun i hi => hlt (i + 1) (Nat.succ_lt_succ hi))]
      rfl

theorem revIndexOf_eq (xs : List Nat) (x : Nat) : revIndexOf xs x = xs.reverse.findIdx? (· == x) := by
  unfold revIndexOf
  cases xs.reverse.findIdx? (· == x) <;> rfl

/-- What `abstract` finds: a position from the end holding the variable. -/
theorem revIndexOf_some {xs : List Nat} {x j : Nat} (h : revIndexOf xs x = some j) :
    j < xs.length ∧ nth 0 xs (xs.length - 1 - j) = x := by
  rw [revIndexOf_eq] at h
  have := findIdx_some _ _ h
  rw [len_reverse] at this
  exact ⟨this.1, by rw [← nth_reverse 0 xs j this.1]; exact this.2⟩

/-- With distinct variables, `abstract` finds the one position. -/
theorem revIndexOf_of_nodup {xs : List Nat} (hnd : xs.Nodup) {j x : Nat} (hj : j < xs.length)
    (hx : nth 0 xs (xs.length - 1 - j) = x) : revIndexOf xs x = some j := by
  rw [revIndexOf_eq]
  refine findIdx_of _ _ (by rw [len_reverse]; exact hj) (by rw [nth_reverse 0 xs j hj]; exact hx) ?_
  intro i hi he
  have hi' : i < xs.length := Nat.lt_trans hi hj
  rw [nth_reverse 0 xs i hi'] at he
  have := nodup_nth 0 hnd _ _ (sub_one_sub_lt hi') (sub_one_sub_lt hj) (he.trans hx.symm)
  have h1 : xs.length - 1 - (xs.length - 1 - i) = i := Nat.sub_sub_self (Nat.le_sub_one_of_lt hi')
  have h2 : xs.length - 1 - (xs.length - 1 - j) = j := Nat.sub_sub_self (Nat.le_sub_one_of_lt hj)
  rw [this, h2] at h1
  exact Nat.lt_irrefl _ (h1 ▸ hi)

theorem instRev_bvar_lt (ps : List Nat) {i k : Nat} (h : i < k) :
    instantiateRevFV ps (.bvar i) k = .bvar i := by
  simp only [instantiateRevFV, h, ite_true]

theorem instRev_bvar_in (ps : List Nat) (k : Nat) {j : Nat} (h : j < ps.length) :
    instantiateRevFV ps (.bvar (k + j)) k = .fvar (nth 0 ps (ps.length - 1 - j)) := by
  have h1 : ¬ k + j < k := Nat.not_lt_of_le (Nat.le_add_right _ _)
  simp only [instantiateRevFV, h1, ite_false, Nat.add_sub_cancel_left, h, ite_true,
    getElem?_nth 0 ps _ (sub_one_sub_lt h)]

theorem instRev_bvar_ge (ps : List Nat) {i k : Nat} (h : k + ps.length ≤ i) :
    instantiateRevFV ps (.bvar i) k = .bvar (i - ps.length) := by
  have h1 : ¬ i < k := Nat.not_lt_of_le (Nat.le_trans (Nat.le_add_right _ _) h)
  have h2 : ¬ i - k < ps.length :=
    Nat.not_lt_of_le (Nat.le_sub_of_add_le (by rw [Nat.add_comm]; exact h))
  simp only [instantiateRevFV, h1, h2, ite_false]

theorem instRev_nil : ∀ (e : Expr) (k : Nat), instantiateRevFV [] e k = e := by
  intro e
  induction e with
  | bvar i =>
      intro k
      by_cases h : i < k
      · exact instRev_bvar_lt [] h
      · rw [instRev_bvar_ge [] (Nat.le_of_not_lt h)]; rfl
  | fvar | sort | const | lit => intro _; rfl
  | app f a ihf iha => intro k; simp only [instantiateRevFV, ihf, iha]
  | lam t b iht ihb | pi t b iht ihb => intro k; simp only [instantiateRevFV, iht, ihb]
  | letE t v b iht ihv ihb => intro k; simp only [instantiateRevFV, iht, ihv, ihb]
  | mdata e ih | proj _ _ e ih => intro k; simp only [instantiateRevFV, ih]

theorem abstract_nil : ∀ (e : Expr) (k : Nat), abstractFV [] e k = e := by
  intro e
  induction e with
  | fvar x => intro k; simp only [abstractFV, revIndexOf_eq]; rfl
  | bvar | sort | const | lit => intro _; rfl
  | app f a ihf iha => intro k; simp only [abstractFV, ihf, iha]
  | lam t b iht ihb | pi t b iht ihb => intro k; simp only [abstractFV, iht, ihb]
  | letE t v b iht ihv ihb => intro k; simp only [abstractFV, iht, ihv, ihb]
  | mdata e ih | proj _ _ e ih => intro k; simp only [abstractFV, ih]


/-! ## The renaming lemmas: three passes of `abstract` and `instantiate_rev` -/

/-- Instantiating distinct free variables that do not occur, then abstracting them, is the
identity on terms whose loose bound variables are the instantiated ones. -/
theorem abstract_instRev (ps : List Nat) (hnd : ps.Nodup) : ∀ (X : Expr) (k : Nat),
    anyFVar (fun _ => true) X = false → hasLooseBVarGE X (k + ps.length) = false →
    abstractFV ps (instantiateRevFV ps X k) k = X := by
  intro X
  induction X with
  | bvar i =>
      intro k _ hl
      by_cases hk : i < k
      · rw [instRev_bvar_lt ps hk]; rfl
      · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt hk)
        have hj : j < ps.length := by
          have : ¬ k + ps.length ≤ k + j := by simpa [hasLooseBVarGE] using hl
          exact Nat.lt_of_add_lt_add_left (Nat.lt_of_not_le this)
        rw [instRev_bvar_in ps k hj]
        simp only [abstractFV, revIndexOf_of_nodup hnd hj rfl]
  | fvar x => intro _ hf _; simp [anyFVar] at hf
  | sort | const | lit => intro _ _ _; rfl
  | app f a ihf iha =>
      intro k hf hl
      simp only [anyFVar, hasLooseBVarGE, Bool.or_eq_false_iff] at hf hl
      simp only [instantiateRevFV, abstractFV, ihf k hf.1 hl.1, iha k hf.2 hl.2]
  | lam t b iht ihb | pi t b iht ihb =>
      intro k hf hl
      simp only [anyFVar, hasLooseBVarGE, Bool.or_eq_false_iff] at hf hl
      have hb : hasLooseBVarGE b (k + 1 + ps.length) = false := by
        rw [Nat.add_right_comm]; exact hl.2
      simp only [instantiateRevFV, abstractFV, iht k hf.1 hl.1, ihb (k + 1) hf.2 hb]
  | letE t v b iht ihv ihb =>
      intro k hf hl
      simp only [anyFVar, hasLooseBVarGE, Bool.or_eq_false_iff] at hf hl
      have hb : hasLooseBVarGE b (k + 1 + ps.length) = false := by
        rw [Nat.add_right_comm]; exact hl.2
      simp only [instantiateRevFV, abstractFV, iht k hf.1.1 hl.1.1, ihv k hf.1.2 hl.1.2,
        ihb (k + 1) hf.2 hb]
  | mdata e ih | proj _ _ e ih =>
      intro k hf hl
      simp only [anyFVar, hasLooseBVarGE] at hf hl
      simp only [instantiateRevFV, abstractFV, ih k hf hl]

/-- The renaming `instantiate_rev(abstract(e, xs), ys)` does not depend on the offset it is
taken at, on terms with no loose bound variable above the offset. -/
theorem rename_shift (xs ys : List Nat) (hl : xs.length ≤ ys.length) : ∀ (e : Expr) (m k : Nat),
    hasLooseBVarGE e m = false →
    instantiateRevFV ys (abstractFV xs e (k + m)) (k + m) =
      instantiateRevFV ys (abstractFV xs e m) m := by
  intro e
  induction e with
  | bvar i =>
      intro m k h
      have hi : i < m := Nat.lt_of_not_le (by simpa [hasLooseBVarGE] using h)
      show instantiateRevFV ys (.bvar i) (k + m) = instantiateRevFV ys (.bvar i) m
      rw [instRev_bvar_lt ys hi, instRev_bvar_lt ys (Nat.lt_of_lt_of_le hi (Nat.le_add_left m k))]
  | fvar x =>
      intro m k _
      cases hr : revIndexOf xs x with
      | none => simp only [abstractFV, hr, instantiateRevFV]
      | some j =>
          have hj := Nat.lt_of_lt_of_le (revIndexOf_some hr).1 hl
          simp only [abstractFV, hr]
          rw [instRev_bvar_in ys _ hj, instRev_bvar_in ys _ hj]
  | sort | const | lit => intro _ _ _; rfl
  | app f a ihf iha =>
      intro m k h
      simp only [hasLooseBVarGE, Bool.or_eq_false_iff] at h
      simp only [abstractFV, instantiateRevFV, ihf m k h.1, iha m k h.2]
  | lam t b iht ihb | pi t b iht ihb =>
      intro m k h
      simp only [hasLooseBVarGE, Bool.or_eq_false_iff] at h
      have := ihb (m + 1) k h.2
      simp only [abstractFV, instantiateRevFV, iht m k h.1]
      rw [Nat.add_assoc, this]
  | letE t v b iht ihv ihb =>
      intro m k h
      simp only [hasLooseBVarGE, Bool.or_eq_false_iff] at h
      have := ihb (m + 1) k h.2
      simp only [abstractFV, instantiateRevFV, iht m k h.1.1, ihv m k h.1.2]
      rw [Nat.add_assoc, this]
  | mdata e ih | proj _ _ e ih =>
      intro m k h
      simp only [hasLooseBVarGE] at h
      simp only [abstractFV, instantiateRevFV, ih m k h]

/-- Opening one more binder outside a block of `ys`: instantiating the outer variable first and
the block after is instantiating the longer block. -/
theorem instRev_inst1 (y : Nat) (ys : List Nat) : ∀ (B : Expr) (k : Nat),
    instantiateRevFV ys (instantiate1 (.fvar y) B (k + ys.length)) k =
      instantiateRevFV (y :: ys) B k := by
  intro B
  induction B with
  | bvar i =>
      intro k
      by_cases h1 : i < k + ys.length
      · have hi : instantiate1 (.fvar y) (.bvar i) (k + ys.length) = .bvar i := by
          simp only [instantiate1, h1, ite_true]
        rw [hi]
        by_cases h2 : i < k
        · rw [instRev_bvar_lt _ h2, instRev_bvar_lt _ h2]
        · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt h2)
          have hj : j < ys.length := Nat.lt_of_add_lt_add_left h1
          have hj' : j < (y :: ys).length := Nat.lt_succ_of_lt hj
          rw [instRev_bvar_in _ k hj, instRev_bvar_in _ k hj']
          show Expr.fvar _ = Expr.fvar (nth 0 (y :: ys) (ys.length + 1 - 1 - j))
          rw [Nat.add_sub_cancel, ← sub_one_sub_add hj]
          rfl
      · by_cases h3 : i = k + ys.length
        · subst h3
          have hi : instantiate1 (.fvar y) (.bvar (k + ys.length)) (k + ys.length) = .fvar y := by
            simp only [instantiate1, Nat.lt_irrefl, ite_false, ite_true]; rfl
          rw [hi, instRev_bvar_in (y :: ys) k (Nat.lt_succ_self ys.length)]
          show Expr.fvar y = Expr.fvar (nth 0 (y :: ys) (ys.length + 1 - 1 - ys.length))
          rw [Nat.add_sub_cancel, Nat.sub_self]
          rfl
        · have hgt : k + ys.length < i := Nat.lt_of_le_of_ne (Nat.le_of_not_lt h1) (Ne.symm h3)
          have hi : instantiate1 (.fvar y) (.bvar i) (k + ys.length) = .bvar (i - 1) := by
            simp only [instantiate1, h1, h3, ite_false]
          rw [hi, instRev_bvar_ge ys (Nat.le_sub_one_of_lt hgt),
            instRev_bvar_ge (y :: ys) (show k + (ys.length + 1) ≤ i from hgt)]
          show Expr.bvar (i - 1 - ys.length) = Expr.bvar (i - (ys.length + 1))
          rw [Nat.sub_sub, Nat.add_comm 1]
  | fvar | sort | const | lit => intro _; rfl
  | app f a ihf iha => intro k; simp only [instantiate1, instantiateRevFV, ihf, iha]
  | lam t b iht ihb | pi t b iht ihb =>
      intro k
      have := ihb (k + 1)
      rw [Nat.add_right_comm] at this
      simp only [instantiate1, instantiateRevFV, iht, this]
  | letE t v b iht ihv ihb =>
      intro k
      have := ihb (k + 1)
      rw [Nat.add_right_comm] at this
      simp only [instantiate1, instantiateRevFV, iht, ihv, this]
  | mdata e ih | proj _ _ e ih => intro k; simp only [instantiate1, instantiateRevFV, ih]

/-- Abstracting every free variable of a term leaves none. -/
theorem abstract_fvarFree (xs : List Nat) : ∀ (e : Expr) (k : Nat),
    anyFVar (fun x => !(revIndexOf xs x).isSome) e = false →
    anyFVar (fun _ => true) (abstractFV xs e k) = false := by
  intro e
  induction e with
  | fvar x =>
      intro k h
      cases hr : revIndexOf xs x with
      | none => simp [anyFVar, hr] at h
      | some j => simp only [abstractFV, hr]; rfl
  | bvar | sort | const | lit => intro _ _; rfl
  | app f a ihf iha =>
      intro k h
      simp only [anyFVar, Bool.or_eq_false_iff] at h
      simp only [abstractFV, anyFVar, ihf k h.1, iha k h.2, Bool.or_false]
  | lam t b iht ihb | pi t b iht ihb =>
      intro k h
      simp only [anyFVar, Bool.or_eq_false_iff] at h
      simp only [abstractFV, anyFVar, iht k h.1, ihb (k + 1) h.2, Bool.or_false]
  | letE t v b iht ihv ihb =>
      intro k h
      simp only [anyFVar, Bool.or_eq_false_iff] at h
      simp only [abstractFV, anyFVar, iht k h.1.1, ihv k h.1.2, ihb (k + 1) h.2, Bool.or_false]
  | mdata e ih | proj _ _ e ih =>
      intro k h
      simp only [anyFVar] at h
      simp only [abstractFV, anyFVar, ih k h]

/-- Abstracting `xs` at offset `k` raises the loose range by at most `xs.length`. -/
theorem abstract_loose (xs : List Nat) : ∀ (e : Expr) (k : Nat), hasLooseBVarGE e k = false →
    hasLooseBVarGE (abstractFV xs e k) (k + xs.length) = false := by
  intro e
  induction e with
  | bvar i =>
      intro k h
      have hi : i < k := Nat.lt_of_not_le (by simpa [hasLooseBVarGE] using h)
      simp only [abstractFV, hasLooseBVarGE, decide_eq_false_iff_not, Nat.not_le]
      exact Nat.lt_of_lt_of_le hi (Nat.le_add_right _ _)
  | fvar x =>
      intro k _
      cases hr : revIndexOf xs x with
      | none => simp only [abstractFV, hr]; rfl
      | some j =>
          simp only [abstractFV, hr, hasLooseBVarGE, decide_eq_false_iff_not, Nat.not_le]
          exact Nat.add_lt_add_left (revIndexOf_some hr).1 k
  | sort | const | lit => intro _ _; rfl
  | app f a ihf iha =>
      intro k h
      simp only [hasLooseBVarGE, Bool.or_eq_false_iff] at h
      simp only [abstractFV, hasLooseBVarGE, ihf k h.1, iha k h.2, Bool.or_false]
  | lam t b iht ihb | pi t b iht ihb =>
      intro k h
      simp only [hasLooseBVarGE, Bool.or_eq_false_iff] at h
      have := ihb (k + 1) h.2
      rw [Nat.add_right_comm] at this
      simp only [abstractFV, hasLooseBVarGE, iht k h.1, this, Bool.or_false]
  | letE t v b iht ihv ihb =>
      intro k h
      simp only [hasLooseBVarGE, Bool.or_eq_false_iff] at h
      have := ihb (k + 1) h.2
      rw [Nat.add_right_comm] at this
      simp only [abstractFV, hasLooseBVarGE, iht k h.1.1, ihv k h.1.2, this, Bool.or_false]
  | mdata e ih | proj _ _ e ih =>
      intro k h
      simp only [hasLooseBVarGE] at h
      simp only [abstractFV, hasLooseBVarGE, ih k h]


/-! ## Telescopes: opening and closing the parameters -/

/-- `Π (d₀) … (dₙ₋₁), e` in de Bruijn form. -/
def piTele : List Expr → Expr → Expr
  | [], e => e
  | d :: ds, e => .pi d (piTele ds e)

/-- The domains of a telescope after instantiating its outer binder's variable: domain `i` sits
under `k + i` binders. -/
def instTele (v : Expr) : List Expr → Nat → List Expr
  | [], _ => []
  | d :: ds, k => instantiate1 v d k :: instTele v ds (k + 1)

/-- The domains `openBinders` returns for a telescope. -/
def openDoms : List Nat → List Expr → List Expr
  | y :: ys, d :: ds => d :: openDoms ys (instTele (.fvar y) ds 0)
  | _, _ => []

theorem instTele_length (v : Expr) : ∀ (ds : List Expr) (k : Nat), (instTele v ds k).length = ds.length
  | [], _ => rfl
  | _ :: ds, k => congrArg (· + 1) (instTele_length v ds (k + 1))

theorem getD_cons_succ {α : Type} (a : α) (l : List α) (i : Nat) (d : α) :
    (a :: l).getD (i + 1) d = l.getD i d := by
  simp only [List.getD, List.getElem?_cons_succ]

theorem getD_cons_zero {α : Type} (a : α) (l : List α) (d : α) : (a :: l).getD 0 d = a := rfl

theorem instTele_getD (v : Expr) : ∀ (ds : List Expr) (k i : Nat), i < ds.length →
    (instTele v ds k).getD i default = instantiate1 v (ds.getD i default) (k + i)
  | [], _, _, h => absurd h (Nat.not_lt_zero _)
  | _ :: _, _, 0, _ => rfl
  | _ :: ds, k, i + 1, h => by
      simp only [instTele, getD_cons_succ]
      rw [instTele_getD v ds (k + 1) i (Nat.lt_of_succ_lt_succ h), Nat.add_right_comm, Nat.add_assoc]

theorem inst1_piTele (v E : Expr) : ∀ (ds : List Expr) (k : Nat),
    instantiate1 v (piTele ds E) k = piTele (instTele v ds k) (instantiate1 v E (k + ds.length))
  | [], _ => rfl
  | d :: ds, k => by
      show Expr.pi _ (instantiate1 v (piTele ds E) (k + 1)) = _
      rw [inst1_piTele v E ds (k + 1)]
      show _ = Expr.pi _ (piTele _ (instantiate1 v E (k + (ds.length + 1))))
      rw [Nat.add_right_comm, Nat.add_assoc]

theorem length_take_le {α : Type} : ∀ (l : List α) (i : Nat), i ≤ l.length → (l.take i).length = i
  | _, 0, _ => rfl
  | [], _ + 1, h => absurd h (Nat.not_succ_le_zero _)
  | _ :: l, i + 1, h => congrArg (· + 1) (length_take_le l i (Nat.le_of_succ_le_succ h))

/-- Opening a telescope with `ys`: the body is the de Bruijn body instantiated with `ys`, and
domain `i` is instantiated with the first `i` of them. -/
theorem open_piTele (lamOk : Bool) : ∀ (ys : List Nat) (ds : List Expr) (E : Expr),
    ys.length = ds.length →
    openBinders lamOk ys (piTele ds E) = .ok (openDoms ys ds, instantiateRevFV ys E 0)
  | [], [], E, _ => by rw [instRev_nil]; rfl
  | [], _ :: _, _, h => absurd h (Nat.succ_ne_zero _).symm
  | _ :: _, [], _, h => absurd h (Nat.succ_ne_zero _)
  | y :: ys, d :: ds, E, h => by
      have hl : ys.length = ds.length := Nat.succ.inj h
      show (do
          let (ds', body) ← openBinders lamOk ys (instantiate1 (.fvar y) (piTele ds E) 0)
          pure (d :: ds', body)) = _
      rw [inst1_piTele, open_piTele lamOk ys _ _ (by rw [instTele_length]; exact hl), ← hl,
        instRev_inst1]
      rfl

theorem openDoms_getD : ∀ (ys : List Nat) (ds : List Expr), ys.length = ds.length →
    ∀ i, i < ys.length →
      (openDoms ys ds).getD i default = instantiateRevFV (ys.take i) (ds.getD i default) 0
  | [], _, _, _, h => absurd h (Nat.not_lt_zero _)
  | _ :: _, [], h, _, _ => absurd h (Nat.succ_ne_zero _)
  | y :: ys, d :: ds, _, 0, _ => by
      show d = instantiateRevFV [] d 0
      rw [instRev_nil]
  | y :: ys, d :: ds, h, i + 1, hi => by
      have hl : ys.length = ds.length := Nat.succ.inj h
      have hi' : i < ys.length := Nat.lt_of_succ_lt_succ hi
      simp only [openDoms, getD_cons_succ]
      rw [openDoms_getD ys _ (by rw [instTele_length]; exact hl) i hi',
        instTele_getD _ ds 0 i (hl ▸ hi')]
      have := instRev_inst1 y (ys.take i) (ds.getD i default) 0
      rw [length_take_le ys i (Nat.le_of_lt hi')] at this
      rw [this]
      rfl

/-- What a successful `openBinders false` consumed: a telescope of as many `Π` binders. -/
theorem inst1_piTele_inv (y : Nat) : ∀ (ds' : List Expr) (E' b : Expr) (k : Nat),
    instantiate1 (.fvar y) b k = piTele ds' E' → ∃ ds E, ds.length = ds'.length ∧ b = piTele ds E
  | [], _, b, _, _ => ⟨[], b, rfl, rfl⟩
  | d' :: ds', E', b, k, h => by
      cases b with
      | bvar i =>
          simp only [instantiate1] at h
          split at h
          · cases h
          · split at h
            · cases h
            · cases h
      | pi t b =>
          simp only [instantiate1, piTele] at h
          injection h with _ h2
          obtain ⟨ds, E, hl, rfl⟩ := inst1_piTele_inv y ds' E' b (k + 1) h2
          exact ⟨t :: ds, E, congrArg (· + 1) hl, rfl⟩
      | fvar | sort | const | lit | app | lam | letE | mdata | proj => cases h

theorem open_shape : ∀ (ys : List Nat) (c : Expr) (doms : List Expr) (body : Expr),
    openBinders false ys c = .ok (doms, body) → ∃ ds E, ds.length = ys.length ∧ c = piTele ds E
  | [], c, _, _, _ => ⟨[], c, rfl, rfl⟩
  | y :: ys, c, doms, body, h => by
      cases c with
      | pi t b =>
          cases hb : openBinders false ys (instantiate1 (.fvar y) b 0) with
          | error u =>
              have : openBinders false (y :: ys) (.pi t b) = .error u := by
                show (do
                  let (ds', body) ← openBinders false ys (instantiate1 (.fvar y) b 0)
                  pure (t :: ds', body)) = _
                rw [hb]; rfl
              rw [this] at h; cases h
          | ok p =>
              obtain ⟨ds', E', hl', he'⟩ := open_shape ys _ p.1 p.2 hb
              obtain ⟨ds, E, hl, rfl⟩ := inst1_piTele_inv y ds' E' b 0 he'
              exact ⟨t :: ds, E, by rw [List.length_cons, List.length_cons, hl, hl'], rfl⟩
      | lam t b => cases h
      | bvar | fvar | sort | const | lit | app | letE | mdata | proj => cases h

theorem piTele_anyFVar (p : Nat → Bool) : ∀ (ds : List Expr) (E : Expr),
    anyFVar p (piTele ds E) = false →
      (∀ i, i < ds.length → anyFVar p (ds.getD i default) = false) ∧ anyFVar p E = false
  | [], _, h => ⟨fun _ hi => absurd hi (Nat.not_lt_zero _), h⟩
  | d :: ds, E, h => by
      simp only [piTele, anyFVar, Bool.or_eq_false_iff] at h
      have ih := piTele_anyFVar p ds E h.2
      refine ⟨fun i hi => ?_, ih.2⟩
      cases i with
      | zero => exact h.1
      | succ i => rw [getD_cons_succ]; exact ih.1 i (Nat.lt_of_succ_lt_succ hi)

theorem piTele_loose : ∀ (ds : List Expr) (E : Expr) (k : Nat),
    hasLooseBVarGE (piTele ds E) k = false →
      (∀ i, i < ds.length → hasLooseBVarGE (ds.getD i default) (k + i) = false) ∧
        hasLooseBVarGE E (k + ds.length) = false
  | [], _, _, h => ⟨fun _ hi => absurd hi (Nat.not_lt_zero _), h⟩
  | d :: ds, E, k, h => by
      simp only [piTele, hasLooseBVarGE, Bool.or_eq_false_iff] at h
      have ih := piTele_loose ds E (k + 1) h.2
      refine ⟨fun i hi => ?_, ?_⟩
      · cases i with
        | zero => exact h.1
        | succ i =>
            rw [getD_cons_succ]
            have := ih.1 i (Nat.lt_of_succ_lt_succ hi)
            rw [Nat.add_right_comm, Nat.add_assoc] at this
            exact this
      · have := ih.2
        rw [Nat.add_assoc, Nat.add_comm 1] at this
        exact this

theorem piTele_anyName (p : Name → Bool) : ∀ (ds : List Expr) (E : Expr),
    anyName p (piTele ds E) = false → anyName p E = false
  | [], _, h => h
  | _ :: ds, E, h => by
      simp only [piTele, anyName, Bool.or_eq_false_iff] at h
      exact piTele_anyName p ds E h.2

theorem piTele_append : ∀ (ds : List Expr) (d E : Expr), piTele (ds ++ [d]) E = piTele ds (.pi d E)
  | [], _, _ => rfl
  | d' :: ds, d, E => congrArg (Expr.pi d') (piTele_append ds d E)

theorem take_succ_getD {α : Type} : ∀ (l : List α) (m : Nat) (d : α), m < l.length →
    l.take (m + 1) = l.take m ++ [l.getD m d]
  | [], _, _, h => absurd h (Nat.not_lt_zero _)
  | a :: _, 0, _, _ => rfl
  | a :: l, m + 1, d, h => by
      show a :: l.take (m + 1) = a :: (l.take m ++ [(a :: l).getD (m + 1) d])
      rw [getD_cons_succ, take_succ_getD l m d (Nat.lt_of_succ_lt_succ h)]

theorem take_length' {α : Type} : ∀ (l : List α), l.take l.length = l
  | [] => rfl
  | a :: l => congrArg (a :: ·) (take_length' l)

theorem go_piTele (xs : List Nat) (doms ds : List Expr) :
    ∀ m, m ≤ ds.length →
      (∀ i, i < m → abstractFV (xs.take i) (doms.getD i default) 0 = ds.getD i default) →
      ∀ E, closeBinders.go true xs doms m E = piTele (ds.take m) E
  | 0, _, _, E => rfl
  | m + 1, hm, h, E => by
      simp only [closeBinders.go, ite_true]
      rw [h m (Nat.lt_succ_self m),
        go_piTele xs doms ds m (Nat.le_of_succ_le hm) (fun i hi => h i (Nat.lt_succ_of_lt hi)),
        take_succ_getD ds m default hm, piTele_append]

/-- Closing over `xs` builds the telescope whose domains are the abstracted domains. -/
theorem close_piTele (isPi : Bool) (xs : List Nat) (doms ds : List Expr) (body : Expr)
    (hl : xs.length = ds.length) (hpi : isPi = true ∨ xs = [])
    (h : ∀ i, i < xs.length → abstractFV (xs.take i) (doms.getD i default) 0 = ds.getD i default) :
    closeBinders isPi xs doms body = piTele ds (abstractFV xs body 0) := by
  rcases hpi with rfl | rfl
  · unfold closeBinders
    rw [go_piTele xs doms ds xs.length (Nat.le_of_eq hl) h, hl, take_length']
  · cases ds with
    | nil => rfl
    | cons => exact absurd hl (Nat.succ_ne_zero _).symm


/-! ## Application spines -/

/-- The renaming of the parameters `xs` to `ys` at offset `k`, as the round trip computes it. -/
def rn (xs ys : List Nat) (e : Expr) (k : Nat) : Expr := instantiateRevFV ys (abstractFV xs e k) k

theorem abstract_mkAppN (ps : List Nat) (k : Nat) : ∀ (f : Expr) (as : List Expr),
    abstractFV ps (mkAppN f as) k = mkAppN (abstractFV ps f k) (as.map (abstractFV ps · k))
  | _, [] => rfl
  | f, a :: as => abstract_mkAppN ps k (.app f a) as

theorem rn_mkAppN (xs ys : List Nat) (k : Nat) (f : Expr) (as : List Expr) :
    rn xs ys (mkAppN f as) k = mkAppN (rn xs ys f k) (as.map (rn xs ys · k)) := by
  unfold rn
  rw [abstract_mkAppN, instantiateRevFV_mkAppN, List.map_map]
  rfl

theorem anyFVar_mkAppN_fn (p : Nat → Bool) : ∀ (f : Expr) (as : List Expr),
    anyFVar p (mkAppN f as) = false → anyFVar p f = false
  | _, [], h => h
  | f, a :: as, h => by
      have := anyFVar_mkAppN_fn p (.app f a) as h
      simp only [anyFVar, Bool.or_eq_false_iff] at this
      exact this.1

theorem loose_mkAppN (k : Nat) : ∀ (f : Expr) (as : List Expr), hasLooseBVarGE f k = false →
    (∀ a ∈ as, hasLooseBVarGE a k = false) → hasLooseBVarGE (mkAppN f as) k = false
  | _, [], hf, _ => hf
  | f, a :: as, hf, ha =>
      loose_mkAppN k (.app f a) as
        (by simp only [hasLooseBVarGE, hf, ha a List.mem_cons_self, Bool.or_false])
        (fun b hb => ha b (List.mem_cons_of_mem a hb))

theorem mkAppN_app_isApp : ∀ (f a : Expr) (as : List Expr), ∃ g b, mkAppN (.app f a) as = .app g b
  | f, a, [] => ⟨f, a, rfl⟩
  | f, a, b :: as => mkAppN_app_isApp (.app f a) b as

theorem getAppFn_abstract_const (ps : List Nat) (k : Nat) :
    ∀ (f : Expr) {n : Name} {ls : List Level}, getAppFn (abstractFV ps f k) = .const n ls →
      getAppFn f = .const n ls
  | .app f a, n, ls, h => by
      simp only [abstractFV, getAppFn] at h ⊢
      exact getAppFn_abstract_const ps k f h
  | .fvar x, n, ls, h => by
      simp only [abstractFV] at h
      split at h <;> simp [getAppFn] at h
  | .const _ _, _, _, h => h
  | .bvar _, _, _, h | .sort _, _, _, h | .lit _, _, _, h => by simp [abstractFV, getAppFn] at h
  | .lam _ _, _, _, h | .pi _ _, _, _, h | .letE _ _ _, _, _, h | .mdata _, _, _, h
  | .proj _ _ _, _, _, h => by simp [abstractFV, getAppFn] at h

theorem getAppFn_rn_const (xs ys : List Nat) (k : Nat) (f : Expr) {n : Name} {ls : List Level}
    (h : getAppFn (rn xs ys f k) = .const n ls) : getAppFn f = .const n ls :=
  getAppFn_abstract_const xs k f (getAppFn_instantiateRevFV_const ys k _ h)

theorem anyName_getAppFn (p : Name → Bool) : ∀ (e : Expr) {n : Name} {ls : List Level},
    getAppFn e = .const n ls → anyName p e = false → p n = false
  | .app f a, n, ls, h, ha => by
      simp only [getAppFn] at h
      simp only [anyName, Bool.or_eq_false_iff] at ha
      exact anyName_getAppFn p f h ha.1
  | .const m _, n, ls, h, ha => by
      simp only [getAppFn, Expr.const.injEq] at h
      rw [← h.1]; exact ha
  | .bvar _, _, _, h, _ | .fvar _, _, _, h, _ | .sort _, _, _, h, _ | .lit _, _, _, h, _
  | .lam _ _, _, _, h, _ | .pi _ _, _, _, h, _ | .letE _ _ _, _, _, h, _ | .mdata _, _, _, h, _
  | .proj _ _ _, _, _, h, _ => by simp [getAppFn] at h

theorem anyName_instRev (p : Name → Bool) (ps : List Nat) : ∀ (e : Expr) (k : Nat),
    anyName p (instantiateRevFV ps e k) = anyName p e := by
  intro e
  induction e with
  | bvar i =>
      intro k
      simp only [instantiateRevFV]
      split
      · rfl
      · split
        · split <;> rfl
        · rfl
  | fvar | sort | const | lit => intro _; rfl
  | app f a ihf iha => intro k; simp only [instantiateRevFV, anyName, ihf, iha]
  | lam t b iht ihb | pi t b iht ihb => intro k; simp only [instantiateRevFV, anyName, iht, ihb]
  | letE t v b iht ihv ihb => intro k; simp only [instantiateRevFV, anyName, iht, ihv, ihb]
  | mdata e ih | proj _ _ e ih => intro k; simp only [instantiateRevFV, anyName, ih]

/-- Instantiating a free-variable-free term with distinct `xs` leaves only free variables in
`xs`. -/
theorem instRev_fvarIn (xs : List Nat) (hnd : xs.Nodup) : ∀ (e : Expr) (k : Nat),
    anyFVar (fun _ => true) e = false →
    anyFVar (fun x => !(revIndexOf xs x).isSome) (instantiateRevFV xs e k) = false := by
  intro e
  induction e with
  | bvar i =>
      intro k _
      by_cases h1 : i < k
      · rw [instRev_bvar_lt xs h1]; rfl
      · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt h1)
        by_cases h2 : j < xs.length
        · rw [instRev_bvar_in xs k h2]
          simp only [anyFVar, revIndexOf_of_nodup hnd h2 rfl, Option.isSome_some, Bool.not_true]
        · rw [instRev_bvar_ge xs (Nat.add_le_add_left (Nat.le_of_not_lt h2) k)]; rfl
  | fvar => intro _ h; simp [anyFVar] at h
  | sort | const | lit => intro _ _; rfl
  | app f a ihf iha =>
      intro k h
      simp only [anyFVar, Bool.or_eq_false_iff] at h
      simp only [instantiateRevFV, anyFVar, ihf k h.1, iha k h.2, Bool.or_false]
  | lam t b iht ihb | pi t b iht ihb =>
      intro k h
      simp only [anyFVar, Bool.or_eq_false_iff] at h
      simp only [instantiateRevFV, anyFVar, iht k h.1, ihb (k + 1) h.2, Bool.or_false]
  | letE t v b iht ihv ihb =>
      intro k h
      simp only [anyFVar, Bool.or_eq_false_iff] at h
      simp only [instantiateRevFV, anyFVar, iht k h.1.1, ihv k h.1.2, ihb (k + 1) h.2, Bool.or_false]
  | mdata e ih | proj _ _ e ih =>
      intro k h
      simp only [anyFVar] at h
      simp only [instantiateRevFV, anyFVar, ih k h]

/-! ## The two traversals -/

theorem replaceM_some (f : Expr → Nat → Except Unit (Option Expr)) {e : Expr} {k : Nat} {r : Expr}
    (h : f e k = .ok (some r)) : replaceM f e k = .ok r := by
  cases e <;> simp only [replaceM, h] <;> rfl

theorem replaceM_error (f : Expr → Nat → Except Unit (Option Expr)) {e : Expr} {k : Nat} {u : Unit}
    (h : f e k = .error u) : replaceM f e k = .error u := by
  cases e <;> simp only [replaceM, h] <;> rfl


theorem restoreStep_none (params : List Nat) (rc : RestoreCtx) (ys : List Nat) (t : Expr)
    (hrec : ∀ n ls, t = .const n ls → rc.recMap n = none)
    (hfn : ∀ fn ls, getAppFn t = .const fn ls → rc.aux2nested fn = none ∧ rc.auxCtor fn = none) :
    restoreStep params rc ys t = .ok none := by
  cases t with
  | const n ls =>
      have h := hfn n ls rfl
      simp only [restoreStep, hrec n ls rfl, Option.map_none, getAppFn, h.1, h.2]
  | _ =>
      simp only [restoreStep]
      split
      · next fn ls h => simp only [(hfn fn ls h).1, (hfn fn ls h).2]
      · rfl

theorem restoreStep_aux (params : List Nat) (rc : RestoreCtx) (ys : List Nat) (t : Expr)
    {fn : Name} {ls : List Level} {nested : Expr}
    (hrec : ∀ n ls, t = .const n ls → rc.recMap n = none)
    (hfn : getAppFn t = .const fn ls) (hn : rc.aux2nested fn = some nested)
    (hlen : params.length ≤ (getAppArgs t).length) :
    restoreStep params rc ys t = .ok (some (mkAppN (instantiateRevFV ys (abstractFV params nested 0) 0)
      ((getAppArgs t).drop params.length))) := by
  cases t with
  | const n ls =>
      simp only [restoreStep, hrec n ls rfl, Option.map_none, hfn, hn, Nat.not_lt.mpr hlen, ite_false]
  | _ =>
      simp only [restoreStep]
      simp only [hfn, hn, Nat.not_lt.mpr hlen, ite_false]

theorem isNestedApp_some {ctx : NestedCtx} {e : Expr} {np : Nat}
    (h : isNestedApp ctx e = .ok (some np)) :
    (∃ g a, e = .app g a) ∧ (∃ I ls, getAppFn e = .const I ls ∧ ctx.envNParams I = some np) ∧
      np ≤ (getAppArgs e).length ∧ ((getAppArgs e).take np).any hasLooseBVars = false ∧
      ((getAppArgs e).take np).any (anyConst (fun n => ctx.newTypes.contains n)) = true := by
  unfold isNestedApp at h
  split at h
  · next g a I ls hg =>
      split at h
      · cases h
      · next np' hnp =>
          dsimp only at h
          split at h
          · cases h
          · next hlt =>
              split at h
              · next hc =>
                  split at h
                  · cases h
                  · next hb =>
                      cases h
                      exact ⟨⟨g, a, rfl⟩, ⟨I, ls, hg, hnp⟩, Nat.le_of_not_lt hlt,
                        Bool.eq_false_iff.mpr hb, hc⟩
              · cases h
  · cases h


theorem take_append_le' {α : Type} : ∀ (n : Nat) (l l' : List α), n ≤ l.length → (l ++ l').take n = l.take n
  | 0, _, _, _ => rfl
  | _ + 1, [], _, h => absurd h (Nat.not_succ_le_zero _)
  | n + 1, a :: l, l', h => congrArg (a :: ·) (take_append_le' n l l' (Nat.le_of_succ_le_succ h))

theorem isNestedApp_of {ctx : NestedCtx} {g a : Expr} {I : Name} {ls : List Level} {np : Nat}
    (hfn : getAppFn (.app g a) = .const I ls) (hnp : ctx.envNParams I = some np)
    (hle : np ≤ (getAppArgs (.app g a)).length)
    (hb : ((getAppArgs (.app g a)).take np).any hasLooseBVars = false)
    (hc : ((getAppArgs (.app g a)).take np).any (anyConst (fun n => ctx.newTypes.contains n)) = true) :
    isNestedApp ctx (.app g a) = .ok (some np) := by
  unfold isNestedApp
  rw [hfn]
  simp only [hnp, Nat.not_lt.mpr hle, ite_false, hc, ite_true, hb, Bool.false_eq_true]

theorem isNestedApp_app {ctx : NestedCtx} {g : Expr} {np : Nat} (a : Expr)
    (h : isNestedApp ctx g = .ok (some np)) : isNestedApp ctx (.app g a) = .ok (some np) := by
  obtain ⟨⟨g0, a0, rfl⟩, ⟨I, ls, hfn, hnp⟩, hle, hb, hc⟩ := isNestedApp_some h
  have ht : (getAppArgs (.app (.app g0 a0) a)).take np = (getAppArgs (.app g0 a0)).take np :=
    take_append_le' np _ _ hle
  refine isNestedApp_of hfn hnp ?_ (by rw [ht]; exact hb) (by rw [ht]; exact hc)
  show np ≤ (getAppArgs (.app g0 a0) ++ [a]).length
  rw [List.length_append]; exact Nat.le_trans hle (Nat.le_add_right _ _)

/-- The key `replace_if_nested` looks up. -/
def nestedKey (ctx : NestedCtx) (As : List Nat) (e : Expr) (np : Nat) : Expr :=
  replaceParams ctx As (mkAppN (getAppFn e) ((getAppArgs e).take np))

theorem replaceIfNested_some {ctx : NestedCtx} {As : List Nat} {e r : Expr}
    (h : replaceIfNested ctx As e = .ok (some r)) :
    ∃ np key aux, isNestedApp ctx e = .ok (some np) ∧
      ctx.table.find? (fun p => exprEq p.1 (nestedKey ctx As e np)) = some (key, aux) ∧
      r = mkAppN (mkAppN (.const aux ctx.lvls) (As.map .fvar)) ((getAppArgs e).drop np) := by
  unfold replaceIfNested at h
  cases hn : isNestedApp ctx e with
  | error u => rw [hn] at h; cases h
  | ok o =>
      rw [hn] at h
      cases o with
      | none => cases h
      | some np =>
          simp only [bind, Except.bind] at h
          split at h
          · next key aux hf =>
              cases h
              exact ⟨np, key, aux, rfl, hf, rfl⟩
          · cases h

theorem replaceIfNested_of {ctx : NestedCtx} {As : List Nat} {e : Expr} {np : Nat} {key : Expr}
    {aux : Name} (hn : isNestedApp ctx e = .ok (some np))
    (hf : ctx.table.find? (fun p => exprEq p.1 (nestedKey ctx As e np)) = some (key, aux)) :
    replaceIfNested ctx As e =
      .ok (some (mkAppN (mkAppN (.const aux ctx.lvls) (As.map .fvar)) ((getAppArgs e).drop np))) := by
  unfold replaceIfNested
  rw [hn]
  simp only [bind, Except.bind]
  unfold nestedKey at hf
  rw [hf]
  rfl

/-- If `I Ds is` is rewritten, so is `I Ds is a`: elimination never descends into the function
part of an application it leaves alone and finds an occurrence there. -/
theorem replaceIfNested_app {ctx : NestedCtx} {As : List Nat} {g r : Expr} (a : Expr)
    (h : replaceIfNested ctx As g = .ok (some r)) :
    ∃ r', replaceIfNested ctx As (.app g a) = .ok (some r') := by
  obtain ⟨np, key, aux, hn, hf, _⟩ := replaceIfNested_some h
  obtain ⟨_, _, hle, _⟩ := isNestedApp_some hn
  have hk : nestedKey ctx As (.app g a) np = nestedKey ctx As g np := by
    unfold nestedKey
    show replaceParams ctx As (mkAppN (getAppFn g) ((getAppArgs g ++ [a]).take np)) = _
    rw [take_append_le' np _ _ hle]
  exact ⟨_, replaceIfNested_of (isNestedApp_app a hn) (by rw [hk]; exact hf)⟩


theorem bind_ok {α β : Type} {x : Except Unit α} {f : α → Except Unit β} {b : β}
    (h : (x >>= f) = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | error u => cases h
  | ok a => exact ⟨a, rfl, h⟩

/-- The callback of elimination. -/
abbrev elimF (ctx : NestedCtx) (As : List Nat) : Expr → Nat → Except Unit (Option Expr) :=
  fun t _ => replaceIfNested ctx As t

/-- The callback of restoration. -/
abbrev restF (params : List Nat) (rc : RestoreCtx) (As : List Nat) :
    Expr → Nat → Except Unit (Option Expr) :=
  fun t _ => restoreStep params rc As t

section Kids
variable (f : Expr → Nat → Except Unit (Option Expr)) {k : Nat} {e' : Expr}

theorem rM_app {g a : Expr} (h : f (.app g a) k = .ok none) :
    replaceM f (.app g a) k = (replaceM f g k).bind fun g' =>
      (replaceM f a k).bind fun a' => .ok (.app g' a') := by
  simp only [replaceM, h]; rfl

theorem rM_lam {t b : Expr} (h : f (.lam t b) k = .ok none) :
    replaceM f (.lam t b) k = (replaceM f t k).bind fun t' =>
      (replaceM f b (k + 1)).bind fun b' => .ok (.lam t' b') := by
  simp only [replaceM, h]; rfl

theorem rM_pi {t b : Expr} (h : f (.pi t b) k = .ok none) :
    replaceM f (.pi t b) k = (replaceM f t k).bind fun t' =>
      (replaceM f b (k + 1)).bind fun b' => .ok (.pi t' b') := by
  simp only [replaceM, h]; rfl

theorem rM_letE {t v b : Expr} (h : f (.letE t v b) k = .ok none) :
    replaceM f (.letE t v b) k = (replaceM f t k).bind fun t' =>
      (replaceM f v k).bind fun v' => (replaceM f b (k + 1)).bind fun b' => .ok (.letE t' v' b') := by
  simp only [replaceM, h]; rfl

theorem rM_mdata {x : Expr} (h : f (.mdata x) k = .ok none) :
    replaceM f (.mdata x) k = (replaceM f x k).bind fun x' => .ok (.mdata x') := by
  simp only [replaceM, h]; rfl

theorem rM_proj {s : Name} {i : Nat} {x : Expr} (h : f (.proj s i x) k = .ok none) :
    replaceM f (.proj s i x) k = (replaceM f x k).bind fun x' => .ok (.proj s i x') := by
  simp only [replaceM, h]; rfl

theorem bind_ok' {α β : Type} {x : Except Unit α} {g : α → Except Unit β} {b : β}
    (h : x.bind g = .ok b) : ∃ a, x = .ok a ∧ g a = .ok b := by
  cases x with
  | error u => cases h
  | ok a => exact ⟨a, rfl, h⟩

end Kids

/-- A node elimination leaves alone keeps its head: the function part of an application it does
not rewrite is not rewritten either (`replaceIfNested_app`). -/
theorem elim_head (ctx : NestedCtx) (As : List Nat) : ∀ (e : Expr) (k : Nat) (e' : Expr),
    replaceIfNested ctx As e = .ok none → replaceM (elimF ctx As) e k = .ok e' →
    ∀ fn ls, getAppFn e' = .const fn ls → getAppFn e = .const fn ls := by
  intro e
  induction e with
  | app g a ihg _ =>
      intro k e' hf h fn ls hfn
      rw [rM_app _ hf] at h
      obtain ⟨g', hg, h3⟩ := bind_ok' h
      obtain ⟨a', _, h4⟩ := bind_ok' h3
      cases h4
      show getAppFn g = _
      cases hfg : replaceIfNested ctx As g with
      | error u => rw [replaceM_error _ (show elimF ctx As g k = .error u from hfg)] at hg; cases hg
      | ok o =>
          cases o with
          | some r =>
              obtain ⟨r', hr'⟩ := replaceIfNested_app a hfg
              rw [hf] at hr'; cases hr'
          | none => exact ihg k g' hfg hg fn ls hfn
  | lam t b _ _ =>
      intro k e' hf h fn ls hfn
      rw [rM_lam _ hf] at h
      obtain ⟨_, _, h3⟩ := bind_ok' h
      obtain ⟨_, _, h4⟩ := bind_ok' h3
      cases h4; cases hfn
  | pi t b _ _ =>
      intro k e' hf h fn ls hfn
      rw [rM_pi _ hf] at h
      obtain ⟨_, _, h3⟩ := bind_ok' h
      obtain ⟨_, _, h4⟩ := bind_ok' h3
      cases h4; cases hfn
  | letE t v b _ _ _ =>
      intro k e' hf h fn ls hfn
      rw [rM_letE _ hf] at h
      obtain ⟨_, _, h3⟩ := bind_ok' h
      obtain ⟨_, _, h4⟩ := bind_ok' h3
      obtain ⟨_, _, h5⟩ := bind_ok' h4
      cases h5; cases hfn
  | mdata x _ =>
      intro k e' hf h fn ls hfn
      rw [rM_mdata _ hf] at h
      obtain ⟨_, _, h3⟩ := bind_ok' h
      cases h3; cases hfn
  | proj _ _ x _ =>
      intro k e' hf h fn ls hfn
      rw [rM_proj _ hf] at h
      obtain ⟨_, _, h3⟩ := bind_ok' h
      cases h3; cases hfn
  | bvar | fvar | sort | const | lit =>
      intro k e' hf h fn ls hfn
      simp only [replaceM, elimF, hf] at h
      cases h; exact hfn

theorem not_reserved {p : Name → Bool} {α : Type} {m : Name → Option α}
    (hm : ∀ n r, m n = some r → p n = true) {n : Name} (hn : p n = false) : m n = none := by
  cases h : m n with
  | none => rfl
  | some r => rw [hm n r h] at hn; cases hn


/-- Free variables of `e` among `xs`. -/
abbrev FVIn (xs : List Nat) (e : Expr) : Prop := anyFVar (fun x => !(revIndexOf xs x).isSome) e = false

/-- Restoration undoes one rewritten node: the parameter round trip. The key was stored over
`m_params` (`replace_params`), and restoration reads it back over `ys`; the three passes compose
to the renaming `rn xs ys` because the nested occurrence `I Ds` has no loose bound variable
(the `is_nested_inductive_app` check) and its free variables are among `xs`. -/
theorem restore_rewritten (ctx : NestedCtx) (rc : RestoreCtx) (xs ys : List Nat)
    (hP : ctx.params.Nodup) (hlx : xs.length = ctx.params.length)
    (hly : ys.length = ctx.params.length)
    (hinv : ∀ key n, (key, n) ∈ ctx.table → rc.aux2nested n = some key)
    (hrecAux : ∀ key n, (key, n) ∈ ctx.table → rc.recMap n = none)
    {e r : Expr} (k : Nat) (hfv : FVIn xs e) (hr : replaceIfNested ctx xs e = .ok (some r)) :
    restoreStep ctx.params rc ys (rn xs ys r k) = .ok (some (rn xs ys e k)) := by
  obtain ⟨np, key, aux, hn, hfind, rfl⟩ := replaceIfNested_some hr
  obtain ⟨_, ⟨I, ls, hfn, _⟩, _, hb, _⟩ := isNestedApp_some hn
  have hmem : (key, aux) ∈ ctx.table := List.mem_of_find?_eq_some hfind
  have hp : exprEq key (nestedKey ctx xs e np) = true := by
    have := List.find?_some hfind
    exact this
  have hkey : key = nestedKey ctx xs e np := (exprEq_iff _ _).mp hp
  let args := getAppArgs e
  let ID := mkAppN (getAppFn e) (args.take np)
  have he : e = mkAppN ID (args.drop np) := by
    show e = mkAppN (mkAppN (getAppFn e) (args.take np)) (args.drop np)
    rw [← mkAppN_append, List.take_append_drop, mkAppN_getApp]
  have hIDfv : FVIn xs ID := by
    have h := hfv
    rw [he] at h
    exact anyFVar_mkAppN_fn _ _ _ h
  have hIDl : hasLooseBVarGE ID 0 = false := by
    show hasLooseBVarGE (mkAppN (getAppFn e) (args.take np)) 0 = false
    rw [hfn]
    refine loose_mkAppN 0 _ _ rfl (fun d hd => ?_)
    have := List.any_eq_false.mp hb d hd
    simpa [hasLooseBVars] using this
  have hround : instantiateRevFV ys (abstractFV ctx.params key 0) 0 = rn xs ys ID k := by
    have hk : key = instantiateRevFV ctx.params (abstractFV xs ID 0) 0 := hkey
    have hl := abstract_loose xs ID 0 hIDl
    rw [hlx] at hl
    rw [hk, abstract_instRev ctx.params hP _ 0 (abstract_fvarFree xs ID 0 hIDfv) hl]
    exact (rename_shift xs ys (by rw [hlx, hly]; exact Nat.le_refl _) ID 0 k hIDl).symm
  let L1 := (xs.map Expr.fvar).map (rn xs ys · k)
  let L2 := (args.drop np).map (rn xs ys · k)
  have hT : rn xs ys (mkAppN (mkAppN (.const aux ctx.lvls) (xs.map .fvar)) (args.drop np)) k =
      mkAppN (.const aux ctx.lvls) (L1 ++ L2) := by
    rw [rn_mkAppN, rn_mkAppN, mkAppN_append]; rfl
  have hL1 : L1.length = ctx.params.length := by
    show ((xs.map Expr.fvar).map (rn xs ys · k)).length = _
    rw [List.length_map, List.length_map, hlx]
  have hfinal : rn xs ys e k = mkAppN (rn xs ys ID k) L2 := by
    have h1 : rn xs ys e k = rn xs ys (mkAppN ID (args.drop np)) k := congrArg (rn xs ys · k) he
    rw [h1, rn_mkAppN]
  rw [hT]
  have hargs : getAppArgs (mkAppN (.const aux ctx.lvls) (L1 ++ L2)) = L1 ++ L2 := by
    rw [getAppArgs_mkAppN]; rfl
  have hhead : getAppFn (mkAppN (.const aux ctx.lvls) (L1 ++ L2)) = .const aux ctx.lvls := by
    rw [getAppFn_mkAppN]; rfl
  have hrc : ∀ n ls', mkAppN (.const aux ctx.lvls) (L1 ++ L2) = .const n ls' → rc.recMap n = none := by
    intro n ls' hc
    have h2 := hhead
    rw [hc] at h2
    cases h2
    exact hrecAux key aux hmem
  rw [restoreStep_aux ctx.params rc ys _ hrc hhead (hinv key aux hmem)
    (by rw [hargs, List.length_append, hL1]; exact Nat.le_add_right _ _),
    hargs, ← hL1, Formalization.Kernel.DeBruijn.drop_left, hround, hfinal]

/-- Restoration leaves alone a node elimination left alone. -/
theorem restore_kept (ctx : NestedCtx) (rc : RestoreCtx) (xs ys : List Nat)
    (haux : ∀ n key, rc.aux2nested n = some key → nestedPrefix.isPrefixOf n = true)
    (hctor : ∀ n r, rc.auxCtor n = some r → nestedPrefix.isPrefixOf n = true)
    (hrec : ∀ n r, rc.recMap n = some r → nestedPrefix.isPrefixOf n = true)
    {e e' : Expr} {k : Nat} (hres : anyName (fun n => nestedPrefix.isPrefixOf n) e = false)
    (hf : replaceIfNested ctx xs e = .ok none) (h : replaceM (elimF ctx xs) e k = .ok e') :
    restoreStep ctx.params rc ys (rn xs ys e' k) = .ok none := by
  have key : ∀ fn ls, getAppFn (rn xs ys e' k) = .const fn ls →
      nestedPrefix.isPrefixOf fn = false := fun fn ls hc =>
    anyName_getAppFn _ e (elim_head ctx xs e k e' hf h fn ls (getAppFn_rn_const xs ys k e' hc)) hres
  refine restoreStep_none _ rc ys _ (fun n ls hc => ?_) (fun fn ls hc => ?_)
  · have h3 : getAppFn (rn xs ys e' k) = .const n ls := by
      rw [hc]
      rfl
    exact not_reserved hrec (key n ls h3)
  · exact ⟨not_reserved haux (key fn ls hc), not_reserved hctor (key fn ls hc)⟩


/-- Terms without subterms. -/
def atom : Expr → Bool
  | .app .. | .lam .. | .pi .. | .letE .. | .mdata .. | .proj .. => false
  | _ => true

theorem replaceM_atom (f : Expr → Nat → Except Unit (Option Expr)) {x : Expr} {k : Nat}
    (hx : atom x = true) (h : f x k = .ok none) : replaceM f x k = .ok x := by
  cases x <;> simp [atom] at hx <;> simp only [replaceM, h] <;> rfl

theorem atom_rn (xs ys : List Nat) (k : Nat) {x : Expr} (hx : atom x = true) :
    atom (rn xs ys x k) = true := by
  have h1 : atom (abstractFV xs x k) = true := by
    cases x <;> simp [atom] at hx <;> simp only [abstractFV] <;> try rfl
    split <;> rfl
  unfold rn
  generalize abstractFV xs x k = y at h1
  cases y <;> simp [atom] at h1 <;> simp only [instantiateRevFV] <;> try rfl
  split
  · rfl
  · split
    · split <;> rfl
    · rfl

theorem restore_top (ctx : NestedCtx) (rc : RestoreCtx) (xs ys : List Nat)
    (hP : ctx.params.Nodup) (hlx : xs.length = ctx.params.length)
    (hly : ys.length = ctx.params.length)
    (hinv : ∀ key n, (key, n) ∈ ctx.table → rc.aux2nested n = some key)
    (hrecAux : ∀ key n, (key, n) ∈ ctx.table → rc.recMap n = none)
    {e e' : Expr} {k : Nat} (hfv : FVIn xs e) (hf : replaceIfNested ctx xs e ≠ .ok none)
    (h : replaceM (elimF ctx xs) e k = .ok e') :
    replaceM (restF ctx.params rc ys) (rn xs ys e' k) k = .ok (rn xs ys e k) := by
  cases hr : replaceIfNested ctx xs e with
  | error u =>
      rw [replaceM_error _ (show elimF ctx xs e k = .error u from hr)] at h; cases h
  | ok o =>
      cases o with
      | none => exact absurd hr hf
      | some r =>
          rw [replaceM_some _ (show elimF ctx xs e k = .ok (some r) from hr)] at h
          cases h
          exact replaceM_some _ (restore_rewritten ctx rc xs ys hP hlx hly hinv hrecAux k hfv hr)

theorem restore_atom (ctx : NestedCtx) (rc : RestoreCtx) (xs ys : List Nat)
    (hP : ctx.params.Nodup) (hlx : xs.length = ctx.params.length)
    (hly : ys.length = ctx.params.length)
    (hinv : ∀ key n, (key, n) ∈ ctx.table → rc.aux2nested n = some key)
    (hrecAux : ∀ key n, (key, n) ∈ ctx.table → rc.recMap n = none)
    (haux : ∀ n key, rc.aux2nested n = some key → nestedPrefix.isPrefixOf n = true)
    (hctor : ∀ n r, rc.auxCtor n = some r → nestedPrefix.isPrefixOf n = true)
    (hrec : ∀ n r, rc.recMap n = some r → nestedPrefix.isPrefixOf n = true)
    {e e' : Expr} {k : Nat} (hat : atom e = true) (hfv : FVIn xs e)
    (hres : anyName (fun n => nestedPrefix.isPrefixOf n) e = false)
    (h : replaceM (elimF ctx xs) e k = .ok e') :
    replaceM (restF ctx.params rc ys) (rn xs ys e' k) k = .ok (rn xs ys e k) := by
  by_cases hf : replaceIfNested ctx xs e = .ok none
  · have h0 := h
    rw [replaceM_atom _ hat hf] at h
    cases h
    have hk := restore_kept ctx rc xs ys haux hctor hrec hres hf h0
    exact replaceM_atom _ (atom_rn xs ys k hat) hk
  · exact restore_top ctx rc xs ys hP hlx hly hinv hrecAux hfv hf h

/-- The simulation: restoration, run on the renamed result of elimination, rewrites exactly the
nodes elimination rewrote, back to their renamed originals. -/
theorem restore_replaceM (ctx : NestedCtx) (rc : RestoreCtx) (xs ys : List Nat)
    (hP : ctx.params.Nodup) (hlx : xs.length = ctx.params.length)
    (hly : ys.length = ctx.params.length)
    (hinv : ∀ key n, (key, n) ∈ ctx.table → rc.aux2nested n = some key)
    (hrecAux : ∀ key n, (key, n) ∈ ctx.table → rc.recMap n = none)
    (haux : ∀ n key, rc.aux2nested n = some key → nestedPrefix.isPrefixOf n = true)
    (hctor : ∀ n r, rc.auxCtor n = some r → nestedPrefix.isPrefixOf n = true)
    (hrec : ∀ n r, rc.recMap n = some r → nestedPrefix.isPrefixOf n = true) :
    ∀ (e : Expr) (k : Nat) (e' : Expr), FVIn xs e →
      anyName (fun n => nestedPrefix.isPrefixOf n) e = false →
      replaceM (elimF ctx xs) e k = .ok e' →
      replaceM (restF ctx.params rc ys) (rn xs ys e' k) k = .ok (rn xs ys e k) := by
  intro e
  induction e with
  | app g a ihg iha =>
      intro k e' hfv hres h
      by_cases hf : replaceIfNested ctx xs (.app g a) = .ok none
      · have h0 := h
        rw [rM_app _ hf] at h
        obtain ⟨g', hg, h3⟩ := bind_ok' h
        obtain ⟨a', ha, h4⟩ := bind_ok' h3
        cases h4
        have hk := restore_kept ctx rc xs ys haux hctor hrec hres hf h0
        simp only [FVIn, anyFVar, Bool.or_eq_false_iff] at hfv
        simp only [anyName, Bool.or_eq_false_iff] at hres
        have e1 : rn xs ys (.app g' a') k = .app (rn xs ys g' k) (rn xs ys a' k) := rfl
        rw [e1] at hk ⊢
        rw [rM_app _ hk, ihg k g' hfv.1 hres.1 hg, iha k a' hfv.2 hres.2 ha]
        rfl
      · exact restore_top ctx rc xs ys hP hlx hly hinv hrecAux hfv hf h
  | lam t b iht ihb =>
      intro k e' hfv hres h
      by_cases hf : replaceIfNested ctx xs (.lam t b) = .ok none
      · have h0 := h
        rw [rM_lam _ hf] at h
        obtain ⟨t', ht, h3⟩ := bind_ok' h
        obtain ⟨b', hb, h4⟩ := bind_ok' h3
        cases h4
        have hk := restore_kept ctx rc xs ys haux hctor hrec hres hf h0
        simp only [FVIn, anyFVar, Bool.or_eq_false_iff] at hfv
        simp only [anyName, Bool.or_eq_false_iff] at hres
        have e1 : rn xs ys (.lam t' b') k = .lam (rn xs ys t' k) (rn xs ys b' (k + 1)) := rfl
        rw [e1] at hk ⊢
        rw [rM_lam _ hk, iht k t' hfv.1 hres.1 ht, ihb (k + 1) b' hfv.2 hres.2 hb]
        rfl
      · exact restore_top ctx rc xs ys hP hlx hly hinv hrecAux hfv hf h
  | pi t b iht ihb =>
      intro k e' hfv hres h
      by_cases hf : replaceIfNested ctx xs (.pi t b) = .ok none
      · have h0 := h
        rw [rM_pi _ hf] at h
        obtain ⟨t', ht, h3⟩ := bind_ok' h
        obtain ⟨b', hb, h4⟩ := bind_ok' h3
        cases h4
        have hk := restore_kept ctx rc xs ys haux hctor hrec hres hf h0
        simp only [FVIn, anyFVar, Bool.or_eq_false_iff] at hfv
        simp only [anyName, Bool.or_eq_false_iff] at hres
        have e1 : rn xs ys (.pi t' b') k = .pi (rn xs ys t' k) (rn xs ys b' (k + 1)) := rfl
        rw [e1] at hk ⊢
        rw [rM_pi _ hk, iht k t' hfv.1 hres.1 ht, ihb (k + 1) b' hfv.2 hres.2 hb]
        rfl
      · exact restore_top ctx rc xs ys hP hlx hly hinv hrecAux hfv hf h
  | letE t v b iht ihv ihb =>
      intro k e' hfv hres h
      by_cases hf : replaceIfNested ctx xs (.letE t v b) = .ok none
      · have h0 := h
        rw [rM_letE _ hf] at h
        obtain ⟨t', ht, h3⟩ := bind_ok' h
        obtain ⟨v', hv, h4⟩ := bind_ok' h3
        obtain ⟨b', hb, h5⟩ := bind_ok' h4
        cases h5
        have hk := restore_kept ctx rc xs ys haux hctor hrec hres hf h0
        simp only [FVIn, anyFVar, Bool.or_eq_false_iff] at hfv
        simp only [anyName, Bool.or_eq_false_iff] at hres
        have e1 : rn xs ys (.letE t' v' b') k =
            .letE (rn xs ys t' k) (rn xs ys v' k) (rn xs ys b' (k + 1)) := rfl
        rw [e1] at hk ⊢
        rw [rM_letE _ hk, iht k t' hfv.1.1 hres.1.1 ht, ihv k v' hfv.1.2 hres.1.2 hv,
          ihb (k + 1) b' hfv.2 hres.2 hb]
        rfl
      · exact restore_top ctx rc xs ys hP hlx hly hinv hrecAux hfv hf h
  | mdata x ih =>
      intro k e' hfv hres h
      by_cases hf : replaceIfNested ctx xs (.mdata x) = .ok none
      · have h0 := h
        rw [rM_mdata _ hf] at h
        obtain ⟨x', hx, h3⟩ := bind_ok' h
        cases h3
        have hk := restore_kept ctx rc xs ys haux hctor hrec hres hf h0
        simp only [FVIn, anyFVar] at hfv
        simp only [anyName] at hres
        have e1 : rn xs ys (.mdata x') k = .mdata (rn xs ys x' k) := rfl
        rw [e1] at hk ⊢
        rw [rM_mdata _ hk, ih k x' hfv hres hx]
        rfl
      · exact restore_top ctx rc xs ys hP hlx hly hinv hrecAux hfv hf h
  | proj s i x ih =>
      intro k e' hfv hres h
      by_cases hf : replaceIfNested ctx xs (.proj s i x) = .ok none
      · have h0 := h
        rw [rM_proj _ hf] at h
        obtain ⟨x', hx, h3⟩ := bind_ok' h
        cases h3
        have hk := restore_kept ctx rc xs ys haux hctor hrec hres hf h0
        simp only [FVIn, anyFVar] at hfv
        simp only [anyName, Bool.or_eq_false_iff] at hres
        have e1 : rn xs ys (.proj s i x') k = .proj s i (rn xs ys x' k) := rfl
        rw [e1] at hk ⊢
        rw [rM_proj _ hk, ih k x' hfv hres.2 hx]
        rfl
      · exact restore_top ctx rc xs ys hP hlx hly hinv hrecAux hfv hf h
  | bvar | fvar | sort | const | lit =>
      intro k e' hfv hres h
      exact restore_atom ctx rc xs ys hP hlx hly hinv hrecAux haux hctor hrec rfl hfv hres h


theorem nodup_take {α : Type} {l : List α} (h : l.Nodup) (i : Nat) : (l.take i).Nodup :=
  List.Nodup.sublist (List.take_sublist i l) h

/-- Opening a telescope with `ys`, then closing it over `ys`, gives the telescope back when its
domains and body have no free variable and no loose bound variable beyond the binders. -/
theorem close_open_doms (ys : List Nat) (hys : ys.Nodup) (ds : List Expr) (hl : ys.length = ds.length)
    (hfv : ∀ i, i < ds.length → anyFVar (fun _ => true) (ds.getD i default) = false)
    (hlo : ∀ i, i < ds.length → hasLooseBVarGE (ds.getD i default) (0 + i) = false) :
    ∀ i, i < ys.length →
      abstractFV (ys.take i) ((openDoms ys ds).getD i default) 0 = ds.getD i default := by
  intro i hi
  rw [openDoms_getD ys ds hl i hi]
  refine abstract_instRev (ys.take i) (nodup_take hys i) _ 0 (hfv i (hl ▸ hi)) ?_
  rw [length_take_le ys i (Nat.le_of_lt hi)]
  exact hlo i (hl ▸ hi)

/-- **Floor IND-NESTED-1, paid.** On constructor types, restoration inverts elimination: for a
constructor type `c` with no free variable (`check_no_metavar_no_fvar`, #14607), no loose bound
variable, and no `_nested` name (`check_no_nested_aux`, #14616), eliminating its nested
occurrences over the parameters `As` against the final table and restoring over fresh distinct
`As'` gives back `c`. Two hypotheses differ from the blueprint statement, which was false:
`hbv` (closed in bound variables; the kernel's `tc().check` of the eliminated type ensures it)
and `hrecAux` (the recursor-name map does not answer for an auxiliary type's name; the kernel
restores constructor types with the empty map). `hdisj` is dropped: it is not needed. -/
theorem restore_eliminateCtor (ctx : NestedCtx) (rc : RestoreCtx) (As As' : List Nat)
    (c c' : Expr)
    (hP : ctx.params.Nodup) (hAs : As.Nodup) (hAs' : As'.Nodup)
    (hlen' : As'.length = ctx.params.length)
    (hclosed : anyFVar (fun _ => true) c = false)
    (hbv : hasLooseBVars c = false)
    (hres : anyName (fun n => nestedPrefix.isPrefixOf n) c = false)
    (hinv : ∀ key n, (key, n) ∈ ctx.table → rc.aux2nested n = some key)
    (hrecAux : ∀ key n, (key, n) ∈ ctx.table → rc.recMap n = none)
    (haux : ∀ n key, rc.aux2nested n = some key → nestedPrefix.isPrefixOf n = true)
    (hctor : ∀ n r, rc.auxCtor n = some r → nestedPrefix.isPrefixOf n = true)
    (hrec : ∀ n r, rc.recMap n = some r → nestedPrefix.isPrefixOf n = true)
    (h : eliminateCtor ctx As c = .ok c') :
    restoreNested ctx.params rc As' c' = .ok c := by
  -- elimination
  unfold eliminateCtor at h
  have hl : As.length = ctx.params.length := by
    by_cases hl : As.length = ctx.params.length
    · exact hl
    · simp only [ne_eq, hl, not_false_eq_true, ite_true] at h; cases h
  simp only [ne_eq, hl, not_true_eq_false, ite_false] at h
  obtain ⟨⟨doms, body⟩, hopen, h2⟩ := bind_ok h
  obtain ⟨body', hrep, h3⟩ := bind_ok h2
  cases h3
  obtain ⟨Dc, E, hDl, rfl⟩ := open_shape As c doms body hopen
  rw [open_piTele false As Dc E hDl.symm] at hopen
  simp only [Except.ok.injEq, Prod.mk.injEq] at hopen
  obtain ⟨rfl, rfl⟩ := hopen
  have ⟨hDfv, hEfv⟩ := piTele_anyFVar _ Dc E hclosed
  have ⟨hDlo, hEl⟩ := piTele_loose Dc E 0 hbv
  have hEn := piTele_anyName _ Dc E hres
  rw [Nat.zero_add, hDl] at hEl
  have hc' : closeBinders true As (openDoms As Dc) body' = piTele Dc (abstractFV As body' 0) :=
    close_piTele true As _ Dc body' hDl.symm (Or.inl rfl)
      (close_open_doms As hAs Dc hDl.symm hDfv hDlo)
  rw [hc']
  -- restoration
  have hl' : As'.length = Dc.length := by rw [hlen', ← hl, hDl]
  have hrest : replaceM (restF ctx.params rc As') (rn As As' body' 0) 0 =
      .ok (instantiateRevFV As' E 0) := by
    rw [restore_replaceM ctx rc As As' hP hl hlen' hinv hrecAux haux hctor hrec _ 0 body'
      (instRev_fvarIn As hAs E 0 hEfv) (by rw [anyName_instRev]; exact hEn) hrep]
    unfold rn
    rw [abstract_instRev As hAs E 0 hEfv (by rw [Nat.zero_add]; exact hEl)]
  have hpi : (match piTele Dc (abstractFV As body' 0) with | .pi .. => true | _ => false) = true ∨
      As' = [] := by
    cases Dc with
    | nil => exact Or.inr (List.eq_nil_of_length_eq_zero hl')
    | cons => exact Or.inl rfl
  have hclose := close_piTele _ As' (openDoms As' Dc) Dc (instantiateRevFV As' E 0) hl' hpi
    (close_open_doms As' hAs' Dc hl' hDfv hDlo)
  rw [abstract_instRev As' hAs' E 0 hEfv (by rw [Nat.zero_add, hl', hDl]; exact hEl)] at hclose
  unfold restoreNested
  simp only [ne_eq, hlen', not_true_eq_false, ite_false]
  rw [open_piTele true As' Dc _ hl']
  show (replaceM (restF ctx.params rc As') (rn As As' body' 0) 0 >>= fun b =>
    pure (closeBinders _ As' (openDoms As' Dc) b)) = _
  rw [hrest]
  exact congrArg Except.ok hclose


/-- An accepted declaration's constructor types meet the reserved-name hypothesis, so the round
trip holds for each of them (with `guardDecl_restore_hyp`, TB-K-NESTEDGUARD). -/
theorem restore_guarded (ctx : NestedCtx) (rc : RestoreCtx) (As As' : List Nat)
    {ts : List IndType} (hg : guardDecl ts = true) {t : IndType} (ht : t ∈ ts)
    {cn : Name × Expr} (hcn : cn ∈ t.ctors) (c' : Expr)
    (hP : ctx.params.Nodup) (hAs : As.Nodup) (hAs' : As'.Nodup)
    (hlen' : As'.length = ctx.params.length)
    (hclosed : anyFVar (fun _ => true) cn.2 = false)
    (hbv : hasLooseBVars cn.2 = false)
    (hinv : ∀ key n, (key, n) ∈ ctx.table → rc.aux2nested n = some key)
    (hrecAux : ∀ key n, (key, n) ∈ ctx.table → rc.recMap n = none)
    (haux : ∀ n key, rc.aux2nested n = some key → nestedPrefix.isPrefixOf n = true)
    (hctor : ∀ n r, rc.auxCtor n = some r → nestedPrefix.isPrefixOf n = true)
    (hrec : ∀ n r, rc.recMap n = some r → nestedPrefix.isPrefixOf n = true)
    (h : eliminateCtor ctx As cn.2 = .ok c') :
    restoreNested ctx.params rc As' c' = .ok cn.2 :=
  restore_eliminateCtor ctx rc As As' cn.2 c' hP hAs hAs' hlen' hclosed hbv
    (guardDecl_restore_hyp hg ht hcn) hinv hrecAux haux hctor hrec h

/-! ## The blueprint statement was false -/

/-- The statement Blueprint/Kernel/InductiveNested.lean carried for IND-NESTED-1, verbatim. -/
def BlueprintStatement : Prop :=
  ∀ (ctx : NestedCtx) (rc : RestoreCtx) (As As' : List Nat) (c c' : Expr),
    ctx.params.Nodup → As.Nodup → As'.Nodup → (∀ x ∈ As, x ∉ ctx.params) →
    As'.length = ctx.params.length →
    anyFVar (fun _ => true) c = false →
    anyName (fun n => nestedPrefix.isPrefixOf n) c = false →
    (∀ key n, (key, n) ∈ ctx.table → rc.aux2nested n = some key) →
    (∀ n key, rc.aux2nested n = some key → nestedPrefix.isPrefixOf n = true) →
    (∀ n r, rc.auxCtor n = some r → nestedPrefix.isPrefixOf n = true) →
    (∀ n r, rc.recMap n = some r → nestedPrefix.isPrefixOf n = true) →
    eliminateCtor ctx As c = .ok c' →
    restoreNested ctx.params rc As' c' = .ok c

/-- `Tree`, `List`, and the auxiliary name `_nested.List_1`. -/
def exTree : Name := ["Tree"]
def exList : Name := ["List"]
def exAux : Name := ["_nested", "List_1"]

/-- One parameter, free variable `100`; the table holds `List (Tree p) ↦ _nested.List_1`. -/
def exCtx : NestedCtx where
  envNParams n := if n = exList then some 1 else none
  newTypes := [exTree, exAux]
  params := [100]
  table := [(.app (.const exList [.zero]) (.app (.const exTree []) (.fvar 100)), exAux)]
  lvls := []

def exRc : RestoreCtx where
  aux2nested n := if n = exAux then
    some (.app (.const exList [.zero]) (.app (.const exTree []) (.fvar 100))) else none
  auxCtor _ := none
  recMap _ := none

/-- A constructor type with a loose bound variable: `(α : Type 0) → #5`. -/
def exLoose : Expr := .pi (.sort .zero) (.bvar 5)

/-- Elimination lowers the loose variable when it opens the parameter and does not raise it when
it closes; restoration does the same again. -/
theorem loose_breaks :
    eliminateCtor exCtx [7] exLoose = .ok (.pi (.sort .zero) (.bvar 4)) ∧
      restoreNested exCtx.params exRc [9] (.pi (.sort .zero) (.bvar 4)) =
        .ok (.pi (.sort .zero) (.bvar 3)) := ⟨rfl, rfl⟩

/-- No parameters, so the occurrence `List Tree` becomes the bare constant `_nested.List_1`,
which a recursor-name map answering for that name rewrites first. -/
def exCtx0 : NestedCtx where
  envNParams n := if n = exList then some 1 else none
  newTypes := [exTree, exAux]
  params := []
  table := [(.app (.const exList [.zero]) (.const exTree []), exAux)]
  lvls := []

def exRc0 : RestoreCtx where
  aux2nested n := if n = exAux then some (.app (.const exList [.zero]) (.const exTree [])) else none
  auxCtor _ := none
  recMap n := if n = exAux then some ["_nested", "rec_1"] else none

/-- `List Tree → Tree`. -/
def exNode0 : Expr := .pi (.app (.const exList [.zero]) (.const exTree [])) (.const exTree [])

theorem recMap_breaks :
    eliminateCtor exCtx0 [] exNode0 = .ok (.pi (.const exAux []) (.const exTree [])) ∧
      restoreNested exCtx0.params exRc0 [] (.pi (.const exAux []) (.const exTree [])) =
        .ok (.pi (.const ["_nested", "rec_1"] []) (.const exTree [])) := ⟨rfl, rfl⟩

theorem nodup_one (x : Nat) : [x].Nodup := List.nodup_cons.mpr ⟨(fun h => nomatch h), List.nodup_nil⟩

/-- **The blueprint statement was false**, on two counts: a loose bound variable in `c`
(`loose_breaks`), and a recursor-name map answering for an auxiliary type's name
(`recMap_breaks`). Each witness meets every other hypothesis. -/
theorem blueprintStatement_false : ¬ BlueprintStatement := by
  intro H
  have h1 := H exCtx exRc [7] [9] exLoose _ (nodup_one 100) (nodup_one 7) (nodup_one 9)
    (fun x hx hp => by
      cases hx with
      | head => cases hp with
        | tail _ h => nomatch h
      | tail _ h => nomatch h)
    rfl rfl rfl
    (fun key n hm => by
      cases hm with
      | head => rfl
      | tail _ h => nomatch h)
    (fun n key h => by
      unfold exRc at h
      simp only at h
      split at h
      · next he => rw [he]; rfl
      · cases h)
    (fun _ _ h => nomatch h) (fun _ _ h => nomatch h) loose_breaks.1
  rw [loose_breaks.2] at h1
  cases h1

theorem blueprintStatement_false' :
    ∃ (ctx : NestedCtx) (rc : RestoreCtx) (c c' : Expr),
      ctx.params = [] ∧ anyFVar (fun _ => true) c = false ∧ hasLooseBVars c = false ∧
      anyName (fun n => nestedPrefix.isPrefixOf n) c = false ∧
      (∀ key n, (key, n) ∈ ctx.table → rc.aux2nested n = some key) ∧
      (∀ n key, rc.aux2nested n = some key → nestedPrefix.isPrefixOf n = true) ∧
      (∀ n r, rc.auxCtor n = some r → nestedPrefix.isPrefixOf n = true) ∧
      (∀ n r, rc.recMap n = some r → nestedPrefix.isPrefixOf n = true) ∧
      eliminateCtor ctx [] c = .ok c' ∧ restoreNested ctx.params rc [] c' ≠ .ok c := by
  refine ⟨exCtx0, exRc0, exNode0, _, rfl, rfl, rfl, rfl, ?_, ?_, (fun _ _ h => nomatch h), ?_,
    recMap_breaks.1, ?_⟩
  · intro key n hm
    cases hm with
    | head => rfl
    | tail _ h => nomatch h
  · intro n key h
    unfold exRc0 at h
    simp only at h
    split at h
    · next he => rw [he]; rfl
    · cases h
  · intro n r h
    unfold exRc0 at h
    simp only at h
    split at h
    · next he => rw [he]; rfl
    · cases h
  · rw [recMap_breaks.2]
    intro h
    cases h

/-! ## Non-degeneracy -/

/-- `Tree.node : (α : Type) → List (Tree α) → Tree α`. -/
def exNode : Expr :=
  .pi (.sort (.succ .zero)) (.pi (.app (.const exList [.zero]) (.app (.const exTree []) (.bvar 0)))
    (.app (.const exTree []) (.bvar 1)))

/-- Elimination rewrites the field to `_nested.List_1 α`, and restoration over a different
parameter gives `Tree.node` back. -/
theorem node_roundTrip :
    eliminateCtor exCtx [7] exNode =
        .ok (.pi (.sort (.succ .zero)) (.pi (.app (.const exAux []) (.bvar 0))
          (.app (.const exTree []) (.bvar 1)))) ∧
      restoreNested exCtx.params exRc [9] (.pi (.sort (.succ .zero))
        (.pi (.app (.const exAux []) (.bvar 0)) (.app (.const exTree []) (.bvar 1)))) = .ok exNode :=
  ⟨rfl, rfl⟩

/-- Without `check_no_nested_aux` (#14616): a constructor that itself names `_nested.List_1` is
left alone by elimination and rewritten by restoration. -/
theorem nestedAux_breaks :
    eliminateCtor exCtx [7] (.pi (.sort (.succ .zero)) (.pi (.app (.const exAux []) (.bvar 0))
        (.app (.const exTree []) (.bvar 1)))) =
      .ok (.pi (.sort (.succ .zero)) (.pi (.app (.const exAux []) (.bvar 0))
        (.app (.const exTree []) (.bvar 1)))) ∧
    restoreNested exCtx.params exRc [9] (.pi (.sort (.succ .zero))
        (.pi (.app (.const exAux []) (.bvar 0)) (.app (.const exTree []) (.bvar 1)))) = .ok exNode :=
  ⟨rfl, rfl⟩

end Formalization.Kernel.InductiveNested
