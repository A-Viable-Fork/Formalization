/-
Recursor (iota) reduction, on a mirror of `inductive_reduce_rec` and its helpers
(src/kernel/inductive.h and inductive.cpp at 470d5ce; called from `type_checker::reduce_recursor`
in type_checker.cpp).

What is mirrored, case for case:

* `inductive_reduce_rec` (inductive.h 76-121): the recursor lookup, the major premise at
  `get_major_idx() = nparams + nmotives + nminors + nindices`, the K conversion, `whnf`, the
  literal and structure-eta conversions, `get_rec_rule_for`, the two guards (`nfields` against
  the major's arguments, the number of universe levels), `instantiate_lparams` on the rule's
  right-hand side, and the three `mk_app` calls: parameters, motives and minor premises from the
  recursor application, the last `nfields` arguments of the major, and the arguments after the
  major.
* `to_cnstr_when_K` and `mk_nullary_cnstr` (inductive.h 30-50, inductive.cpp 88-97);
  `to_cnstr_when_structure`, `expand_eta_struct`, `is_constructor_app` (inductive.h 62-74,
  inductive.cpp 53-60, 99-112); `get_rec_rule_for` (inductive.cpp 114-122);
  `nat_lit_to_constructor` (inductive.cpp 1359-1366, from Formalization/Kernel/NatLit.lean);
  `instantiate_lparams` (instantiate.cpp 232-245) over the level mirror `instantiateK` of
  TB-K-LEVELINST.

Receipts (staged in reports/recreduce/receipts-pending.json): K330 to K352 for the mirrored
lines; K147 and K148 (`instantiate_lparams`), K159 (structure eta skipped on propositions), K257
(`init_K_target`) and K287 (`nat_lit_to_constructor`, staged with the Nat literal work).

Oracles. `whnf`, `infer_type`, `is_def_eq` and `is_prop` are the closures `reduce_recursor`
passes; they are fields of `Oracles` and nothing is assumed about them. The environment is read
through `Env`: which names are recursors (with their `recursor_val`), constructors, the first
constructor of an inductive, a constructor's parameter and field counts, and
`is_non_rec_structure`.

Modelling choices.
* Terms are Formalization/Kernel/Expr.lean's: no metavariables, so the `has_expr_mvar` early
  exit of `to_cnstr_when_K` never fires; literals are natural numbers, so the string-literal
  branch (`string_lit_to_constructor`) is not mirrored.
* `recursor_val::get_major_induct` walks the recursor's type; here it is the field
  `majorInduct`.
* `buffer::shrink(n)` asserts `n <= size()` and otherwise does nothing in a release build; that
  is `List.take`.
* Exceptions raised by the oracles are not modelled: they abort the whole check, which is not a
  reduction outcome.
* `instantiate_lparams` is mirrored without its `has_param_univ` shortcuts; they are identities
  (`instLParams_of_noParam`).

What is proved.
* (a) When it fires, the result is the rule's right-hand side, universe-instantiated, applied to
  the recursor's first `nparams + nmotives + nminors` arguments, then the last `nfields`
  arguments of the converted major, then every argument after the major
  (`reduceRec_eq_some_iff`). For a constructor application `c ps fs` with `nfields = |fs|` the
  fields are exactly `fs`, however many parameters the constructor carries
  (`fieldsOf_append`, `reduceRec_ctorApp`); likewise for literals (`reduceRec_lit_zero`,
  `reduceRec_lit_succ`), structure eta (`reduceRec_structEta`: the fields are the projections)
  and K (`reduceRec_K`).
* (b) It fires only when the converted major is headed by the constructor of one of the
  recursor's rules, and that major is the `whnf` of the (K-converted) premise, the constructor
  form of a literal, or the structure-eta expansion under its stated conditions
  (`reduceRec_fires`, `prepMajor_cases`).
* (c) The K conversion changes the premise only when `recursor_val::is_k()`, which
  `declare_recursors` sets to `m_K_target`, the gate `kTarget` of TB-K-INDELIM; so it runs only
  on nullary single-constructor predicates (`kStep_gate`).
* Non-degeneracy: four wrong mirrors are refuted on concrete recursors (fields read after the
  recursor's parameters, extra arguments off by one, the first rule regardless of the
  constructor, the major index without the indices).

Crux record (CONTRACT.md). Hard step: the argument arithmetic, in particular that the fields are
the last `nfields` arguments of the major, counted from the end because a nested auxiliary
recursor has fewer parameters than the constructor it reduces. Disposition: proved
(`fieldsOf_append`); a mirror counting from the recursor's parameters is refuted
(`recParams_refuted`). The meaning of the result (that the rule's right-hand side is the right
one) is pre-empted by choice of object: the rules are built by `mk_rec_rules`, trusted code
re-checked by `check_recursors` (TB-K-INDUCTIVE), and are data here.
-/
import Formalization.Kernel.Expr
import Formalization.Kernel.LevelInst
import Formalization.Kernel.InductiveElim
import Formalization.Kernel.NatLit

namespace Formalization.Kernel.RecReduce

open Formalization.Kernel.Level (Level)
open Formalization.Kernel.Expr (Expr Name)
open Formalization.Kernel.Expr.Expr (getAppFn getAppArgs mkAppN getAppFn_mkAppN getAppArgs_mkAppN
  mkAppN_append)
open Formalization.Kernel.LevelInst (hasParam instantiateK instT instT_of_hasParam_false)
open Formalization.Kernel.NatLit (natLitToConstructor natZeroN natSuccN)
open Formalization.Kernel.InductiveElim (Shape kTarget KTarget kTarget_iff)

/-! ## The environment and the oracles -/

/-- `recursor_rule`: constructor name, number of fields, right-hand side. -/
structure RecRule where
  cnstr : Name
  nfields : Nat
  rhs : Expr

/-- `recursor_val`, the fields `inductive_reduce_rec` reads. `majorInduct` is
`get_major_induct()`, the head of the major premise's type in the recursor's type. -/
structure RecVal where
  lparams : List Nat
  nparams : Nat
  nindices : Nat
  nmotives : Nat
  nminors : Nat
  rules : List RecRule
  k : Bool
  majorInduct : Name

/-- `get_major_idx()`. -/
def RecVal.majorIdx (rv : RecVal) : Nat := rv.nparams + rv.nmotives + rv.nminors + rv.nindices

/-- What the reduction reads from the environment. -/
structure Env where
  /-- `env.find(n)` is a recursor, with its value. -/
  recursor : Name → Option RecVal
  /-- `is_constructor(env, n)`. -/
  isCtor : Name → Bool
  /-- `get_first_cnstr(env, n)`. -/
  firstCtor : Name → Option Name
  /-- `constructor_val::get_nparams()`. -/
  ctorNParams : Name → Nat
  /-- `constructor_val::get_nfields()`. -/
  ctorNFields : Name → Nat
  /-- `is_non_rec_structure(env, n)`: an inductive with one constructor, no index, not recursive. -/
  nonRecStruct : Name → Bool

/-- The closures `reduce_recursor` passes (type_checker.cpp 399-403). -/
structure Oracles where
  whnf : Expr → Expr
  infer : Expr → Expr
  isDefEq : Expr → Expr → Bool
  isProp : Expr → Bool

/-! ## The mirror -/

/-- `instantiate_lparams(e, lps, ls)`: every universe level in a sort or constant goes through the
level `instantiate` (TB-K-LEVELINST, with its pointer behaviour). -/
def instLParams (ps : List Nat) (ls : List Level) : Expr → Expr
  | .sort l => .sort (instantiateK ps ls l)
  | .const n us => .const n (us.map (instantiateK ps ls))
  | .app f a => .app (instLParams ps ls f) (instLParams ps ls a)
  | .lam t b => .lam (instLParams ps ls t) (instLParams ps ls b)
  | .pi t b => .pi (instLParams ps ls t) (instLParams ps ls b)
  | .letE t v b => .letE (instLParams ps ls t) (instLParams ps ls v) (instLParams ps ls b)
  | .mdata e => .mdata (instLParams ps ls e)
  | .proj s i e => .proj s i (instLParams ps ls e)
  | e => e

/-- `has_param_univ`: some level in the term mentions a parameter. -/
def hasParamUniv : Expr → Bool
  | .sort l => hasParam l
  | .const _ us => us.any hasParam
  | .app f a | .lam f a | .pi f a => hasParamUniv f || hasParamUniv a
  | .letE t v b => hasParamUniv t || hasParamUniv v || hasParamUniv b
  | .mdata e | .proj _ _ e => hasParamUniv e
  | _ => false

/-- `rec_args[i]`, guarded by `i < size`. -/
def nth? {α : Type} : List α → Nat → Option α
  | [], _ => none
  | a :: _, 0 => some a
  | _ :: as, i + 1 => nth? as i

/-- The loop of `get_rec_rule_for`: the first rule whose constructor is `n`. -/
def findRule (n : Name) : List RecRule → Option RecRule
  | [] => none
  | r :: rs => if r.cnstr = n then some r else findRule n rs

/-- `get_rec_rule_for`. -/
def getRecRuleFor (rv : RecVal) (major : Expr) : Option RecRule :=
  match getAppFn major with
  | .const n _ => findRule n rv.rules
  | _ => none

/-- `is_constructor_app`. -/
def isConstructorApp (E : Env) (e : Expr) : Bool :=
  match getAppFn e with
  | .const n _ => E.isCtor n
  | _ => false

/-- `mk_nullary_cnstr`: the first constructor of the type's head, at the head's levels, applied
to the first `np` arguments of the type. -/
def mkNullaryCnstr (E : Env) (type : Expr) (np : Nat) : Option Expr :=
  match getAppFn type with
  | .const d ls =>
    match E.firstCtor d with
    | some c => some (mkAppN (.const c ls) ((getAppArgs type).take np))
    | none => none
  | _ => none

/-- `to_cnstr_when_K`. -/
def toCnstrWhenK (E : Env) (O : Oracles) (rv : RecVal) (e : Expr) : Expr :=
  match getAppFn (O.whnf (O.infer e)) with
  | .const I _ =>
    if I = rv.majorInduct then
      match mkNullaryCnstr E (O.whnf (O.infer e)) rv.nparams with
      | some c => if O.isDefEq (O.whnf (O.infer e)) (O.infer c) then c else e
      | none => e
    else e
  | _ => e

/-- The K step of `inductive_reduce_rec`: `to_cnstr_when_K` only when `rec_val.is_k()`. -/
def kStep (E : Env) (O : Oracles) (rv : RecVal) (m : Expr) : Expr :=
  if rv.k then toCnstrWhenK E O rv m else m

/-- The projections `e.0`, …, `e.(n-1)` of `expand_eta_struct`'s loop. -/
def projs (I : Name) (e : Expr) : Nat → List Expr
  | 0 => []
  | n + 1 => projs I e n ++ [Expr.proj I n e]

/-- `expand_eta_struct`. -/
def expandEtaStruct (E : Env) (eType e : Expr) : Expr :=
  match getAppFn eType with
  | .const I ls =>
    match E.firstCtor I with
    | some c => mkAppN (mkAppN (.const c ls) ((getAppArgs eType).take (E.ctorNParams c)))
        (projs I e (E.ctorNFields c))
    | none => e
  | _ => e

/-- `to_cnstr_when_structure`. -/
def toCnstrWhenStructure (E : Env) (O : Oracles) (I : Name) (e : Expr) : Expr :=
  if !E.nonRecStruct I || isConstructorApp E e then e
  else
    match getAppFn (O.whnf (O.infer e)) with
    | .const n _ =>
      if n = I then (if O.isProp (O.whnf (O.infer e)) then e else expandEtaStruct E (O.whnf (O.infer e)) e)
      else e
    | _ => e

/-- The major premise as `inductive_reduce_rec` hands it to `get_rec_rule_for` (inductive.h
90-99): K step, `whnf`, then the literal or the structure-eta conversion. -/
def prepMajor (E : Env) (O : Oracles) (rv : RecVal) (m : Expr) : Expr :=
  match O.whnf (kStep E O rv m) with
  | .lit v => natLitToConstructor v
  | w => toCnstrWhenStructure E O rv.majorInduct w

/-- `mk_app(rhs, nfields, major_args.data() + nparams)` with
`nparams = major_args.size() - nfields`: the last `nf` arguments. -/
def fieldsOf (nf : Nat) (margs : List Expr) : List Expr := (margs.drop (margs.length - nf)).take nf

/-- The last `mk_app`: the arguments after the major premise, if any. -/
def appendExtras (rv : RecVal) (args : List Expr) (r : Expr) : Expr :=
  if rv.majorIdx + 1 < args.length then mkAppN r (args.drop (rv.majorIdx + 1)) else r

/-- `inductive_reduce_rec` (inductive.h 76-121). -/
def reduceRec (E : Env) (O : Oracles) (e : Expr) : Option Expr :=
  match getAppFn e with
  | .const n ls =>
    match E.recursor n with
    | none => none
    | some rv =>
      match nth? (getAppArgs e) rv.majorIdx with
      | none => none
      | some m =>
        match getRecRuleFor rv (prepMajor E O rv m) with
        | none => none
        | some rule =>
          if (getAppArgs (prepMajor E O rv m)).length < rule.nfields then none
          else if ls.length = rv.lparams.length then
            some (appendExtras rv (getAppArgs e)
              (mkAppN (mkAppN (instLParams rv.lparams ls rule.rhs)
                  ((getAppArgs e).take (rv.nparams + rv.nmotives + rv.nminors)))
                (fieldsOf rule.nfields (getAppArgs (prepMajor E O rv m)))))
          else none
  | _ => none

/-! ## Specifications -/

/-- `r` is the first rule of `rs` whose constructor is `n`. -/
def FirstRule (rs : List RecRule) (n : Name) (r : RecRule) : Prop :=
  ∃ pre post, rs = pre ++ r :: post ∧ r.cnstr = n ∧ ∀ q ∈ pre, q.cnstr ≠ n

/-- The K conversion either left the premise alone, or `is_k()` holds, the premise's type is
headed by the major inductive, and the premise was replaced by that inductive's first
constructor applied to the type's first `nparams` arguments, whose type the oracle accepted as
definitionally equal. -/
def KConv (E : Env) (O : Oracles) (rv : RecVal) (m m₁ : Expr) : Prop :=
  m₁ = m ∨
  (rv.k = true ∧ ∃ us c, getAppFn (O.whnf (O.infer m)) = .const rv.majorInduct us ∧
    E.firstCtor rv.majorInduct = some c ∧
    m₁ = mkAppN (.const c us) ((getAppArgs (O.whnf (O.infer m))).take rv.nparams) ∧
    O.isDefEq (O.whnf (O.infer m)) (O.infer m₁) = true)

/-- Structure eta replaced `w` by `M`: the major inductive is a non-recursive structure, `w` is
not a constructor application, its type is headed by that structure and is not a proposition,
and `M` is the eta expansion. -/
def StructEta (E : Env) (O : Oracles) (I : Name) (w M : Expr) : Prop :=
  E.nonRecStruct I = true ∧ isConstructorApp E w = false ∧
  (∃ us, getAppFn (O.whnf (O.infer w)) = .const I us) ∧ O.isProp (O.whnf (O.infer w)) = false ∧
  M = expandEtaStruct E (O.whnf (O.infer w)) w

/-! ## List facts, by induction (the core versions can reach `omega`) -/

theorem ite_pos' {α : Sort _} {c : Prop} [h : Decidable c] (hc : c) {a b : α} :
    ite c a b = a := by
  cases h with
  | isTrue _ => rfl
  | isFalse h' => exact absurd hc h'

theorem ite_neg' {α : Sort _} {c : Prop} [h : Decidable c] (hc : ¬ c) {a b : α} :
    ite c a b = b := by
  cases h with
  | isTrue h' => exact absurd h' hc
  | isFalse _ => rfl

theorem take_append_of_le {α : Type} : ∀ (n : Nat) (l l' : List α), n ≤ l.length →
    (l ++ l').take n = l.take n
  | 0, _, _, _ => rfl
  | _ + 1, [], _, h => absurd h (Nat.not_succ_le_zero _)
  | n + 1, a :: l, l', h => by
      show a :: (l ++ l').take n = a :: l.take n
      rw [take_append_of_le n l l' (Nat.le_of_succ_le_succ h)]

theorem drop_append_length {α : Type} : ∀ (l l' : List α), (l ++ l').drop l.length = l'
  | [], _ => rfl
  | _ :: l, l' => drop_append_length l l'

theorem take_length_self {α : Type} : ∀ (l : List α), l.take l.length = l
  | [] => rfl
  | a :: l => by show a :: l.take l.length = a :: l; rw [take_length_self l]

theorem length_append' {α : Type} : ∀ (l l' : List α), (l ++ l').length = l.length + l'.length
  | [], l' => (Nat.zero_add _).symm
  | _ :: l, l' => by
      show (l ++ l').length + 1 = (l.length + 1) + l'.length
      rw [length_append' l l', Nat.add_right_comm]

theorem nth?_eq_some_iff {α : Type} : ∀ (l : List α) (i : Nat) (a : α),
    nth? l i = some a ↔ ∃ pre post, l = pre ++ a :: post ∧ pre.length = i
  | [], i, a => by
      constructor
      · intro h; cases i <;> cases h
      · rintro ⟨pre, post, h, _⟩
        cases pre <;> cases h
  | b :: l, 0, a => by
      constructor
      · intro h
        cases h
        exact ⟨[], l, rfl, rfl⟩
      · rintro ⟨pre, post, h, hl⟩
        cases pre with
        | nil => cases h; rfl
        | cons _ _ => cases hl
  | b :: l, i + 1, a => by
      show nth? l i = some a ↔ _
      rw [nth?_eq_some_iff l i a]
      constructor
      · rintro ⟨pre, post, h, hl⟩
        exact ⟨b :: pre, post, by rw [h]; rfl, by rw [← hl]; rfl⟩
      · rintro ⟨pre, post, h, hl⟩
        cases pre with
        | nil => cases hl
        | cons c pre =>
          cases h
          exact ⟨pre, post, rfl, Nat.succ.inj hl⟩

theorem nth?_append (pre post : List Expr) (m : Expr) :
    nth? (pre ++ m :: post) pre.length = some m :=
  (nth?_eq_some_iff _ _ _).2 ⟨pre, post, rfl, rfl⟩

/-- The fields of a constructor application `c ps fs`, with `nfields = |fs|`, are `fs`: the
arithmetic `nparams = size - nfields` has no off-by-one, whatever the number of parameters. -/
theorem fieldsOf_append (ps fs : List Expr) : fieldsOf fs.length (ps ++ fs) = fs := by
  unfold fieldsOf
  rw [length_append', Nat.add_sub_cancel, drop_append_length, take_length_self]

theorem fieldsOf_zero (margs : List Expr) : fieldsOf 0 margs = [] := by
  unfold fieldsOf; cases margs.drop (margs.length - 0) <;> rfl

theorem drop_succ_append (m : Expr) (post : List Expr) : ∀ pre : List Expr,
    (pre ++ m :: post).drop (pre.length + 1) = post
  | [] => rfl
  | _ :: pre => drop_succ_append m post pre

theorem appendExtras_eq (rv : RecVal) (pre post : List Expr) (m r : Expr)
    (hl : pre.length = rv.majorIdx) :
    appendExtras rv (pre ++ m :: post) r = mkAppN r post := by
  unfold appendExtras
  have hd : (pre ++ m :: post).drop (rv.majorIdx + 1) = post := by
    rw [← hl]; exact drop_succ_append m post pre
  split
  · rw [hd]
  · rename_i h
    cases post with
    | nil => rfl
    | cons a post =>
      exfalso; apply h
      rw [length_append', ← hl]
      exact Nat.add_lt_add_left (Nat.succ_lt_succ (Nat.zero_lt_succ _)) _

theorem take_prefix (rv : RecVal) (pre post : List Expr) (m : Expr) (hl : pre.length = rv.majorIdx) :
    (pre ++ m :: post).take (rv.nparams + rv.nmotives + rv.nminors) =
      pre.take (rv.nparams + rv.nmotives + rv.nminors) :=
  take_append_of_le _ _ _ (hl ▸ Nat.le_add_right _ _)

theorem findRule_eq_some_iff (n : Name) : ∀ (rs : List RecRule) (r : RecRule),
    findRule n rs = some r ↔ FirstRule rs n r
  | [], r => by
      constructor
      · intro h; cases h
      · rintro ⟨pre, post, h, _, _⟩; cases pre <;> cases h
  | q :: rs, r => by
      unfold findRule
      by_cases hq : q.cnstr = n
      · rw [ite_pos' hq]
        constructor
        · intro h; cases h; exact ⟨[], rs, rfl, hq, fun _ h => by cases h⟩
        · rintro ⟨pre, post, h, hr, hpre⟩
          cases pre with
          | nil => cases h; rfl
          | cons p pre =>
            cases h
            exact absurd hq (hpre _ (List.Mem.head _))
      · rw [ite_neg' hq, findRule_eq_some_iff n rs r]
        constructor
        · rintro ⟨pre, post, h, hr, hpre⟩
          refine ⟨q :: pre, post, by rw [h]; rfl, hr, ?_⟩
          intro x hx
          cases hx with
          | head => exact hq
          | tail _ hx => exact hpre x hx
        · rintro ⟨pre, post, h, hr, hpre⟩
          cases pre with
          | nil => cases h; exact absurd hr hq
          | cons p pre =>
            cases h
            exact ⟨pre, post, rfl, hr, fun x hx => hpre x (List.Mem.tail _ hx)⟩

theorem FirstRule.mem {rs : List RecRule} {n : Name} {r : RecRule} (h : FirstRule rs n r) :
    r ∈ rs := by
  obtain ⟨pre, post, h, _, _⟩ := h
  rw [h]; exact List.mem_append_right _ (List.Mem.head _)

theorem FirstRule.cnstr_eq {rs : List RecRule} {n : Name} {r : RecRule} (h : FirstRule rs n r) :
    r.cnstr = n := by
  obtain ⟨_, _, _, h, _⟩ := h; exact h

/-- `get_rec_rule_for` finds the first rule for the major's head constructor, and nothing else. -/
theorem getRecRuleFor_eq_some_iff (rv : RecVal) (M : Expr) (r : RecRule) :
    getRecRuleFor rv M = some r ↔ ∃ c us, getAppFn M = .const c us ∧ FirstRule rv.rules c r := by
  unfold getRecRuleFor
  constructor
  · intro h
    split at h
    · rename_i c us hc
      exact ⟨c, us, hc, (findRule_eq_some_iff c rv.rules r).1 h⟩
    · cases h
  · rintro ⟨c, us, hc, hf⟩
    rw [hc]; exact (findRule_eq_some_iff c rv.rules r).2 hf

/-! ## (a) The result, exactly -/

/-- When it fires, the result is the rule's right-hand side at the recursor's universe levels,
applied to the parameters, motives and minor premises, the last `nfields` arguments of the
converted major, and the arguments after the major; and conversely these conditions make it
fire. -/
theorem reduceRec_eq_some_iff (E : Env) (O : Oracles) (e r : Expr) :
    reduceRec E O e = some r ↔
    ∃ n ls rv pre m post rule,
      getAppFn e = .const n ls ∧ E.recursor n = some rv ∧
      getAppArgs e = pre ++ m :: post ∧ pre.length = rv.majorIdx ∧
      getRecRuleFor rv (prepMajor E O rv m) = some rule ∧
      rule.nfields ≤ (getAppArgs (prepMajor E O rv m)).length ∧
      ls.length = rv.lparams.length ∧
      r = mkAppN (instLParams rv.lparams ls rule.rhs)
        (pre.take (rv.nparams + rv.nmotives + rv.nminors) ++
          fieldsOf rule.nfields (getAppArgs (prepMajor E O rv m)) ++ post) := by
  constructor
  · intro h
    unfold reduceRec at h
    split at h
    · rename_i n ls hfn
      split at h
      · cases h
      · rename_i rv hrv
        split at h
        · cases h
        · rename_i m hm
          obtain ⟨pre, post, hargs, hlen⟩ := (nth?_eq_some_iff _ _ _).1 hm
          split at h
          · cases h
          · rename_i rule hrule
            split at h
            · cases h
            · rename_i hlt
              split at h
              · rename_i hls
                cases h
                refine ⟨n, ls, rv, pre, m, post, rule, hfn, hrv, hargs, hlen, hrule,
                  Nat.le_of_not_lt hlt, hls, ?_⟩
                rw [hargs, appendExtras_eq rv pre post m _ hlen, take_prefix rv pre post m hlen,
                  ← mkAppN_append, ← mkAppN_append, List.append_assoc]
              · cases h
    · cases h
  · rintro ⟨n, ls, rv, pre, m, post, rule, hfn, hrv, hargs, hlen, hrule, hle, hls, hr⟩
    unfold reduceRec
    rw [hfn]
    simp only [hrv, hargs, ← hlen, nth?_append, hrule]
    rw [ite_neg' (Nat.not_lt_of_le hle), ite_pos' hls, hr, appendExtras_eq rv pre post m _ hlen,
      take_prefix rv pre post m hlen, ← mkAppN_append, ← mkAppN_append, List.append_assoc]

/-- The general firing lemma, for a recursor application written out. -/
theorem reduceRec_of {E : Env} {O : Oracles} {n : Name} {ls : List Level} {rv : RecVal}
    {pre post : List Expr} {m : Expr} {rule : RecRule}
    (hrv : E.recursor n = some rv) (hlen : pre.length = rv.majorIdx)
    (hrule : getRecRuleFor rv (prepMajor E O rv m) = some rule)
    (hle : rule.nfields ≤ (getAppArgs (prepMajor E O rv m)).length)
    (hls : ls.length = rv.lparams.length) :
    reduceRec E O (mkAppN (.const n ls) (pre ++ m :: post)) =
      some (mkAppN (instLParams rv.lparams ls rule.rhs)
        (pre.take (rv.nparams + rv.nmotives + rv.nminors) ++
          fieldsOf rule.nfields (getAppArgs (prepMajor E O rv m)) ++ post)) :=
  (reduceRec_eq_some_iff E O _ _).2 ⟨n, ls, rv, pre, m, post, rule, getAppFn_mkAppN _ _, hrv,
    by rw [getAppArgs_mkAppN]; rfl, hlen, hrule, hle, hls, rfl⟩

theorem getAppFn_mkAppN_const (c : Name) (us : List Level) (as : List Expr) :
    getAppFn (mkAppN (.const c us) as) = .const c us := getAppFn_mkAppN _ _

theorem getAppArgs_mkAppN_const (c : Name) (us : List Level) (as : List Expr) :
    getAppArgs (mkAppN (.const c us) as) = as := by
  rw [getAppArgs_mkAppN]; rfl

theorem kStep_of_k_false {E : Env} {O : Oracles} {rv : RecVal} (m : Expr) (hk : rv.k = false) :
    kStep E O rv m = m := by
  unfold kStep; rw [hk]; rfl

theorem toCnstrWhenStructure_ctor {E : Env} {O : Oracles} {I c : Name} {us : List Level}
    {as : List Expr} (hc : E.isCtor c = true) :
    toCnstrWhenStructure E O I (mkAppN (.const c us) as) = mkAppN (.const c us) as := by
  unfold toCnstrWhenStructure isConstructorApp
  rw [getAppFn_mkAppN_const]
  simp only [hc, Bool.or_true, ite_true]

theorem prepMajor_ctor {E : Env} {O : Oracles} {rv : RecVal} {m : Expr} {c : Name}
    {us : List Level} {as : List Expr} (hw : O.whnf (kStep E O rv m) = mkAppN (.const c us) as)
    (hc : E.isCtor c = true) : prepMajor E O rv m = mkAppN (.const c us) as := by
  unfold prepMajor
  rw [hw]
  split
  · rename_i v hv
    have := congrArg getAppFn hv
    rw [getAppFn_mkAppN_const] at this
    cases this
  · exact toCnstrWhenStructure_ctor hc

/-- (a) on a constructor application `c ps fs` with `nfields = |fs|`: the result applies exactly
the fields `fs`, whatever the number of parameters `ps` (nested auxiliary recursors have fewer
than the constructor). -/
theorem reduceRec_ctorApp {E : Env} {O : Oracles} {n c : Name} {ls us : List Level} {rv : RecVal}
    {pre post ps fs : List Expr} {m : Expr} {rule : RecRule}
    (hrv : E.recursor n = some rv) (hlen : pre.length = rv.majorIdx)
    (hk : kStep E O rv m = m) (hw : O.whnf m = mkAppN (.const c us) (ps ++ fs))
    (hc : E.isCtor c = true) (hrule : FirstRule rv.rules c rule) (hnf : rule.nfields = fs.length)
    (hls : ls.length = rv.lparams.length) :
    reduceRec E O (mkAppN (.const n ls) (pre ++ m :: post)) =
      some (mkAppN (instLParams rv.lparams ls rule.rhs)
        (pre.take (rv.nparams + rv.nmotives + rv.nminors) ++ fs ++ post)) := by
  have hp : prepMajor E O rv m = mkAppN (.const c us) (ps ++ fs) :=
    prepMajor_ctor (by rw [hk, hw]) hc
  have h := reduceRec_of (O := O) (m := m) (post := post) hrv hlen
    ((getRecRuleFor_eq_some_iff _ _ _).2 ⟨c, us, by rw [hp, getAppFn_mkAppN_const], hrule⟩)
    (by rw [hp, getAppArgs_mkAppN_const, hnf, length_append']; exact Nat.le_add_left _ _) hls
  rw [h, hp, getAppArgs_mkAppN_const, hnf, fieldsOf_append]

theorem prepMajor_lit {E : Env} {O : Oracles} {rv : RecVal} {m : Expr} {v : Nat}
    (hw : O.whnf (kStep E O rv m) = .lit v) : prepMajor E O rv m = natLitToConstructor v := by
  unfold prepMajor; rw [hw]

/-- (a) on the literal `0`: the `Nat.zero` rule, no fields. -/
theorem reduceRec_lit_zero {E : Env} {O : Oracles} {n : Name} {ls : List Level} {rv : RecVal}
    {pre post : List Expr} {m : Expr} {rule : RecRule}
    (hrv : E.recursor n = some rv) (hlen : pre.length = rv.majorIdx)
    (hk : kStep E O rv m = m) (hw : O.whnf m = .lit 0)
    (hrule : FirstRule rv.rules natZeroN rule) (hnf : rule.nfields = 0)
    (hls : ls.length = rv.lparams.length) :
    reduceRec E O (mkAppN (.const n ls) (pre ++ m :: post)) =
      some (mkAppN (instLParams rv.lparams ls rule.rhs)
        (pre.take (rv.nparams + rv.nmotives + rv.nminors) ++ post)) := by
  have hp : prepMajor E O rv m = .const natZeroN [] := prepMajor_lit (by rw [hk, hw])
  have h := reduceRec_of (O := O) (m := m) (post := post) hrv hlen
    ((getRecRuleFor_eq_some_iff _ _ _).2 ⟨natZeroN, [], by rw [hp]; rfl, hrule⟩)
    (by rw [hnf]; exact Nat.zero_le _) hls
  rw [h, hnf, fieldsOf_zero, List.append_nil]

/-- (a) on the literal `v + 1`: the `Nat.succ` rule, one field, the literal `v`. -/
theorem reduceRec_lit_succ {E : Env} {O : Oracles} {n : Name} {ls : List Level} {rv : RecVal}
    {pre post : List Expr} {m : Expr} {rule : RecRule} {v : Nat}
    (hrv : E.recursor n = some rv) (hlen : pre.length = rv.majorIdx)
    (hk : kStep E O rv m = m) (hw : O.whnf m = .lit (v + 1))
    (hrule : FirstRule rv.rules natSuccN rule) (hnf : rule.nfields = 1)
    (hls : ls.length = rv.lparams.length) :
    reduceRec E O (mkAppN (.const n ls) (pre ++ m :: post)) =
      some (mkAppN (instLParams rv.lparams ls rule.rhs)
        (pre.take (rv.nparams + rv.nmotives + rv.nminors) ++ [.lit v] ++ post)) := by
  have hp : prepMajor E O rv m = mkAppN (.const natSuccN []) ([] ++ [.lit v]) := by
    rw [prepMajor_lit (by rw [hk, hw])]; rfl
  have h := reduceRec_of (O := O) (m := m) (post := post) hrv hlen
    ((getRecRuleFor_eq_some_iff _ _ _).2 ⟨natSuccN, [], by rw [hp, getAppFn_mkAppN_const], hrule⟩)
    (by rw [hp, getAppArgs_mkAppN_const, hnf]; exact Nat.le_refl _) hls
  rw [h, hp, getAppArgs_mkAppN_const, hnf]
  rfl

theorem length_projs (I : Name) (e : Expr) : ∀ k, (projs I e k).length = k
  | 0 => rfl
  | k + 1 => by
      show (projs I e k ++ [Expr.proj I k e]).length = k + 1
      rw [length_append', length_projs I e k]; rfl

/-- (a) under structure eta: the fields are the projections `w.0`, …, `w.(n-1)`. -/
theorem reduceRec_structEta {E : Env} {O : Oracles} {n c : Name} {ls us : List Level}
    {rv : RecVal} {pre post : List Expr} {m : Expr} {rule : RecRule}
    (hrv : E.recursor n = some rv) (hlen : pre.length = rv.majorIdx)
    (hk : kStep E O rv m = m) (hnl : ∀ v, O.whnf m ≠ .lit v)
    (hs : E.nonRecStruct rv.majorInduct = true) (hnc : isConstructorApp E (O.whnf m) = false)
    (hty : getAppFn (O.whnf (O.infer (O.whnf m))) = .const rv.majorInduct us)
    (hprop : O.isProp (O.whnf (O.infer (O.whnf m))) = false)
    (hc : E.firstCtor rv.majorInduct = some c)
    (hrule : FirstRule rv.rules c rule) (hnf : rule.nfields = E.ctorNFields c)
    (hls : ls.length = rv.lparams.length) :
    reduceRec E O (mkAppN (.const n ls) (pre ++ m :: post)) =
      some (mkAppN (instLParams rv.lparams ls rule.rhs)
        (pre.take (rv.nparams + rv.nmotives + rv.nminors) ++
          projs rv.majorInduct (O.whnf m) (E.ctorNFields c) ++ post)) := by
  have hp : prepMajor E O rv m = mkAppN (.const c us)
      ((getAppArgs (O.whnf (O.infer (O.whnf m)))).take (E.ctorNParams c) ++
        projs rv.majorInduct (O.whnf m) (E.ctorNFields c)) := by
    unfold prepMajor
    rw [hk]
    split
    · rename_i v hv; exact absurd hv (hnl v)
    · unfold toCnstrWhenStructure
      rw [hs, hnc]
      simp only [Bool.not_true, Bool.or_false, Bool.false_eq_true, ite_false]
      rw [hty]
      simp only [ite_true, hprop, Bool.false_eq_true, ite_false]
      unfold expandEtaStruct
      simp only [hty, hc]
      rw [mkAppN_append]
  have h := reduceRec_of (O := O) (m := m) (post := post) hrv hlen
    ((getRecRuleFor_eq_some_iff _ _ _).2 ⟨c, us, by rw [hp, getAppFn_mkAppN_const], hrule⟩)
    (by rw [hp, getAppArgs_mkAppN_const, hnf, length_append', length_projs]
        exact Nat.le_add_left _ _) hls
  rw [h, hp, getAppArgs_mkAppN_const, hnf]
  have := fieldsOf_append ((getAppArgs (O.whnf (O.infer (O.whnf m)))).take (E.ctorNParams c))
    (projs rv.majorInduct (O.whnf m) (E.ctorNFields c))
  rw [length_projs] at this
  rw [this]

/-- (a) on the K path: the premise's type is headed by the major inductive, the nullary
constructor built from it is accepted by `is_def_eq`, and the rule has no fields (a K target's
constructor has none): the result applies no field. -/
theorem reduceRec_K {E : Env} {O : Oracles} {n c : Name} {ls us : List Level} {rv : RecVal}
    {pre post : List Expr} {m : Expr} {rule : RecRule}
    (hrv : E.recursor n = some rv) (hlen : pre.length = rv.majorIdx) (hK : rv.k = true)
    (hty : getAppFn (O.whnf (O.infer m)) = .const rv.majorInduct us)
    (hc : E.firstCtor rv.majorInduct = some c)
    (hdef : O.isDefEq (O.whnf (O.infer m)) (O.infer
      (mkAppN (.const c us) ((getAppArgs (O.whnf (O.infer m))).take rv.nparams))) = true)
    (hwc : O.whnf (mkAppN (.const c us) ((getAppArgs (O.whnf (O.infer m))).take rv.nparams)) =
      mkAppN (.const c us) ((getAppArgs (O.whnf (O.infer m))).take rv.nparams))
    (hcc : E.isCtor c = true) (hrule : FirstRule rv.rules c rule) (hnf : rule.nfields = 0)
    (hls : ls.length = rv.lparams.length) :
    reduceRec E O (mkAppN (.const n ls) (pre ++ m :: post)) =
      some (mkAppN (instLParams rv.lparams ls rule.rhs)
        (pre.take (rv.nparams + rv.nmotives + rv.nminors) ++ post)) := by
  have hks : kStep E O rv m =
      mkAppN (.const c us) ((getAppArgs (O.whnf (O.infer m))).take rv.nparams) := by
    unfold kStep toCnstrWhenK
    rw [hK, ite_pos' rfl]
    simp only [hty, ite_true]
    unfold mkNullaryCnstr
    simp only [hty, hc, hdef, ite_true]
  have hp := prepMajor_ctor (E := E) (O := O) (rv := rv) (m := m) (by rw [hks, hwc]) hcc
  have h := reduceRec_of (O := O) (m := m) (post := post) hrv hlen
    ((getRecRuleFor_eq_some_iff _ _ _).2 ⟨c, us, by rw [hp, getAppFn_mkAppN_const], hrule⟩)
    (by rw [hnf]; exact Nat.zero_le _) hls
  rw [h, hnf, fieldsOf_zero, List.append_nil]

/-! ## (b) When it fires -/

theorem kStep_spec (E : Env) (O : Oracles) (rv : RecVal) (m : Expr) :
    KConv E O rv m (kStep E O rv m) := by
  unfold kStep
  cases hk : rv.k
  · exact Or.inl rfl
  · show KConv E O rv m (toCnstrWhenK E O rv m)
    unfold toCnstrWhenK
    generalize hT : O.whnf (O.infer m) = T
    cases hf : getAppFn T with
    | const I us =>
      dsimp only
      by_cases hI : I = rv.majorInduct
      · subst hI
        rw [ite_pos' rfl]
        unfold mkNullaryCnstr
        rw [hf]
        dsimp only
        cases hc : E.firstCtor rv.majorInduct with
        | none => exact Or.inl rfl
        | some c =>
          dsimp only
          by_cases hd : O.isDefEq T (O.infer (mkAppN (.const c us) ((getAppArgs T).take rv.nparams))) = true
          · rw [ite_pos' hd]
            subst hT
            exact Or.inr ⟨hk, us, c, hf, hc, rfl, hd⟩
          · rw [ite_neg' hd]; exact Or.inl rfl
      · rw [ite_neg' hI]; exact Or.inl rfl
    | bvar _ | fvar _ | sort _ | app _ _ | lam _ _ | pi _ _ | letE _ _ _ | lit _ | mdata _
    | proj _ _ _ => exact Or.inl rfl

/-- The converted major is the `whnf` of the K-converted premise, the constructor form of a
literal, or the structure-eta expansion under its conditions. -/
theorem prepMajor_cases (E : Env) (O : Oracles) (rv : RecVal) (m : Expr) :
    ((∀ v, O.whnf (kStep E O rv m) ≠ .lit v) ∧ prepMajor E O rv m = O.whnf (kStep E O rv m)) ∨
    (∃ v, O.whnf (kStep E O rv m) = .lit v ∧ prepMajor E O rv m = natLitToConstructor v) ∨
    ((∀ v, O.whnf (kStep E O rv m) ≠ .lit v) ∧
      StructEta E O rv.majorInduct (O.whnf (kStep E O rv m)) (prepMajor E O rv m)) := by
  unfold prepMajor
  split
  · rename_i v hv
    exact Or.inr (Or.inl ⟨v, hv, rfl⟩)
  · rename_i w hnl
    unfold toCnstrWhenStructure
    split
    · exact Or.inl ⟨hnl, rfl⟩
    · rename_i hcond
      simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false] at hcond
      split
      · rename_i n us hn
        split
        · rename_i hnI
          subst hnI
          split
          · exact Or.inl ⟨hnl, rfl⟩
          · rename_i hp
            exact Or.inr (Or.inr ⟨hnl, hcond.1, by simpa using hcond.2, ⟨us, hn⟩,
              by simpa using hp, rfl⟩)
        · exact Or.inl ⟨hnl, rfl⟩
      · exact Or.inl ⟨hnl, rfl⟩

/-- (b) It fires only when the converted major premise is headed by the constructor of one of the
recursor's rules, and that major is the `whnf` of the (possibly K-converted) premise, the
constructor form of a `Nat` literal, or the structure-eta expansion under its conditions. -/
theorem reduceRec_fires {E : Env} {O : Oracles} {e r : Expr} (h : reduceRec E O e = some r) :
    ∃ n ls rv pre m post rule us,
      getAppFn e = .const n ls ∧ E.recursor n = some rv ∧
      getAppArgs e = pre ++ m :: post ∧ pre.length = rv.majorIdx ∧
      rule ∈ rv.rules ∧ getAppFn (prepMajor E O rv m) = .const rule.cnstr us ∧
      KConv E O rv m (kStep E O rv m) ∧
      (((∀ v, O.whnf (kStep E O rv m) ≠ .lit v) ∧ prepMajor E O rv m = O.whnf (kStep E O rv m)) ∨
       (∃ v, O.whnf (kStep E O rv m) = .lit v ∧ prepMajor E O rv m = natLitToConstructor v) ∨
       ((∀ v, O.whnf (kStep E O rv m) ≠ .lit v) ∧
         StructEta E O rv.majorInduct (O.whnf (kStep E O rv m)) (prepMajor E O rv m))) := by
  obtain ⟨n, ls, rv, pre, m, post, rule, hfn, hrv, hargs, hlen, hrule, _, _, _⟩ :=
    (reduceRec_eq_some_iff E O e r).1 h
  obtain ⟨c, us, hc, hf⟩ := (getRecRuleFor_eq_some_iff _ _ _).1 hrule
  refine ⟨n, ls, rv, pre, m, post, rule, us, hfn, hrv, hargs, hlen, hf.mem, ?_,
    kStep_spec E O rv m, prepMajor_cases E O rv m⟩
  rw [hc, hf.cnstr_eq]

/-- The constructor form of a literal is `Nat.zero` or `Nat.succ` applied to the predecessor. -/
theorem natLitToConstructor_cases (v : Nat) :
    (v = 0 ∧ natLitToConstructor v = .const natZeroN []) ∨
    (∃ p, v = p + 1 ∧ natLitToConstructor v = .app (.const natSuccN []) (.lit p)) := by
  cases v with
  | zero => exact Or.inl ⟨rfl, rfl⟩
  | succ p => exact Or.inr ⟨p, rfl, rfl⟩

/-! ## (c) The K path is gated by `kTarget` -/

/-- The K step changes the premise only when `is_k()` holds. -/
theorem kStep_ne {E : Env} {O : Oracles} {rv : RecVal} {m : Expr} (h : kStep E O rv m ≠ m) :
    rv.k = true := by
  cases hk : rv.k
  · exact absurd (kStep_of_k_false m hk) h
  · rfl

/-- (c) `declare_recursors` stores `m_K_target` as the recursor's `k` flag (inductive.cpp 817), and
`init_K_target` is `kTarget` (TB-K-INDELIM). So if the K step changed the premise, the inductive
is a single predicate with one constructor and no fields. -/
theorem kStep_gate {E : Env} {O : Oracles} {rv : RecVal} {m : Expr} (s : Shape)
    (hk : rv.k = kTarget s) (h : kStep E O rv m ≠ m) : KTarget s :=
  (kTarget_iff s).1 (hk ▸ kStep_ne h)

/-! ## Non-degeneracy: wrong mirrors, refuted on concrete recursors -/

/-- `inductive_reduce_rec` with its four arithmetic choices as parameters: the major index, the
rule lookup, the field selection and the extra arguments. `reduceRec` is the instance the C++
makes (`reduceRecG_eq`). -/
def reduceRecG (idx : RecVal → Nat) (ruleFor : RecVal → Expr → Option RecRule)
    (fields : RecVal → RecRule → List Expr → List Expr)
    (extras : RecVal → List Expr → Expr → Expr) (E : Env) (O : Oracles) (e : Expr) : Option Expr :=
  match getAppFn e with
  | .const n ls =>
    match E.recursor n with
    | none => none
    | some rv =>
      match nth? (getAppArgs e) (idx rv) with
      | none => none
      | some m =>
        match ruleFor rv (prepMajor E O rv m) with
        | none => none
        | some rule =>
          if (getAppArgs (prepMajor E O rv m)).length < rule.nfields then none
          else if ls.length = rv.lparams.length then
            some (extras rv (getAppArgs e)
              (mkAppN (mkAppN (instLParams rv.lparams ls rule.rhs)
                  ((getAppArgs e).take (rv.nparams + rv.nmotives + rv.nminors)))
                (fields rv rule (getAppArgs (prepMajor E O rv m)))))
          else none
  | _ => none

theorem reduceRecG_eq (E : Env) (O : Oracles) (e : Expr) :
    reduceRecG RecVal.majorIdx getRecRuleFor (fun _ r ms => fieldsOf r.nfields ms) appendExtras
      E O e = reduceRec E O e := rfl

/-- Wrong: the fields read right after the recursor's parameters, which the comment at
inductive.h 109-111 warns against (nested auxiliary recursors). -/
def reduceRecRecParams : Env → Oracles → Expr → Option Expr :=
  reduceRecG RecVal.majorIdx getRecRuleFor (fun rv r ms => (ms.drop rv.nparams).take r.nfields)
    appendExtras

/-- Wrong by one: the extra arguments start at the major premise. -/
def reduceRecExtrasOff : Env → Oracles → Expr → Option Expr :=
  reduceRecG RecVal.majorIdx getRecRuleFor (fun _ r ms => fieldsOf r.nfields ms)
    (fun rv args r => if rv.majorIdx < args.length then mkAppN r (args.drop rv.majorIdx) else r)

/-- Wrong rule: the first rule, whatever the constructor. -/
def reduceRecFirstRule : Env → Oracles → Expr → Option Expr :=
  reduceRecG RecVal.majorIdx (fun rv _ => rv.rules.head?) (fun _ r ms => fieldsOf r.nfields ms)
    appendExtras

/-- Wrong major index: the indices left out. -/
def reduceRecNoIndices : Env → Oracles → Expr → Option Expr :=
  reduceRecG (fun rv => rv.nparams + rv.nmotives + rv.nminors) getRecRuleFor
    (fun _ r ms => fieldsOf r.nfields ms) appendExtras

/-- `Nat.rec.{u}`: one motive, two minor premises, rules for `Nat.zero` (no field) and
`Nat.succ` (one). The right-hand sides are markers carrying the level parameter. -/
def exNatRec : RecVal where
  lparams := [0]
  nparams := 0
  nindices := 0
  nmotives := 1
  nminors := 2
  rules := [⟨natZeroN, 0, .const ["rhsZ"] [.param 0]⟩, ⟨natSuccN, 1, .const ["rhsS"] [.param 0]⟩]
  k := false
  majorInduct := ["Nat"]

/-- A nested auxiliary recursor `T.rec_1` (for `inductive T | node : List T → T`): no
parameters, two motives, three minors, and rules for `List.nil` and `List.cons`, whose
constructor applications carry `List`'s parameter. -/
def exAuxRec : RecVal where
  lparams := []
  nparams := 0
  nindices := 0
  nmotives := 2
  nminors := 3
  rules := [⟨["List", "nil"], 0, .const ["rhsNil"] []⟩, ⟨["List", "cons"], 2, .const ["rhsCons"] []⟩]
  k := false
  majorInduct := ["List"]

/-- `Vec.rec`: one parameter, one index, one motive, two minors. -/
def exVecRec : RecVal where
  lparams := []
  nparams := 1
  nindices := 1
  nmotives := 1
  nminors := 2
  rules := [⟨["Vec", "nil"], 0, .const ["rhsVNil"] []⟩, ⟨["Vec", "cons"], 3, .const ["rhsVCons"] []⟩]
  k := false
  majorInduct := ["Vec"]

def exEnv : Env where
  recursor n :=
    if n = ["Nat", "rec"] then some exNatRec
    else if n = ["T", "rec_1"] then some exAuxRec
    else if n = ["Vec", "rec"] then some exVecRec
    else none
  isCtor n := decide (n = natZeroN) || decide (n = natSuccN) || decide (n = ["List", "nil"]) ||
    decide (n = ["List", "cons"]) || decide (n = ["Vec", "nil"]) || decide (n = ["Vec", "cons"])
  firstCtor _ := none
  ctorNParams _ := 0
  ctorNFields _ := 0
  nonRecStruct _ := false

/-- `whnf` is the identity; no K, no structure. -/
def exOracles : Oracles where
  whnf e := e
  infer _ := .sort .zero
  isDefEq _ _ := false
  isProp _ := false

/-- `Nat.rec.{1} motive z s (Nat.succ n) x`. -/
def exNatApp : Expr :=
  mkAppN (.const ["Nat", "rec"] [.succ .zero])
    [.fvar 0, .fvar 1, .fvar 2, .app (.const natSuccN []) (.fvar 3), .fvar 4]

/-- `T.rec_1 m₀ m₁ n₀ n₁ n₂ (List.cons T a l)`. -/
def exAuxApp : Expr :=
  mkAppN (.const ["T", "rec_1"] [])
    [.fvar 0, .fvar 1, .fvar 2, .fvar 3, .fvar 4,
      mkAppN (.const ["List", "cons"] [.zero]) [.const ["T"] [], .fvar 7, .fvar 8]]

/-- `Vec.rec α motive nil cons (n + 1) (Vec.cons α n a v)`. -/
def exVecApp : Expr :=
  mkAppN (.const ["Vec", "rec"] [])
    [.fvar 0, .fvar 1, .fvar 2, .fvar 3, .fvar 4,
      mkAppN (.const ["Vec", "cons"] []) [.fvar 0, .fvar 5, .fvar 6, .fvar 7]]

/-- The mirror on the three examples: the succ rule at level 1 on the field `n` and the extra
`x`; the cons rule on `a` and `l`, not on `List`'s parameter; the cons rule on `n`, `a`, `v`. -/
theorem examples :
    reduceRec exEnv exOracles exNatApp =
      some (mkAppN (.const ["rhsS"] [.succ .zero]) [.fvar 0, .fvar 1, .fvar 2, .fvar 3, .fvar 4]) ∧
    reduceRec exEnv exOracles exAuxApp =
      some (mkAppN (.const ["rhsCons"] [])
        [.fvar 0, .fvar 1, .fvar 2, .fvar 3, .fvar 4, .fvar 7, .fvar 8]) ∧
    reduceRec exEnv exOracles exVecApp =
      some (mkAppN (.const ["rhsVCons"] [])
        [.fvar 0, .fvar 1, .fvar 2, .fvar 3, .fvar 5, .fvar 6, .fvar 7]) := by
  decide

theorem recParams_refuted :
    reduceRecRecParams exEnv exOracles exAuxApp ≠ reduceRec exEnv exOracles exAuxApp := by
  decide

theorem extrasOff_refuted :
    reduceRecExtrasOff exEnv exOracles exNatApp ≠ reduceRec exEnv exOracles exNatApp := by
  decide

theorem firstRule_refuted :
    reduceRecFirstRule exEnv exOracles exNatApp ≠ reduceRec exEnv exOracles exNatApp := by
  decide

theorem noIndices_refuted :
    reduceRecNoIndices exEnv exOracles exVecApp ≠ reduceRec exEnv exOracles exVecApp := by
  decide

/-! ## The `has_param_univ` shortcut -/

theorem map_instantiateK_of_noParam (ps : List Nat) (ls : List Level) :
    ∀ us : List Level, us.any hasParam = false → us.map (instantiateK ps ls) = us
  | [], _ => rfl
  | u :: us, h => by
      simp only [List.any_cons, Bool.or_eq_false_iff] at h
      show instantiateK ps ls u :: us.map (instantiateK ps ls) = u :: us
      rw [map_instantiateK_of_noParam ps ls us h.2]
      unfold instantiateK
      rw [instT_of_hasParam_false ps ls u h.1]
      rfl

/-- `instantiate_lparams` returns a term without universe parameters unchanged, so its early
exits are identities. -/
theorem instLParams_of_noParam (ps : List Nat) (ls : List Level) :
    ∀ e, hasParamUniv e = false → instLParams ps ls e = e
  | .sort l, h => by
      show Expr.sort (instantiateK ps ls l) = _
      unfold instantiateK; rw [instT_of_hasParam_false ps ls l h]; rfl
  | .const n us, h => by
      show Expr.const n (us.map (instantiateK ps ls)) = _
      rw [map_instantiateK_of_noParam ps ls us h]
  | .app f a, h | .lam f a, h | .pi f a, h => by
      simp only [hasParamUniv, Bool.or_eq_false_iff] at h
      simp only [instLParams, instLParams_of_noParam ps ls f h.1, instLParams_of_noParam ps ls a h.2]
  | .letE t v b, h => by
      simp only [hasParamUniv, Bool.or_eq_false_iff] at h
      simp only [instLParams, instLParams_of_noParam ps ls t h.1.1,
        instLParams_of_noParam ps ls v h.1.2, instLParams_of_noParam ps ls b h.2]
  | .mdata e, h | .proj _ _ e, h => by
      simp only [hasParamUniv] at h
      simp only [instLParams, instLParams_of_noParam ps ls e h]
  | .bvar _, _ | .fvar _, _ | .lit _, _ => rfl

end Formalization.Kernel.RecReduce
