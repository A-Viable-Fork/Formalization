/-
Challenge for Formalization/Kernel/RecReduce.lean (draft node for recursor reduction,
`inductive_reduce_rec` of inductive.h at 470d5ce, a child of TB-K-INDUCTIVE).

Written from the solution's source and kept identical to it in every definition: the
environment and oracle interfaces (`RecRule`, `RecVal`, `Env`, `Oracles`), `instLParams`,
`hasParamUniv`, `nth?`, `findRule`, `getRecRuleFor`, `isConstructorApp`, `mkNullaryCnstr`,
`toCnstrWhenK`, `kStep`, `projs`, `expandEtaStruct`, `toCnstrWhenStructure`, `prepMajor`,
`fieldsOf`, `appendExtras`, `reduceRec`, the specifications `FirstRule`, `KConv` and `StructEta`,
the parameterized `reduceRecG` with its four wrong instances, and the examples of the
non-degeneracy theorems. Every definition is compared in full by comparator, none is a hole, and
none derives an instance. The statements are the solution's, with `sorry` proofs. The solution's
auxiliary list lemmas are not restated.

The claims: when it fires, the result is the rule's right-hand side, universe-instantiated,
applied to the parameters, motives and minors, the last `nfields` arguments of the converted
major and the arguments after the major (`reduceRec_eq_some_iff`, with the constructor, literal,
structure-eta and K instances); it fires only on a major headed by a rule's constructor reached
through `whnf`, a literal or structure eta (`reduceRec_fires`); the K step runs only on a
`kTarget` inductive (`kStep_gate`); four wrong mirrors are refuted.
-/

import Challenges.Kernel.Expr

import Challenges.Kernel.LevelInst

import Challenges.Kernel.InductiveElim

import Challenges.Kernel.NatLit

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

theorem nth?_eq_some_iff {α : Type} : ∀ (l : List α) (i : Nat) (a : α),
    nth? l i = some a ↔ ∃ pre post, l = pre ++ a :: post ∧ pre.length = i := by
  sorry

/-- The fields of a constructor application `c ps fs`, with `nfields = |fs|`, are `fs`: the
arithmetic `nparams = size - nfields` has no off-by-one, whatever the number of parameters. -/
theorem fieldsOf_append (ps fs : List Expr) : fieldsOf fs.length (ps ++ fs) = fs := by
  sorry

theorem fieldsOf_zero (margs : List Expr) : fieldsOf 0 margs = [] := by
  sorry

theorem findRule_eq_some_iff (n : Name) : ∀ (rs : List RecRule) (r : RecRule),
    findRule n rs = some r ↔ FirstRule rs n r := by
  sorry

/-- `get_rec_rule_for` finds the first rule for the major's head constructor, and nothing else. -/
theorem getRecRuleFor_eq_some_iff (rv : RecVal) (M : Expr) (r : RecRule) :
    getRecRuleFor rv M = some r ↔ ∃ c us, getAppFn M = .const c us ∧ FirstRule rv.rules c r := by
  sorry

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
  sorry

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
          fieldsOf rule.nfields (getAppArgs (prepMajor E O rv m)) ++ post)) := by
  sorry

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
  sorry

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
  sorry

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
  sorry

theorem length_projs (I : Name) (e : Expr) : ∀ k, (projs I e k).length = k := by
  sorry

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
  sorry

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
  sorry

/-! ## (b) When it fires -/

theorem kStep_spec (E : Env) (O : Oracles) (rv : RecVal) (m : Expr) :
    KConv E O rv m (kStep E O rv m) := by
  sorry

/-- The converted major is the `whnf` of the K-converted premise, the constructor form of a
literal, or the structure-eta expansion under its conditions. -/
theorem prepMajor_cases (E : Env) (O : Oracles) (rv : RecVal) (m : Expr) :
    ((∀ v, O.whnf (kStep E O rv m) ≠ .lit v) ∧ prepMajor E O rv m = O.whnf (kStep E O rv m)) ∨
    (∃ v, O.whnf (kStep E O rv m) = .lit v ∧ prepMajor E O rv m = natLitToConstructor v) ∨
    ((∀ v, O.whnf (kStep E O rv m) ≠ .lit v) ∧
      StructEta E O rv.majorInduct (O.whnf (kStep E O rv m)) (prepMajor E O rv m)) := by
  sorry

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
  sorry

/-- The constructor form of a literal is `Nat.zero` or `Nat.succ` applied to the predecessor. -/
theorem natLitToConstructor_cases (v : Nat) :
    (v = 0 ∧ natLitToConstructor v = .const natZeroN []) ∨
    (∃ p, v = p + 1 ∧ natLitToConstructor v = .app (.const natSuccN []) (.lit p)) := by
  sorry

/-! ## (c) The K path is gated by `kTarget` -/

/-- The K step changes the premise only when `is_k()` holds. -/
theorem kStep_ne {E : Env} {O : Oracles} {rv : RecVal} {m : Expr} (h : kStep E O rv m ≠ m) :
    rv.k = true := by
  sorry

/-- (c) `declare_recursors` stores `m_K_target` as the recursor's `k` flag (inductive.cpp 817), and
`init_K_target` is `kTarget` (TB-K-INDELIM). So if the K step changed the premise, the inductive
is a single predicate with one constructor and no fields. -/
theorem kStep_gate {E : Env} {O : Oracles} {rv : RecVal} {m : Expr} (s : Shape)
    (hk : rv.k = kTarget s) (h : kStep E O rv m ≠ m) : KTarget s := by
  sorry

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
      E O e = reduceRec E O e := by
  sorry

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
  sorry

theorem recParams_refuted :
    reduceRecRecParams exEnv exOracles exAuxApp ≠ reduceRec exEnv exOracles exAuxApp := by
  sorry

theorem extrasOff_refuted :
    reduceRecExtrasOff exEnv exOracles exNatApp ≠ reduceRec exEnv exOracles exNatApp := by
  sorry

theorem firstRule_refuted :
    reduceRecFirstRule exEnv exOracles exNatApp ≠ reduceRec exEnv exOracles exNatApp := by
  sorry

theorem noIndices_refuted :
    reduceRecNoIndices exEnv exOracles exVecApp ≠ reduceRec exEnv exOracles exVecApp := by
  sorry

/-! ## The `has_param_univ` shortcut -/

/-- `instantiate_lparams` returns a term without universe parameters unchanged, so its early
exits are identities. -/
theorem instLParams_of_noParam (ps : List Nat) (ls : List Level) :
    ∀ e, hasParamUniv e = false → instLParams ps ls e = e := by
  sorry

end Formalization.Kernel.RecReduce
