/-
Challenge for Formalization/Kernel/Whnf.lean (draft node for weak head normalization: `whnf_core`,
`whnf`, delta unfolding and quotient reduction of type_checker.cpp and quot.h at 470d5ce, a child
of TB-K-DEFEQ).

Written from the solution's source and kept identical to it in every definition: the environment
interface (`Hints`, `Kind`, `ConstInfo`, `Cfg`), delta (`isDelta`, `instantiateValue`,
`unfoldCore`, `unfoldDefinition`), projections (`toProjIdx`, `reduceProjCore`, `projWhnf`,
`reduceProj`), quotients (`quotPos`, `appArg`, `isQuotMk`, `quotReduceG`, `quotReduce`), the
option-monad `inductive_reduce_rec` and `reduce_nat` (`ora`, `toCnstrWhenKM`, `kStepM`,
`toCnstrWhenStructureM`, `afterWhnfM`, `prepMajorM`, `reduceRecM`, `reduceNatM`, `total`), the
fuel-indexed family (`Fns`, `recWhnf`, `quotStep`, `reduceRecursor`, `peel`, `beta`, `isLam`,
`coreApp`, `coreStep`, `loopStep`, `whnfStep`, `step`, `bot`, `fns`, `whnfCore`, `whnf`), the
specifications (`Ext`, `Fns.Le`, `lams`, `Rule`, `Step`, `Steps`, `CoreNF`, `NatShape`, `WhnfNF`,
`BoolCtors`), the caches (`usesCache`, `cachedCore`, `FullCache`, `unfoldCoreCached`), the wrong
mirrors (`reduceProjCoreNoParams`, `Kind.hasValueOpaque`, `Kind.valueOpaque?`,
`unfoldCoreOpaque`, `quotPosWrong`) and the examples' environment. Every definition is compared in
full by comparator, none is a hole, and none derives an instance. The statements are the
solution's, with `sorry` proofs. The solution's auxiliary lemmas are not restated.

The claims: each `whnf_core` rule gives exactly its documented result and every answer is reached
by the rules (`core_steps`); delta unfolds exactly definitions and theorems with matching level
counts, at the constant's levels, never opaque constants or axioms; answers of `whnf_core` and
`whnf` admit no further rule (`core_normal`, `whnf_nf`); quotient reduction fires only on
`Quot.lift` and `Quot.ind` at premise positions 5 and 4 over `Quot.mk` with three arguments; three
wrong mirrors are refuted.
-/
import Challenges.Kernel.Expr
import Challenges.Kernel.LevelInst
import Challenges.Kernel.NatLit
import Challenges.Kernel.RecReduce
import Challenges.Kernel.DeBruijn

namespace Formalization.Kernel.Whnf

open Formalization.Kernel.Level (Level)
open Formalization.Kernel.Expr (Expr Name)
open Formalization.Kernel.Expr.Expr (getAppFn getAppArgs mkAppN)
open Formalization.Kernel.LevelInst (hasParam instantiateK instT)
open Formalization.Kernel.NatLit (Gmp Out reduceNat litExt isConstNamed natOps natSuccN boolExpr
  natLitToConstructor uintMax)
open Formalization.Kernel.RecReduce (RecVal RecRule Env Oracles reduceRec instLParams hasParamUniv
  nth? getRecRuleFor isConstructorApp mkNullaryCnstr toCnstrWhenK kStep expandEtaStruct
  toCnstrWhenStructure prepMajor fieldsOf appendExtras)

/-! ## The environment -/

/-- `reducibility_hints`. -/
inductive Hints where
  | opaque
  | abbrev
  | regular (h : Nat)

/-- The kinds of `constant_info`, with the data `whnf` reads. -/
inductive Kind where
  | defn (value : Expr) (hints : Hints)
  | thm (value : Expr)
  | opaq (value : Expr)
  | axiom
  | induct
  | ctor (induct : Name) (nparams : Nat)
  | recursor
  | quot

/-- `constant_info`: universe parameters and kind. -/
structure ConstInfo where
  lparams : List Nat
  kind : Kind

/-- `constant_info::has_value()` (declaration.h 466-468, `allow_opaque = false`). -/
def Kind.hasValue : Kind → Bool
  | .defn _ _ => true
  | .thm _ => true
  | _ => false

/-- `constant_info::get_value()`: the value of a definition or theorem. -/
def Kind.value? : Kind → Option Expr
  | .defn v _ => some v
  | .thm v => some v
  | _ => none

/-- Everything `whnf` reads and does not compute itself. -/
structure Cfg where
  /-- `env().find(n)`. -/
  find : Name → Option ConstInfo
  /-- What `inductive_reduce_rec` reads from the environment (RecReduce.lean). -/
  E : Env
  /-- `env().is_quot_initialized()`. -/
  quotInit : Bool
  /-- The value of a `let` free variable in the local context (`is_let_fvar`, `whnf_fvar`). -/
  letVal : Nat → Option Expr
  /-- `infer_type`. -/
  infer : Expr → Expr
  /-- `is_def_eq`. -/
  isDefEq : Expr → Expr → Bool
  /-- `is_prop`. -/
  isProp : Expr → Bool
  /-- The word size, GMP model, bytes per word and size limit of NatLit.lean. -/
  k : Nat
  G : Gmp
  wb : Nat
  M : Nat

/-! ## Delta -/

/-- `is_delta(e)`: the head is a constant with a value whose level count matches. -/
def isDelta (C : Cfg) (e : Expr) : Option ConstInfo :=
  match getAppFn e with
  | .const n ls =>
    match C.find n with
    | some ci => if ci.kind.hasValue && ls.length == ci.lparams.length then some ci else none
    | none => none
  | _ => none

/-- `instantiate_value_lparams(info, ls)` (instantiate.cpp 256-264), past its two panics, which
`is_delta` makes unreachable: the value itself when there are no levels or the value mentions no
universe parameter, else `instantiate_lparams`. -/
def instantiateValue (ci : ConstInfo) (ls : List Level) : Expr :=
  match ci.kind.value? with
  | some v => if ls.isEmpty || !hasParamUniv v then v else instLParams ci.lparams ls v
  | none => .const [] []

/-- `unfold_definition_core(e)`: a constant passing `is_delta`, replaced by its instantiated
value. -/
def unfoldCore (C : Cfg) (e : Expr) : Option Expr :=
  match e with
  | .const _ ls =>
    match isDelta C e with
    | some ci => some (instantiateValue ci ls)
    | none => none
  | _ => none

/-- `unfold_definition(e)`: the head unfolded, the arguments re-applied. -/
def unfoldDefinition (C : Cfg) (e : Expr) : Option Expr :=
  match e with
  | .app _ _ => (unfoldCore C (getAppFn e)).map (fun f => mkAppN f (getAppArgs e))
  | _ => unfoldCore C e

/-! ## Projections -/

/-- `to_proj_idx`: a small `nat` fitting in `unsigned`. -/
def toProjIdx (i : Nat) : Bool := decide (i ≤ uintMax)

/-- `reduce_proj_core(c, sname, idx)` on the reduced structure `c`. `none` is the exception of
`env().get` on an unknown name; `some none` is `none_expr()`. -/
def reduceProjCore (C : Cfg) (c : Expr) (s : Name) (i : Nat) : Option (Option Expr) :=
  match getAppFn c with
  | .const n _ =>
    match C.find n with
    | none => none
    | some ci =>
      match ci.kind with
      | .ctor I np => if I = s then some (nth? (getAppArgs c) (np + i)) else some none
      | _ => some none
  | _ => some none

/-! ## Quotients -/

def quotLiftN : Name := ["Quot", "lift"]
def quotIndN : Name := ["Quot", "ind"]
def quotMkN : Name := ["Quot", "mk"]

/-- `mk_pos` and `arg_pos` of `quot_reduce_rec`. -/
def quotPos (n : Name) : Option (Nat × Nat) :=
  if n = quotLiftN then some (5, 3) else if n = quotIndN then some (4, 3) else none

/-- `app_arg`. -/
def appArg : Expr → Expr
  | .app _ a => a
  | e => e

/-- `is_constant(get_app_fn(mk)) && const_name == Quot.mk && get_app_num_args(mk) == 3`. -/
def isQuotMk (mk : Expr) : Bool :=
  match getAppFn mk with
  | .const n _ => decide (n = quotMkN) && (getAppArgs mk).length == 3
  | _ => false

/-- `quot_reduce_rec(e, whnf)` (quot.h 39-68), with the table of positions as a parameter. -/
def quotReduceG (pos : Name → Option (Nat × Nat)) (W : Expr → Option Expr) (e : Expr) :
    Option (Option Expr) :=
  match getAppFn e with
  | .const n _ =>
    match pos n with
    | none => some none
    | some (mkPos, argPos) =>
      match nth? (getAppArgs e) mkPos with
      | none => some none
      | some a =>
        match W a with
        | none => none
        | some mk =>
          if isQuotMk mk then
            match nth? (getAppArgs e) argPos with
            | some f => some (some (mkAppN (.app f (appArg mk)) ((getAppArgs e).drop (mkPos + 1))))
            | none => some none
          else some none
  | _ => some none

/-- `quot_reduce_rec(e, whnf)`. -/
def quotReduce (W : Expr → Option Expr) (e : Expr) : Option (Option Expr) := quotReduceG quotPos W e

/-! ## `inductive_reduce_rec` in the option monad -/

/-- The oracles `inductive_reduce_rec` receives, with a `whnf` that cannot abort. -/
def ora (C : Cfg) (w : Expr → Expr) : Oracles := ⟨w, C.infer, C.isDefEq, C.isProp⟩

/-- `to_cnstr_when_K`, its `whnf` in the option monad. -/
def toCnstrWhenKM (C : Cfg) (W : Expr → Option Expr) (rv : RecVal) (e : Expr) : Option Expr :=
  match W (C.infer e) with
  | none => none
  | some T =>
    some (match getAppFn T with
      | .const I _ =>
        if I = rv.majorInduct then
          match mkNullaryCnstr C.E T rv.nparams with
          | some c => if C.isDefEq T (C.infer c) then c else e
          | none => e
        else e
      | _ => e)

def kStepM (C : Cfg) (W : Expr → Option Expr) (rv : RecVal) (m : Expr) : Option Expr :=
  if rv.k then toCnstrWhenKM C W rv m else some m

/-- `to_cnstr_when_structure`, its `whnf` in the option monad. -/
def toCnstrWhenStructureM (C : Cfg) (W : Expr → Option Expr) (I : Name) (e : Expr) :
    Option Expr :=
  if !C.E.nonRecStruct I || isConstructorApp C.E e then some e
  else
    match W (C.infer e) with
    | none => none
    | some T =>
      some (match getAppFn T with
        | .const n _ => if n = I then (if C.isProp T then e else expandEtaStruct C.E T e) else e
        | _ => e)

/-- The conversions after `whnf` of the major premise: a literal to its constructor form, anything
else through `to_cnstr_when_structure`. -/
def afterWhnfM (C : Cfg) (W : Expr → Option Expr) (rv : RecVal) (w : Expr) : Option Expr :=
  match w with
  | .lit v => some (natLitToConstructor v)
  | _ => toCnstrWhenStructureM C W rv.majorInduct w

def prepMajorM (C : Cfg) (W : Expr → Option Expr) (rv : RecVal) (m : Expr) : Option Expr :=
  match kStepM C W rv m with
  | none => none
  | some m₁ =>
    match W m₁ with
    | none => none
    | some w => afterWhnfM C W rv w

/-- `inductive_reduce_rec` with an abortable `whnf`. -/
def reduceRecM (C : Cfg) (W : Expr → Option Expr) (e : Expr) : Option (Option Expr) :=
  match getAppFn e with
  | .const n ls =>
    match C.E.recursor n with
    | none => some none
    | some rv =>
      match nth? (getAppArgs e) rv.majorIdx with
      | none => some none
      | some m =>
        match prepMajorM C W rv m with
        | none => none
        | some M =>
          match getRecRuleFor rv M with
          | none => some none
          | some rule =>
            if (getAppArgs M).length < rule.nfields then some none
            else if ls.length = rv.lparams.length then
              some (some (appendExtras rv (getAppArgs e)
                (mkAppN (mkAppN (instLParams rv.lparams ls rule.rhs)
                    ((getAppArgs e).take (rv.nparams + rv.nmotives + rv.nminors)))
                  (fieldsOf rule.nfields (getAppArgs M)))))
            else some none
  | _ => some none

/-- `expr ==` on terms, written out (structural; binder names are not in the mirror). -/
def eqE : Expr → Expr → Bool
  | .bvar i, .bvar j => i == j
  | .fvar i, .fvar j => i == j
  | .sort l, .sort l' => l == l'
  | .const n ls, .const n' ls' => n == n' && ls == ls'
  | .app f a, .app f' a' => eqE f f' && eqE a a'
  | .lam t b, .lam t' b' => eqE t t' && eqE b b'
  | .pi t b, .pi t' b' => eqE t t' && eqE b b'
  | .letE t v b, .letE t' v' b' => eqE t t' && eqE v v' && eqE b b'
  | .lit n, .lit m => n == m
  | .mdata e, .mdata e' => eqE e e'
  | .proj s i e, .proj s' i' e' => s == s' && i == i' && eqE e e'
  | _, _ => false

/-! ## `reduce_nat` in the option monad -/

/-- `reduce_nat(e)` with an abortable `whnf`: the first argument through `whnf`, the second only
if the first is a literal, as `reduce_bin_nat_op`, `reduce_pow`, `reduce_shiftLeft` and
`reduce_bin_nat_pred` do. -/
def reduceNatM (C : Cfg) (W : Expr → Option Expr) : Expr → Option Out
  | .app (.app (.app _ _) _) _ => some .none
  | .app (.app g a) b =>
    match natOps.any (fun n => isConstNamed g n) with
    | true =>
      match W a with
      | none => none
      | some wa =>
        match litExt wa with
        | none => some .none
        | some _ =>
          match W b with
          | none => none
          | some wb' =>
            some (reduceNat C.k C.G C.wb C.M (fun x => if eqE x a then wa else wb') (.app (.app g a) b))
    | false => some .none
  | .app f a =>
    match isConstNamed f natSuccN with
    | true =>
      match W a with
      | none => none
      | some wa => some (reduceNat C.k C.G C.wb C.M (fun _ => wa) (.app f a))
    | false => some .none
  | _ => some .none

/-! ## `whnf_core`, `whnf` and the loop -/

/-- One level of the mutually recursive family: `core cr cp` is `whnf_core(·, cr, cp)`, `whnf`
is `whnf`, `loop` is the `while` loop of `whnf` from a given term. -/
structure Fns where
  core : Bool → Bool → Expr → Option Expr
  whnf : Expr → Option Expr
  loop : Expr → Option Expr

/-- The structure of a projection, reduced: `whnf_core` when `cheap_proj`, `whnf` otherwise. -/
def projWhnf (F : Fns) (cr cp : Bool) (c : Expr) : Option Expr :=
  match cp with
  | true => F.core cr cp c
  | false => F.whnf c

/-- `reduce_proj(e, cheap_rec, cheap_proj)`. -/
def reduceProj (C : Cfg) (F : Fns) (cr cp : Bool) (s : Name) (i : Nat) (c : Expr) :
    Option (Option Expr) :=
  match toProjIdx i with
  | true =>
    match projWhnf F cr cp c with
    | none => none
    | some c' => reduceProjCore C c' s i
  | false => some none

/-- The `whnf` `reduce_recursor` hands to `inductive_reduce_rec`: `whnf_core` when `cheap_rec`. -/
def recWhnf (F : Fns) (cr cp : Bool) : Expr → Option Expr :=
  match cr with
  | true => F.core cr cp
  | false => F.whnf

/-- `quot_reduce_rec`, consulted only when the environment has `Quot`. -/
def quotStep (C : Cfg) (F : Fns) (e : Expr) : Option (Option Expr) :=
  match C.quotInit with
  | true => quotReduce F.whnf e
  | false => some none

/-- `reduce_recursor(e, cheap_rec, cheap_proj)`. -/
def reduceRecursor (C : Cfg) (F : Fns) (cr cp : Bool) (e : Expr) : Option (Option Expr) :=
  match quotStep C F e with
  | none => none
  | some (some r) => some (some r)
  | some none => reduceRecM C (recWhnf F cr cp) e

/-- The beta step of `whnf_core` (type_checker.cpp 512-524) on the head lambda `f` and the
arguments in application order: DeBruijn's `betaStep` on `get_app_rev_args`, the arguments last
first. -/
def beta (f : Expr) (args : List Expr) : Expr := DeBruijn.betaStep f args.reverse

def isLam : Expr → Bool
  | .lam _ _ => true
  | _ => false

/-- The application case of `whnf_core`, after the head `f0` went to `f`. -/
def coreApp (C : Cfg) (F : Fns) (cr cp : Bool) (e f : Expr) : Option Expr :=
  match isLam f with
  | true => F.core cr cp (beta f (getAppArgs e))
  | false =>
    match eqE f (getAppFn e) with
    | true =>
      match reduceRecursor C F cr cp e with
      | none => none
      | some none => some e
      | some (some r) => F.core cr cp r
    | false => F.core cr cp (mkAppN f (getAppArgs e))

/-- `whnf_core(e, cheap_rec, cheap_proj)` at one fuel level, with the recursive calls in `F`. -/
def coreStep (C : Cfg) (F : Fns) (cr cp : Bool) (e : Expr) : Option Expr :=
  match e with
  | .mdata x => F.core cr cp x
  | .fvar x =>
    match C.letVal x with
    | some v => F.core cr cp v
    | none => some e
  | .proj s i c =>
    match reduceProj C F cr cp s i c with
    | none => none
    | some none => some e
    | some (some m) => F.core cr cp m
  | .app _ _ =>
    match F.core cr cp (getAppFn e) with
    | none => none
    | some f => coreApp C F cr cp e f
  | .letE _ v b => F.core cr cp (DeBruijn.instantiate b 0 [v])
  | _ => some e

/-- The `while` loop of `whnf` from `t`. -/
def loopStep (C : Cfg) (F : Fns) (t : Expr) : Option Expr :=
  match F.core false false t with
  | none => none
  | some t₁ =>
    match reduceNatM C F.whnf t₁ with
    | some (.val v) => some v
    | some .none =>
      match unfoldDefinition C t₁ with
      | some t' => F.loop t'
      | none => some t₁
    | _ => none

/-- `whnf(e)`: the easy cases, then the loop. -/
def whnfStep (C : Cfg) (F : Fns) (e : Expr) : Option Expr :=
  match e with
  | .bvar _ | .sort _ | .pi _ _ | .lit _ => some e
  | .mdata x => F.whnf x
  | .fvar x =>
    match C.letVal x with
    | some _ => F.loop e
    | none => some e
  | _ => F.loop e

def step (C : Cfg) (F : Fns) : Fns := ⟨coreStep C F, whnfStep C F, loopStep C F⟩

/-- Out of fuel: every call aborts. -/
def bot : Fns := ⟨fun _ _ _ => none, fun _ => none, fun _ => none⟩

/-- The family at fuel `n`. -/
def fns (C : Cfg) : Nat → Fns
  | 0 => bot
  | n + 1 => step C (fns C n)

/-- `whnf_core` with fuel `n`. -/
def whnfCore (C : Cfg) (n : Nat) (cr cp : Bool) (e : Expr) : Option Expr := (fns C n).core cr cp e

/-- `whnf` with fuel `n`. -/
def whnf (C : Cfg) (n : Nat) (e : Expr) : Option Expr := (fns C n).whnf e

/-! ## `expr ==` is equality -/

theorem eqE_iff : ∀ {a b : Expr}, eqE a b = true ↔ a = b := by
  sorry

/-! ## Fuel monotonicity -/

/-- `g` extends `f`: every answer of `f` is an answer of `g`. -/
def Ext {α β : Type} (f g : α → Option β) : Prop := ∀ a b, f a = some b → g a = some b

/-- Every answer of `F` is an answer of `G`, for all three functions. -/
structure Fns.Le (F G : Fns) : Prop where
  core : ∀ cr cp, Ext (F.core cr cp) (G.core cr cp)
  whnf : Ext F.whnf G.whnf
  loop : Ext F.loop G.loop

/-- More fuel never changes an answer. -/
theorem fns_mono (C : Cfg) {n m : Nat} (h : n ≤ m) : (fns C n).Le (fns C m) := by
  sorry

/-! ## The option-monad mirrors are RecReduce's and NatLit's -/

theorem reduceRecM_pure (C : Cfg) (w : Expr → Expr) (e : Expr) :
    reduceRecM C (fun x => some (w x)) e = some (reduceRec C.E (ora C w) e) := by
  sorry

theorem reduceNatM_pure (C : Cfg) (w : Expr → Expr) (e : Expr) :
    reduceNatM C (fun x => some (w x)) e = some (reduceNat C.k C.G C.wb C.M w e) := by
  sorry

/-- `w` with the answers of `W`, and the identity where `W` aborts. -/
def total (W : Expr → Option Expr) (x : Expr) : Expr := (W x).getD x

/-- Whenever the option-monad mirror of `inductive_reduce_rec` answers, it answers what
RecReduce's `reduceRec` does on the values its `whnf` returned. -/
theorem reduceRecM_sound {C : Cfg} {W : Expr → Option Expr} {e : Expr} {o : Option Expr}
    (h : reduceRecM C W e = some o) : o = reduceRec C.E (ora C (total W)) e := by
  sorry

/-- Whenever the option-monad mirror of `reduce_nat` answers, it answers what NatLit's
`reduceNat` does on the values its `whnf` returned. -/
theorem reduceNatM_sound {C : Cfg} {W : Expr → Option Expr} {e : Expr} {o : Out}
    (h : reduceNatM C W e = some o) : o = reduceNat C.k C.G C.wb C.M (total W) e := by
  sorry

/-! ## (a) The rules, exactly -/

theorem core_mdata (C : Cfg) (n : Nat) (cr cp : Bool) (x : Expr) :
    whnfCore C (n + 1) cr cp (.mdata x) = whnfCore C n cr cp x := by
  sorry

/-- Zeta: `let` substitutes its value into the body through `instantiate`. -/
theorem core_let (C : Cfg) (n : Nat) (cr cp : Bool) (t v b : Expr) :
    whnfCore C (n + 1) cr cp (.letE t v b) = whnfCore C n cr cp (DeBruijn.instantiate b 0 [v]) := by
  sorry

/-- Zeta of a `let` free variable: its value. -/
theorem core_fvar_let {C : Cfg} {x : Nat} {v : Expr} (n : Nat) (cr cp : Bool)
    (h : C.letVal x = some v) : whnfCore C (n + 1) cr cp (.fvar x) = whnfCore C n cr cp v := by
  sorry

theorem core_fvar {C : Cfg} {x : Nat} (n : Nat) (cr cp : Bool) (h : C.letVal x = none) :
    whnfCore C (n + 1) cr cp (.fvar x) = some (.fvar x) := by
  sorry

theorem core_proj (C : Cfg) (n : Nat) (cr cp : Bool) (s : Name) (i : Nat) (c : Expr) :
    whnfCore C (n + 1) cr cp (.proj s i c) =
      match reduceProj C (fns C n) cr cp s i c with
      | none => none
      | some none => some (.proj s i c)
      | some (some m) => whnfCore C n cr cp m := by
  sorry

/-- The projection rule fires exactly when the index fits in `unsigned` and the reduced structure
yields a field. -/
theorem reduceProj_eq_some_some {C : Cfg} {F : Fns} {cr cp : Bool} {s : Name} {i : Nat}
    {c x : Expr} :
    reduceProj C F cr cp s i c = some (some x) ↔
      i ≤ uintMax ∧ ∃ c', projWhnf F cr cp c = some c' ∧ reduceProjCore C c' s i = some (some x) := by
  sorry

/-- `reduce_proj_core` yields a field exactly when the head is a constructor of the projection's
structure, and the field is argument `nparams + idx`. -/
theorem reduceProjCore_eq_some_iff {C : Cfg} {c : Expr} {s : Name} {i : Nat} {x : Expr} :
    reduceProjCore C c s i = some (some x) ↔
      ∃ n us ci np, getAppFn c = .const n us ∧ C.find n = some ci ∧ ci.kind = .ctor s np ∧
        nth? (getAppArgs c) (np + i) = some x := by
  sorry

/-- On a constructor application `c ps fs` with `|ps| = nparams`, the projection takes the
`idx`-th field. -/
theorem reduceProjCore_ctorApp {C : Cfg} {n s : Name} {us : List Level} {ci : ConstInfo}
    {np i : Nat} {ps fs : List Expr} {x : Expr} (hf : C.find n = some ci)
    (hk : ci.kind = .ctor s np) (hps : ps.length = np) (hx : nth? fs i = some x) :
    reduceProjCore C (mkAppN (.const n us) (ps ++ fs)) s i = some (some x) := by
  sorry

/-- A constructor of another inductive is never projected. -/
theorem reduceProjCore_other {C : Cfg} {n s I : Name} {us : List Level} {ci : ConstInfo}
    {np i : Nat} {as : List Expr} (hf : C.find n = some ci) (hk : ci.kind = .ctor I np)
    (hI : I ≠ s) : reduceProjCore C (mkAppN (.const n us) as) s i = some none := by
  sorry

/-- Beta: when the head reduces to a lambda, the result is `whnf_core` of the beta step. -/
theorem core_beta {C : Cfg} {n : Nat} {cr cp : Bool} {g a f : Expr}
    (hf : whnfCore C n cr cp (getAppFn (.app g a)) = some f) (hl : isLam f = true) :
    whnfCore C (n + 1) cr cp (.app g a) = whnfCore C n cr cp (beta f (getAppArgs (.app g a))) := by
  sorry

/-- Iota and quotient reduction: when the head is already normal and not a lambda, the result is
`whnf_core` of what `reduce_recursor` returns. -/
theorem core_iota {C : Cfg} {n : Nat} {cr cp : Bool} {g a r : Expr}
    (hf : whnfCore C n cr cp (getAppFn (.app g a)) = some (getAppFn (.app g a)))
    (hl : isLam (getAppFn (.app g a)) = false)
    (hr : reduceRecursor C (fns C n) cr cp (.app g a) = some (some r)) :
    whnfCore C (n + 1) cr cp (.app g a) = whnfCore C n cr cp r := by
  sorry

/-- Stuck: the head normal, not a lambda, and no recursor or quotient rule: the term itself. -/
theorem core_stuck {C : Cfg} {n : Nat} {cr cp : Bool} {g a : Expr}
    (hf : whnfCore C n cr cp (getAppFn (.app g a)) = some (getAppFn (.app g a)))
    (hl : isLam (getAppFn (.app g a)) = false)
    (hr : reduceRecursor C (fns C n) cr cp (.app g a) = some none) :
    whnfCore C (n + 1) cr cp (.app g a) = some (.app g a) := by
  sorry

/-- Head reduction: when the head reduces to another term that is not a lambda, the result is
`whnf_core` of the new head applied to the same arguments. -/
theorem core_head {C : Cfg} {n : Nat} {cr cp : Bool} {g a f : Expr}
    (hf : whnfCore C n cr cp (getAppFn (.app g a)) = some f) (hl : isLam f = false)
    (hne : f ≠ getAppFn (.app g a)) :
    whnfCore C (n + 1) cr cp (.app g a) = whnfCore C n cr cp (mkAppN f (getAppArgs (.app g a))) := by
  sorry

/-! ### Beta, on a run of lambdas -/

/-- Beta takes as many leading lambdas as there are arguments, or all of them: the body is
instantiated with the consumed arguments in reverse (the last one for bound variable 0), and the
remaining arguments are re-applied (TB-K-DEBRUIJN, `betaStep_lams`). -/
theorem beta_lams (t : Expr) (ts : List Expr) (body : Expr) (pre post : List Expr)
    (hlen : pre.length = ts.length + 1) (hstop : post = [] ∨ DeBruijn.isLam body = false) :
    beta (DeBruijn.lams (t :: ts) body) (pre ++ post) =
      mkAppN (DeBruijn.instantiate body 0 pre.reverse) post := by
  sorry

/-- The same, as one-argument beta steps of the substitution semantics (`betaStep_betaSeq`). -/
theorem beta_seq (t : Expr) (ts : List Expr) (body : Expr) (pre post : List Expr)
    (hlen : pre.length = ts.length + 1) (hstop : post = [] ∨ DeBruijn.isLam body = false) :
    beta (DeBruijn.lams (t :: ts) body) (pre ++ post) =
      mkAppN (DeBruijn.betaSeq (DeBruijn.lams (t :: ts) body) pre) post := by
  sorry

/-- Zeta substitutes the value for bound variable 0 of the body (TB-K-DEBRUIJN,
`instantiate_zero`). -/
theorem zeta_subst (v b : Expr) :
    DeBruijn.instantiate b 0 [v] = DeBruijn.subst (DeBruijn.scons [v] .bvar) b := by
  sorry

/-! ### Every answer is reached by the rules -/

/-- The documented rules of `whnf_core`, at the top of a term, with the inner calls in `F`. -/
inductive Rule (C : Cfg) (F : Fns) (cr cp : Bool) : Expr → Expr → Prop
  /-- Metadata is stripped. -/
  | mdata (x : Expr) : Rule C F cr cp (.mdata x) x
  /-- Zeta: the value substituted into the body. -/
  | zeta (t v b : Expr) : Rule C F cr cp (.letE t v b) (DeBruijn.instantiate b 0 [v])
  /-- Zeta of a `let` free variable: its value. -/
  | fvar {x : Nat} {v : Expr} : C.letVal x = some v → Rule C F cr cp (.fvar x) v
  /-- A projection of a reduced constructor application of its structure: the field. -/
  | proj {s : Name} {i : Nat} {c x : Expr} :
      reduceProj C F cr cp s i c = some (some x) → Rule C F cr cp (.proj s i c) x
  /-- Beta, when the head of the application is a lambda. -/
  | beta {e : Expr} : (∃ f a, e = .app f a) → isLam (getAppFn e) = true →
      Rule C F cr cp e (beta (getAppFn e) (getAppArgs e))
  /-- Iota or quotient reduction, when the head is normal and not a lambda. -/
  | iota {e r : Expr} : (∃ f a, e = .app f a) →
      F.core cr cp (getAppFn e) = some (getAppFn e) → isLam (getAppFn e) = false →
      reduceRecursor C F cr cp e = some (some r) → Rule C F cr cp e r

/-- A rule, at the top or in the function of an application. -/
inductive Step (C : Cfg) (F : Fns) (cr cp : Bool) : Expr → Expr → Prop
  | rule {e e' : Expr} : Rule C F cr cp e e' → Step C F cr cp e e'
  | appFn {f f' : Expr} (a : Expr) : Step C F cr cp f f' → Step C F cr cp (.app f a) (.app f' a)

/-- Chains of steps. -/
inductive Steps (C : Cfg) (F : Fns) (cr cp : Bool) : Expr → Expr → Prop
  | refl (e : Expr) : Steps C F cr cp e e
  | cons {a b c : Expr} : Step C F cr cp a b → Steps C F cr cp b c → Steps C F cr cp a c

/-- (a) Every answer of `whnf_core` is reached from its input by a chain of the documented rules,
each with its inner calls at the same fuel. -/
theorem core_steps (C : Cfg) : ∀ (n : Nat) {cr cp : Bool} {e r : Expr},
    whnfCore C n cr cp e = some r → Steps C (fns C n) cr cp e r := by
  sorry

/-! ## (c) Answers are normal -/

/-- No core rule applies at the top of `r`, as `whnf_core` decides it with the inner calls in
`F`: not metadata, not a `let`, not a `let` variable, a projection that does not reduce, an
application whose head is normal, not a lambda, and admits no recursor or quotient rule. -/
def CoreNF (C : Cfg) (F : Fns) (cr cp : Bool) (r : Expr) : Prop :=
  (∀ x, r ≠ .mdata x) ∧ (∀ t v b, r ≠ .letE t v b) ∧
  (∀ x, r = .fvar x → C.letVal x = none) ∧
  (∀ s i c, r = .proj s i c → reduceProj C F cr cp s i c = some none) ∧
  (∀ f a, r = .app f a → F.core cr cp (getAppFn r) = some (getAppFn r) ∧
    isLam (getAppFn r) = false ∧ reduceRecursor C F cr cp r = some none)

/-- (c) When `whnf_core` answers, no core rule applies at the top of the answer. -/
theorem core_nf (C : Cfg) : ∀ (n : Nat) {cr cp : Bool} {e r : Expr},
    whnfCore C n cr cp e = some r → CoreNF C (fns C n) cr cp r := by
  sorry

/-- A normal term admits no rule at its top. -/
theorem CoreNF.no_rule {C : Cfg} {F : Fns} {cr cp : Bool} {r : Expr} (h : CoreNF C F cr cp r) :
    ∀ r', ¬ Rule C F cr cp r r' := by
  sorry

/-- (c) When `whnf_core` answers, no rule applies at the top of the answer, nor at its head. -/
theorem core_normal (C : Cfg) (n : Nat) {cr cp : Bool} {e r : Expr}
    (h : whnfCore C n cr cp e = some r) :
    (∀ r', ¬ Rule C (fns C n) cr cp r r') ∧ (∀ r', ¬ Rule C (fns C n) cr cp (getAppFn r) r') := by
  sorry

/-! ### `whnf` -/

/-- What `reduce_nat` returns: a literal or a `Bool` constructor. -/
def NatShape (v : Expr) : Prop := (∃ n, v = .lit n) ∨ (∃ b, v = boolExpr b)

/-- No rule of `whnf` applies to `r`: no core rule (with both cheap flags off), no `Nat` literal
rule, no delta. -/
def WhnfNF (C : Cfg) (F : Fns) (r : Expr) : Prop :=
  CoreNF C F false false r ∧ reduceNatM C F.whnf r = some .none ∧ unfoldDefinition C r = none

/-- `Bool.true` and `Bool.false` are not unfolded (they are constructors). -/
def BoolCtors (C : Cfg) : Prop := ∀ b, isDelta C (boolExpr b) = none

/-- (c) When `whnf` answers, no rule applies to the answer. -/
theorem whnf_nf (C : Cfg) (hb : BoolCtors C) {n : Nat} {e r : Expr} (h : whnf C n e = some r) :
    WhnfNF C (fns C n) r := by
  sorry

/-! ## (b) Delta -/

/-- (b) Delta unfolds exactly a head constant that the environment gives a value (a definition
or a theorem) with the right number of universe levels: its value, instantiated at those levels,
applied to the same arguments. -/
theorem unfold_eq_some_iff {C : Cfg} {e r : Expr} :
    unfoldDefinition C e = some r ↔ ∃ n ls ci, getAppFn e = .const n ls ∧ C.find n = some ci ∧
      ci.kind.hasValue = true ∧ ls.length = ci.lparams.length ∧
      r = mkAppN (instantiateValue ci ls) (getAppArgs e) := by
  sorry

/-- (b) What delta unfolds is a definition or a theorem. -/
theorem unfold_kind {C : Cfg} {e r : Expr} (h : unfoldDefinition C e = some r) :
    ∃ n ls ci, getAppFn e = .const n ls ∧ C.find n = some ci ∧
      ((∃ v hs, ci.kind = .defn v hs) ∨ (∃ v, ci.kind = .thm v)) := by
  sorry

/-- (b) A constant without a value (an opaque constant, an axiom, an inductive type, a
constructor, a recursor, a quotient constant) is never unfolded. -/
theorem unfold_noValue {C : Cfg} {e : Expr} {n : Name} {ls : List Level} {ci : ConstInfo}
    (he : getAppFn e = .const n ls) (hf : C.find n = some ci) (hv : ci.kind.hasValue = false) :
    unfoldDefinition C e = none := by
  sorry

/-- (b) In particular an `opaque` constant is never unfolded, though it has a value. -/
theorem unfold_opaque {C : Cfg} {e v : Expr} {n : Name} {ls : List Level} {ps : List Nat}
    (he : getAppFn e = .const n ls) (hf : C.find n = some ⟨ps, .opaq v⟩) :
    unfoldDefinition C e = none := by
  sorry

theorem unfold_axiom {C : Cfg} {e : Expr} {n : Name} {ls : List Level} {ps : List Nat}
    (he : getAppFn e = .const n ls) (hf : C.find n = some ⟨ps, .axiom⟩) :
    unfoldDefinition C e = none := by
  sorry

/-- (b) The value is instantiated at the constant's universe levels: `instantiate_value_lparams`
is `instantiate_lparams` of the value; its two shortcuts are identities. -/
theorem instantiateValue_eq {ci : ConstInfo} {ls : List Level} {v : Expr}
    (hl : ls.length = ci.lparams.length) (hv : ci.kind.value? = some v) :
    instantiateValue ci ls = instLParams ci.lparams ls v := by
  sorry

/-- (b) A definition unfolds to its value at the constant's levels, whatever its reducibility
hints: the result does not mention them. -/
theorem unfold_defn {C : Cfg} {n : Name} {ls : List Level} {ps : List Nat} {v : Expr}
    {hs : Hints} (hf : C.find n = some ⟨ps, .defn v hs⟩) (hl : ls.length = ps.length)
    (args : List Expr) :
    unfoldDefinition C (mkAppN (.const n ls) args) = some (mkAppN (instLParams ps ls v) args) := by
  sorry

/-- (b) A theorem unfolds too, as the C++ does (`has_value` includes theorems). -/
theorem unfold_thm {C : Cfg} {n : Name} {ls : List Level} {ps : List Nat} {v : Expr}
    (hf : C.find n = some ⟨ps, .thm v⟩) (hl : ls.length = ps.length) (args : List Expr) :
    unfoldDefinition C (mkAppN (.const n ls) args) = some (mkAppN (instLParams ps ls v) args) := by
  sorry

/-- (b) With the wrong number of universe levels nothing unfolds. -/
theorem unfold_levels {C : Cfg} {e : Expr} {n : Name} {ls : List Level} {ci : ConstInfo}
    (he : getAppFn e = .const n ls) (hf : C.find n = some ci)
    (hl : ls.length ≠ ci.lparams.length) : unfoldDefinition C e = none := by
  sorry

/-! ## (d) Quotients -/

theorem quotPos_eq_some_iff {n : Name} {mp ap : Nat} :
    quotPos n = some (mp, ap) ↔ (n = quotLiftN ∧ mp = 5 ∧ ap = 3) ∨ (n = quotIndN ∧ mp = 4 ∧ ap = 3) := by
  sorry

/-- `Quot.mk` with exactly three arguments, at any universe levels. -/
theorem isQuotMk_iff {mk : Expr} :
    isQuotMk mk = true ↔ ∃ ls x y z, mk = .app (.app (.app (.const quotMkN ls) x) y) z := by
  sorry

/-- (d) Quotient reduction fires exactly on `Quot.lift` or `Quot.ind` whose premise, at position 5
or 4, reduces under `whnf` to `Quot.mk` with three arguments; the result is the function at
position 3 applied to `Quot.mk`'s last argument and to the arguments after the premise. -/
theorem quotReduce_eq_some_iff {W : Expr → Option Expr} {e r : Expr} :
    quotReduce W e = some (some r) ↔
      ∃ n ls mkPos argPos a ls' x y z f, getAppFn e = .const n ls ∧
        quotPos n = some (mkPos, argPos) ∧ nth? (getAppArgs e) mkPos = some a ∧
        W a = some (.app (.app (.app (.const quotMkN ls') x) y) z) ∧
        nth? (getAppArgs e) argPos = some f ∧ r = mkAppN (.app f z) ((getAppArgs e).drop (mkPos + 1)) := by
  sorry

/-- (d) `Quot.lift f h q` with `q` reducing to `Quot.mk _ _ a`: `f a`, then the extra arguments. -/
theorem quotReduce_lift {W : Expr → Option Expr} {ls ls' : List Level} {α r β f h q x y a : Expr}
    (extras : List Expr) (hq : W q = some (.app (.app (.app (.const quotMkN ls') x) y) a)) :
    quotReduce W (mkAppN (.const quotLiftN ls) ([α, r, β, f, h, q] ++ extras)) =
      some (some (mkAppN (.app f a) extras)) := by
  sorry

/-- (d) `Quot.ind h q` with `q` reducing to `Quot.mk _ _ a`: `h a`, then the extra arguments. -/
theorem quotReduce_ind {W : Expr → Option Expr} {ls ls' : List Level} {α r β h q x y a : Expr}
    (extras : List Expr) (hq : W q = some (.app (.app (.app (.const quotMkN ls') x) y) a)) :
    quotReduce W (mkAppN (.const quotIndN ls) ([α, r, β, h, q] ++ extras)) =
      some (some (mkAppN (.app h a) extras)) := by
  sorry

/-- (d) Without `Quot` in the environment, `reduce_recursor` is `inductive_reduce_rec` alone; with
it, quotient reduction comes first and always uses the full `whnf`, whatever the cheap flags. -/
theorem reduceRecursor_noQuot {C : Cfg} (h : C.quotInit = false) (F : Fns) (cr cp : Bool)
    (e : Expr) : reduceRecursor C F cr cp e = reduceRecM C (recWhnf F cr cp) e := by
  sorry

theorem reduceRecursor_quot {C : Cfg} (h : C.quotInit = true) (F : Fns) (cr cp : Bool)
    (e : Expr) : reduceRecursor C F cr cp e =
      match quotReduce F.whnf e with
      | none => none
      | some (some r) => some (some r)
      | some none => reduceRecM C (recWhnf F cr cp) e := by
  sorry

/-- What `reduce_recursor` returns is a quotient reduction or RecReduce's `reduceRec` on the
values the `whnf` it passes returned. -/
theorem reduceRecursor_cases {C : Cfg} {F : Fns} {cr cp : Bool} {e r : Expr}
    (h : reduceRecursor C F cr cp e = some (some r)) :
    (C.quotInit = true ∧ quotReduce F.whnf e = some (some r)) ∨
    (some (reduceRec C.E (ora C (total (recWhnf F cr cp))) e) = some (some r)) := by
  sorry

/-! ## Caches -/

/-- The terms whose `whnf_core` consults `m_whnf_core`: applications, `let`s, projections and
`let` variables (type_checker.cpp 474-493). -/
def usesCache (C : Cfg) : Expr → Bool
  | .app _ _ | .letE _ _ _ | .proj _ _ _ => true
  | .fvar x => (C.letVal x).isSome
  | _ => false

/-- `whnf_core` reading `m_whnf_core`: keyed on the term alone, whatever the cheap flags. -/
def cachedCore (C : Cfg) (n : Nat) (cache : Expr → Option Expr) (cr cp : Bool) (e : Expr) :
    Option Expr :=
  match usesCache C e with
  | true =>
    match cache e with
    | some r => some r
    | none => whnfCore C n cr cp e
  | false => whnfCore C n cr cp e

/-- `m_whnf_core` is written only by calls with both cheap flags off (type_checker.cpp
547-549): every entry is a full answer. -/
def FullCache (C : Cfg) (cache : Expr → Option Expr) : Prop :=
  ∀ e r, cache e = some r → ∃ m, whnfCore C m false false e = some r

/-- Answers do not depend on the fuel. -/
theorem whnfCore_det {C : Cfg} {m n : Nat} {cr cp : Bool} {e r r' : Expr}
    (h : whnfCore C m cr cp e = some r) (h' : whnfCore C n cr cp e = some r') : r = r' := by
  sorry

theorem whnf_det {C : Cfg} {m n : Nat} {e r r' : Expr} (h : whnf C m e = some r)
    (h' : whnf C n e = some r') : r = r' := by
  sorry

/-- With both flags off the cache is invisible. -/
theorem cachedCore_full {C : Cfg} {n : Nat} {cache : Expr → Option Expr} {e r : Expr}
    (hc : FullCache C cache) (h : whnfCore C n false false e = some r) :
    cachedCore C n cache false false e = some r := by
  sorry

/-- A cheap call answers either its own result or a full one: the cache key leaves the flags
out. -/
theorem cachedCore_cases {C : Cfg} {n : Nat} {cache : Expr → Option Expr} {cr cp : Bool}
    {e r : Expr} (hc : FullCache C cache) (h : cachedCore C n cache cr cp e = some r) :
    whnfCore C n cr cp e = some r ∨ ∃ m, whnfCore C m false false e = some r := by
  sorry

/-- `unfold_definition_core` reading `m_unfold` for a constant with universe levels. -/
def unfoldCoreCached (C : Cfg) (cache : Expr → Option Expr) (e : Expr) : Option Expr :=
  match e with
  | .const _ ls =>
    match isDelta C e with
    | some ci =>
      match ls.isEmpty with
      | true => some (instantiateValue ci ls)
      | false => some ((cache e).getD (instantiateValue ci ls))
    | none => none
  | _ => none

/-- `m_unfold` holds only what `unfold_definition_core` computed, so it changes nothing. -/
theorem unfoldCache_eq {C : Cfg} {cache : Expr → Option Expr}
    (hc : ∀ e r, cache e = some r → unfoldCore C e = some r) (e : Expr) :
    unfoldCoreCached C cache e = unfoldCore C e := by
  sorry

/-! ## Non-degeneracy: wrong mirrors refuted on concrete terms -/

/-- Wrong: the projection reads argument `idx`, forgetting the constructor's parameters. -/
def reduceProjCoreNoParams (C : Cfg) (c : Expr) (s : Name) (i : Nat) : Option (Option Expr) :=
  match getAppFn c with
  | .const n _ =>
    match C.find n with
    | none => none
    | some ci =>
      match ci.kind with
      | .ctor I _ => if I = s then some (nth? (getAppArgs c) i) else some none
      | _ => some none
  | _ => some none

/-- Wrong: `has_value(allow_opaque = true)`, a delta that unfolds opaque constants. -/
def Kind.hasValueOpaque : Kind → Bool
  | .defn _ _ => true
  | .thm _ => true
  | .opaq _ => true
  | _ => false

def Kind.valueOpaque? : Kind → Option Expr
  | .defn v _ => some v
  | .thm v => some v
  | .opaq v => some v
  | _ => none

def unfoldCoreOpaque (C : Cfg) (e : Expr) : Option Expr :=
  match e with
  | .const _ ls =>
    match C.find (match e with | .const n _ => n | _ => []) with
    | some ci =>
      if ci.kind.hasValueOpaque && ls.length == ci.lparams.length then
        match ci.kind.valueOpaque? with
        | some v => some (instLParams ci.lparams ls v)
        | none => none
      else none
    | none => none
  | _ => none

/-- Wrong: `Quot.lift`'s premise at position 4. -/
def quotPosWrong (n : Name) : Option (Nat × Nat) :=
  if n = quotLiftN then some (4, 3) else quotPos n

/-- A GMP model for the examples; no example reaches `reduce_nat`'s arithmetic. -/
def exGmp : Gmp where
  add _ _ := 0
  sub _ _ := 0
  mul _ _ := 0
  tdivQ _ _ := 0
  tdivR _ _ := 0
  gcd _ _ := 0
  and _ _ := 0
  ior _ _ := 0
  xor _ _ := 0
  powUi _ _ := 0
  mul2exp _ _ := 0
  tdivQ2exp _ _ := 0
  cmp _ _ := .eq
  sizeinbase2 _ := 0
  size _ := 0
  limb0 _ := 0
  ofU64 _ := 0

def exS : Name := ["S"]
def exMk : Name := ["S", "mk"]
def exDef : Name := ["d"]
def exThm : Name := ["t"]
def exOp : Name := ["o"]
def exAx : Name := ["a"]

def exFind (n : Name) : Option ConstInfo :=
  if n = exMk then some ⟨[], .ctor exS 2⟩
  else if n = exS then some ⟨[], .induct⟩
  else if n = exDef then
    some ⟨[], .defn (mkAppN (.const exMk []) [.const ["Nat"] [], .const ["Bool"] [], .lit 7, .fvar 0])
      (.regular 1)⟩
  else if n = exThm then some ⟨[], .thm (.lit 1)⟩
  else if n = exOp then some ⟨[], .opaq (.lit 2)⟩
  else if n = exAx then some ⟨[], .axiom⟩
  else none

def exCfg : Cfg where
  find := exFind
  E := ⟨fun _ => none, fun _ => false, fun _ => none, fun _ => 0, fun _ => 0, fun _ => false⟩
  quotInit := true
  letVal _ := none
  infer _ := .sort .zero
  isDefEq _ _ := false
  isProp _ := false
  k := 63
  G := exGmp
  wb := 8
  M := 0

/-- `S.mk Nat Bool a b` with free variables `a`, `b`. -/
def exCtorApp : Expr := mkAppN (.const exMk []) [.const ["Nat"] [], .const ["Bool"] [], .fvar 1, .fvar 2]

/-- The right mirror on the examples: field `0` of `S.mk Nat Bool a b` is `a`; through `whnf`,
field `1` of the definition `d` is `x₀`; a theorem unfolds; an opaque constant and an axiom do
not; `Quot.lift f h (Quot.mk α r a) x` is `f a x`; beta under a `let` takes both lambdas. -/
theorem examples :
    reduceProjCore exCfg exCtorApp exS 0 = some (some (.fvar 1)) ∧
    whnfCore exCfg 6 false false (.proj exS 1 (.const exDef [])) = some (.fvar 0) ∧
    whnf exCfg 6 (.const exThm []) = some (.lit 1) ∧
    whnf exCfg 6 (.const exOp []) = some (.const exOp []) ∧
    whnf exCfg 6 (.app (.const exAx []) (.fvar 3)) = some (.app (.const exAx []) (.fvar 3)) ∧
    whnfCore exCfg 6 false false
      (mkAppN (.const quotLiftN [.zero, .zero]) [.fvar 0, .fvar 1, .fvar 2, .fvar 3, .fvar 4,
        mkAppN (.const quotMkN [.zero]) [.fvar 0, .fvar 1, .fvar 5], .fvar 6]) =
      some (mkAppN (.fvar 3) [.fvar 5, .fvar 6]) ∧
    whnfCore exCfg 6 false false
      (mkAppN (.letE (.sort .zero) (.fvar 9) (.lam (.sort .zero) (.lam (.sort .zero) (.bvar 1))))
        [.fvar 1, .fvar 2]) = some (.fvar 1) := by
  sorry

/-- The projection without the parameters reads the type argument `Nat`. -/
theorem projNoParams_refuted :
    reduceProjCoreNoParams exCfg exCtorApp exS 0 ≠ reduceProjCore exCfg exCtorApp exS 0 := by
  sorry

/-- The delta that unfolds opaque constants unfolds `o`; the kernel's does not. -/
theorem unfoldOpaque_refuted :
    unfoldCoreOpaque exCfg (.const exOp []) ≠ unfoldCore exCfg (.const exOp []) := by
  sorry

/-- With `Quot.lift`'s premise at 4, `h` is taken for the premise and nothing reduces. -/
theorem quotWrongPos_refuted :
    quotReduceG quotPosWrong (fun x => some x)
        (mkAppN (.const quotLiftN [.zero, .zero]) [.fvar 0, .fvar 1, .fvar 2, .fvar 3, .fvar 4,
          mkAppN (.const quotMkN [.zero]) [.fvar 0, .fvar 1, .fvar 5]]) ≠
      quotReduce (fun x => some x)
        (mkAppN (.const quotLiftN [.zero, .zero]) [.fvar 0, .fvar 1, .fvar 2, .fvar 3, .fvar 4,
          mkAppN (.const quotMkN [.zero]) [.fvar 0, .fvar 1, .fvar 5]]) := by
  sorry

/-- The cheap and the full `whnf_core` differ: with `cheap_proj` the structure `d` is not
unfolded, so its projection is stuck. A cached cheap call can therefore return either. -/
theorem cheap_ne_full :
    whnfCore exCfg 6 true true (.proj exS 1 (.const exDef [])) =
      some (.proj exS 1 (.const exDef [])) ∧
    whnfCore exCfg 6 false false (.proj exS 1 (.const exDef [])) = some (.fvar 0) := by
  sorry

end Formalization.Kernel.Whnf
