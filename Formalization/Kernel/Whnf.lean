/-
Weak head normalization, on a mirror of `whnf_core`, `whnf`, delta unfolding and quotient
reduction (src/kernel/type_checker.cpp, quot.h, declaration.h, instantiate.cpp at 470d5ce).

What is mirrored, case for case:

* `whnf_core(e, cheap_rec, cheap_proj)` (type_checker.cpp 468-551): the easy cases (bound
  variable, sort, constant, lambda, pi, literal returned as they are; metadata stripped; a free
  variable returned unless the local context gives it a value), then the work: `whnf_fvar`
  (zeta of a `let` variable, 409-417), projection through `reduce_proj` and `reduce_proj_core`
  (419-454: `to_proj_idx`, `whnf_core` of the structure when `cheap_proj`, `whnf` otherwise, the
  constructor's inductive compared with the projection's structure name, field
  `nparams + idx`), application (the head through `whnf_core`; beta over as many leading
  lambdas as there are arguments, through `instantiate` and `mk_rev_app`; `reduce_recursor` when
  the head did not change; otherwise the new head re-applied), and `let` (zeta through
  `instantiate`).
* `reduce_recursor` (393-407): `quot_reduce_rec` when the environment has `Quot` (always with
  the full `whnf`), then `inductive_reduce_rec` (RecReduce.lean) with `whnf_core` as its `whnf`
  when `cheap_rec`, the full `whnf` otherwise.
* `quot_reduce_rec` (quot.h 39-68): `Quot.lift` with the `Quot.mk` premise at position 5 and the
  function at 3, `Quot.ind` at 4 and 3; the premise through `whnf`; `Quot.mk` with exactly three
  arguments; the function applied to `Quot.mk`'s last argument and to the arguments after the
  premise.
* `is_delta`, `unfold_definition_core`, `unfold_definition` (553-602), `constant_info::has_value`
  (declaration.h 466-468: theorems and definitions, never opaque, axioms or the rest),
  `instantiate_value_lparams` (instantiate.cpp 256-264) over RecReduce's `instLParams`.
* `whnf(e)` (706-742): the easy cases, then the loop of `whnf_core`, `reduce_nat`
  (NatLit.lean) and `unfold_definition`.
* The caches: `m_whnf_core` is keyed on the term alone and filled only by calls with both cheap
  flags false, but read by every call (488-493, 547-549); `m_whnf` and `m_unfold` are keyed on
  the term.

Interface. The environment, the local context and the type checker's other judgments are
fields of `Cfg`, unconstrained: `find` (constant kinds, universe parameters, values, a
constructor's inductive and parameter count), RecReduce's `Env` for recursors, `quotInit`,
`letVal` (the value of a `let` free variable), `infer`, `isDefEq`, `isProp`, the GMP model and
size limit of NatLit.lean, and `inst`, the kernel's `instantiate(e, n, s)`.

Assumed of `inst` (the de Bruijn calculus is TB-K-DEFEQ's other open item, mirrored elsewhere):
nothing. `inst b [s₀, …, sₙ₋₁]` stands for `instantiate(b, n, s)`, which replaces loose bound
variable `i < n` by `sᵢ` and lowers the rest by `n`; every theorem here holds for every `inst`,
and states the beta and zeta results in terms of it. So beta and zeta are proved to call
`instantiate` on exactly the right body and arguments, in the right order; that `instantiate`
substitutes correctly is not claimed.

Fuel. The C++ recursion is unbounded (it throws on deep recursion or interruption). Here
`whnf_core`, `whnf` and the loop are one family indexed by fuel (`fns C n`): every recursive call
at fuel `n + 1` goes to fuel `n`, and fuel `0` aborts. `none` is an abort: fuel, a kernel
exception from `reduce_nat`'s guards, or `env().get` of an unknown constructor name. An abort
inside an inner call (the `whnf` of a projected structure or a recursor's major premise) aborts
the whole call, as an exception does in the C++. The family is monotone in fuel (`fns_mono`):
more fuel never changes an answer.

Modelling choices.
* Terms are Expr.lean's: no metavariables, no string literals (so `string_lit_to_constructor` in
  `reduce_proj_core` is not mirrored), no binder names. `expr ==` is structural equality.
* The caches are left out of the mirror, and treated separately (`cachedCore_cases`,
  `unfoldCache_eq`). `m_diag` (diagnostics) and `check_system` do not change results.
* `to_proj_idx` succeeds exactly on indices at most `UINT_MAX`.
* `inductive_reduce_rec` is re-mirrored in the option monad (`reduceRecM`), so that an abort in
  its `whnf` propagates; with a `whnf` that never aborts it is RecReduce's `reduceRec`
  (`reduceRecM_pure`), and whenever it answers, its answer is `reduceRec`'s on the values the
  `whnf` returned (`reduceRecM_sound`). `reduce_nat` likewise (`reduceNatM_pure`,
  `reduceNatM_sound`).

What is proved.
* (a) The rules, exactly (`core_mdata`, `core_let`, `core_fvar_let`, `core_proj`, `core_beta`,
  `core_iota`, `core_stuck`, `core_head`): metadata is stripped, `let` substitutes its value
  through `inst`, a projection takes argument `nparams + idx` of a constructor application of
  the projection's own structure and nothing from another inductive's constructor
  (`reduceProj_eq_some_some`, `reduceProjCore_eq_some_iff`, `reduceProjCore_ctorApp`,
  `reduceProjCore_other`), beta instantiates the body under the maximal run of lambdas with the
  matching arguments in reverse and re-applies the rest (`beta_lams`), iota is RecReduce's
  `reduceRec` on the values its `whnf` returned (`reduceRecursor_cases`, `reduceRecM_sound`).
  Every answer of `whnf_core` is reached from its input by a chain of these rules, applied at
  the top or in the function of an application (`core_steps`).
* (b) Delta unfolds exactly the definitions and theorems whose universe level count matches
  (`unfold_eq_some_iff`, `unfold_kind`, `unfold_levels`), never a constant without a value: an
  opaque constant, an axiom, an inductive type, a constructor, a recursor or a quotient constant
  (`unfold_noValue`, `unfold_opaque`, `unfold_axiom`); a definition unfolds whatever its
  reducibility hints and a theorem unfolds too (`unfold_defn`, `unfold_thm`); the value is
  instantiated at the constant's levels (`instantiateValue_eq`).
* (c) When `whnf_core` answers, no rule applies at the top of the answer or at its head
  (`core_nf`, `CoreNF.no_rule`, `core_normal`); when `whnf` answers, moreover neither
  `reduce_nat` nor delta applies (`whnf_nf`), given that `Bool.true` and `Bool.false` are not
  definitions. Answers do not depend on the fuel (`fns_mono`, `whnfCore_det`, `whnf_det`).
* (d) Quotient reduction fires exactly on `Quot.lift` (premise 5, function 3) and `Quot.ind`
  (premise 4, function 3) whose premise reduces to `Quot.mk` with three arguments, and returns
  the function applied to `Quot.mk`'s last argument and the extra arguments
  (`quotReduce_eq_some_iff`, `quotPos_eq_some_iff`, `isQuotMk_iff`, `quotReduce_lift`,
  `quotReduce_ind`); it is consulted only when the environment has `Quot`, and always with the
  full `whnf` (`reduceRecursor_noQuot`, `reduceRecursor_quot`).
* Caches: with both flags off the whnf_core cache is invisible (`cachedCore_full`); a cached
  cheap call answers either the cheap or a full result (`cachedCore_cases`), and the two differ
  (`cheap_ne_full`); the unfold cache changes nothing (`unfoldCache_eq`).
* Non-degeneracy: a projection reading field `idx` without the parameters, a delta that unfolds
  opaque constants, and quotient reduction with `Quot.lift`'s premise at 4 are each refuted on a
  concrete term (`projNoParams_refuted`, `unfoldOpaque_refuted`, `quotWrongPos_refuted`); the
  right mirror computes the expected terms (`examples`).

Crux record (CONTRACT.md). Hard step: (c), that an answer is normal, because the C++ decides
normality through inner calls (`whnf_core` of the head, `reduce_proj`, `reduce_recursor`,
`reduce_nat`) made at other recursion depths than the answer. Disposition: proved, through fuel
monotonicity (`fns_mono`): every inner verdict the C++ reached on the way persists at the
answer's fuel. The meaning of the rules (that beta and zeta substitute correctly, that a
recursor's rules are sound) is pre-empted by choice of object: `instantiate` is a parameter and
recursor rules are data (TB-K-RECREDUCE).
-/
import Formalization.Kernel.Expr
import Formalization.Kernel.LevelInst
import Formalization.Kernel.NatLit
import Formalization.Kernel.RecReduce
import Formalization.Kernel.DeBruijn

namespace Formalization.Kernel.Whnf

open Formalization.Kernel.Level (Level)
open Formalization.Kernel.Expr (Expr Name)
open Formalization.Kernel.Expr.Expr (getAppFn getAppArgs mkAppN getAppFn_mkAppN getAppArgs_mkAppN
  mkAppN_append mkAppN_getApp)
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
  intro a
  induction a with
  | bvar i => intro b; cases b <;> simp [eqE]
  | fvar i => intro b; cases b <;> simp [eqE]
  | sort l => intro b; cases b <;> simp [eqE]
  | const n ls => intro b; cases b <;> simp [eqE]
  | app f a ihf iha => intro b; cases b <;> simp [eqE, ihf, iha]
  | lam t b iht ihb => intro b; cases b <;> simp [eqE, iht, ihb]
  | pi t b iht ihb => intro b; cases b <;> simp [eqE, iht, ihb]
  | letE t v b iht ihv ihb => intro b; cases b <;> simp [eqE, iht, ihv, ihb, Bool.and_assoc]
  | lit n => intro b; cases b <;> simp [eqE]
  | mdata e ih => intro b; cases b <;> simp [eqE, ih]
  | proj s i e ih => intro b; cases b <;> simp [eqE, ih, Bool.and_assoc]

theorem eqE_self (a : Expr) : eqE a a = true := eqE_iff.2 rfl

theorem eqE_false {a b : Expr} (h : a ≠ b) : eqE a b = false := by
  cases hc : eqE a b
  · rfl
  · exact absurd (eqE_iff.1 hc) h

/-! ## Fuel monotonicity -/

/-- `g` extends `f`: every answer of `f` is an answer of `g`. -/
def Ext {α β : Type} (f g : α → Option β) : Prop := ∀ a b, f a = some b → g a = some b

theorem Ext.refl {α β : Type} (f : α → Option β) : Ext f f := fun _ _ h => h

theorem Ext.trans {α β : Type} {f g h : α → Option β} (h₁ : Ext f g) (h₂ : Ext g h) : Ext f h :=
  fun a b hf => h₂ a b (h₁ a b hf)

/-- Every answer of `F` is an answer of `G`, for all three functions. -/
structure Fns.Le (F G : Fns) : Prop where
  core : ∀ cr cp, Ext (F.core cr cp) (G.core cr cp)
  whnf : Ext F.whnf G.whnf
  loop : Ext F.loop G.loop

theorem Fns.Le.refl (F : Fns) : F.Le F := ⟨fun _ _ => Ext.refl _, Ext.refl _, Ext.refl _⟩

theorem Fns.Le.trans {F G H : Fns} (h₁ : F.Le G) (h₂ : G.Le H) : F.Le H :=
  ⟨fun cr cp => (h₁.core cr cp).trans (h₂.core cr cp), h₁.whnf.trans h₂.whnf, h₁.loop.trans h₂.loop⟩

theorem quotReduceG_mono {pos : Name → Option (Nat × Nat)} {W W' : Expr → Option Expr}
    (hW : Ext W W') {e : Expr} {o : Option Expr} (h : quotReduceG pos W e = some o) :
    quotReduceG pos W' e = some o := by
  unfold quotReduceG at h ⊢
  split at h
  · split at h
    · exact h
    · split at h
      · exact h
      · split at h
        · cases h
        · rename_i hmk
          rw [hW _ _ hmk]
          exact h
  · exact h

theorem toCnstrWhenKM_mono {C : Cfg} {W W' : Expr → Option Expr} (hW : Ext W W') {rv : RecVal}
    {e o : Expr} (h : toCnstrWhenKM C W rv e = some o) : toCnstrWhenKM C W' rv e = some o := by
  unfold toCnstrWhenKM at h ⊢
  split at h
  · cases h
  · rename_i hT
    rw [hW _ _ hT]
    exact h

theorem kStepM_mono {C : Cfg} {W W' : Expr → Option Expr} (hW : Ext W W') {rv : RecVal}
    {e o : Expr} (h : kStepM C W rv e = some o) : kStepM C W' rv e = some o := by
  unfold kStepM at h ⊢
  cases hk : rv.k
  · simp only [hk] at h ⊢; exact h
  · simp only [hk, ite_true] at h ⊢; exact toCnstrWhenKM_mono hW h

theorem toCnstrWhenStructureM_mono {C : Cfg} {W W' : Expr → Option Expr} (hW : Ext W W')
    {I : Name} {e o : Expr} (h : toCnstrWhenStructureM C W I e = some o) :
    toCnstrWhenStructureM C W' I e = some o := by
  unfold toCnstrWhenStructureM at h ⊢
  cases hc : (!C.E.nonRecStruct I || isConstructorApp C.E e)
  · simp only [hc, Bool.false_eq_true, ite_false] at h ⊢
    split at h
    · cases h
    · rename_i hT
      rw [hW _ _ hT]
      exact h
  · simp only [hc, ite_true] at h ⊢; exact h

theorem prepMajorM_mono {C : Cfg} {W W' : Expr → Option Expr} (hW : Ext W W') {rv : RecVal}
    {m o : Expr} (h : prepMajorM C W rv m = some o) : prepMajorM C W' rv m = some o := by
  unfold prepMajorM at h ⊢
  split at h
  · cases h
  · rename_i m₁ hk
    rw [kStepM_mono hW hk]
    dsimp only
    split at h
    · cases h
    · rename_i hw
      rw [hW _ _ hw]
      dsimp only
      unfold afterWhnfM at h ⊢
      split at h
      · exact h
      · exact toCnstrWhenStructureM_mono hW h

theorem reduceRecM_mono {C : Cfg} {W W' : Expr → Option Expr} (hW : Ext W W') {e : Expr}
    {o : Option Expr} (h : reduceRecM C W e = some o) : reduceRecM C W' e = some o := by
  unfold reduceRecM at h ⊢
  split at h
  · split at h
    · exact h
    · split at h
      · exact h
      · split at h
        · cases h
        · rename_i hp
          rw [prepMajorM_mono hW hp]
          exact h
  · exact h

theorem reduceNatM_mono {C : Cfg} {W W' : Expr → Option Expr} (hW : Ext W W') {e : Expr}
    {o : Out} (h : reduceNatM C W e = some o) : reduceNatM C W' e = some o := by
  unfold reduceNatM at h ⊢
  split at h
  · exact h
  · split at h
    · split at h
      · cases h
      · rename_i ha
        rw [hW _ _ ha]
        dsimp only
        split at h
        · exact h
        · split at h
          · cases h
          · rename_i hb
            rw [hW _ _ hb]
            exact h
    · exact h
  · split at h
    · split at h
      · cases h
      · rename_i ha
        rw [hW _ _ ha]
        exact h
    · exact h
  · exact h

theorem projWhnf_mono {F G : Fns} (hFG : F.Le G) {cr cp : Bool} {c o : Expr}
    (h : projWhnf F cr cp c = some o) : projWhnf G cr cp c = some o := by
  unfold projWhnf at h ⊢
  cases cp
  · exact hFG.whnf _ _ h
  · exact hFG.core _ _ _ _ h

theorem recWhnf_ext {F G : Fns} (hFG : F.Le G) (cr cp : Bool) :
    Ext (recWhnf F cr cp) (recWhnf G cr cp) := by
  unfold recWhnf
  cases cr
  · exact hFG.whnf
  · exact hFG.core _ _

theorem reduceProj_mono {C : Cfg} {F G : Fns} (hFG : F.Le G) {cr cp : Bool} {s : Name} {i : Nat}
    {c : Expr} {o : Option Expr} (h : reduceProj C F cr cp s i c = some o) :
    reduceProj C G cr cp s i c = some o := by
  unfold reduceProj at h ⊢
  split at h
  · split at h
    · cases h
    · rename_i hc
      rw [projWhnf_mono hFG hc]
      exact h
  · exact h

theorem quotStep_mono {C : Cfg} {F G : Fns} (hFG : F.Le G) {e : Expr} {o : Option Expr}
    (h : quotStep C F e = some o) : quotStep C G e = some o := by
  unfold quotStep at h ⊢
  split at h
  · exact quotReduceG_mono hFG.whnf h
  · exact h

theorem reduceRecursor_mono {C : Cfg} {F G : Fns} (hFG : F.Le G) {cr cp : Bool} {e : Expr}
    {o : Option Expr} (h : reduceRecursor C F cr cp e = some o) :
    reduceRecursor C G cr cp e = some o := by
  unfold reduceRecursor at h ⊢
  split at h
  · cases h
  · rename_i hq; rw [quotStep_mono hFG hq]; exact h
  · rename_i hq; rw [quotStep_mono hFG hq]; exact reduceRecM_mono (recWhnf_ext hFG cr cp) h

theorem coreApp_mono {C : Cfg} {F G : Fns} (hFG : F.Le G) {cr cp : Bool} {e f r : Expr}
    (h : coreApp C F cr cp e f = some r) : coreApp C G cr cp e f = some r := by
  unfold coreApp at h ⊢
  split at h
  · exact hFG.core _ _ _ _ h
  · split at h
    · split at h
      · cases h
      · rename_i hq; rw [reduceRecursor_mono hFG hq]; exact h
      · rename_i hq; rw [reduceRecursor_mono hFG hq]; exact hFG.core _ _ _ _ h
    · exact hFG.core _ _ _ _ h

theorem coreStep_mono {C : Cfg} {F G : Fns} (hFG : F.Le G) {cr cp : Bool} {e r : Expr}
    (h : coreStep C F cr cp e = some r) : coreStep C G cr cp e = some r := by
  unfold coreStep at h ⊢
  split at h
  · exact hFG.core _ _ _ _ h
  · split at h
    · exact hFG.core _ _ _ _ h
    · exact h
  · split at h
    · cases h
    · rename_i hp; rw [reduceProj_mono hFG hp]; exact h
    · rename_i hp; rw [reduceProj_mono hFG hp]; exact hFG.core _ _ _ _ h
  · split at h
    · cases h
    · rename_i hf; rw [hFG.core _ _ _ _ hf]; exact coreApp_mono hFG h
  · exact hFG.core _ _ _ _ h
  · exact h

theorem loopStep_mono {C : Cfg} {F G : Fns} (hFG : F.Le G) {t r : Expr}
    (h : loopStep C F t = some r) : loopStep C G t = some r := by
  unfold loopStep at h ⊢
  split at h
  · cases h
  · rename_i ht
    rw [hFG.core _ _ _ _ ht]
    dsimp only
    split at h
    · rename_i hn; rw [reduceNatM_mono hFG.whnf hn]; exact h
    · rename_i hn
      rw [reduceNatM_mono hFG.whnf hn]
      dsimp only
      split at h
      · exact hFG.loop _ _ h
      · exact h
    · cases h

theorem whnfStep_mono {C : Cfg} {F G : Fns} (hFG : F.Le G) {e r : Expr}
    (h : whnfStep C F e = some r) : whnfStep C G e = some r := by
  unfold whnfStep at h ⊢
  split at h
  · exact h
  · exact h
  · exact h
  · exact h
  · exact hFG.whnf _ _ h
  · split at h
    · exact hFG.loop _ _ h
    · exact h
  · exact hFG.loop _ _ h

theorem step_mono (C : Cfg) {F G : Fns} (hFG : F.Le G) : (step C F).Le (step C G) :=
  ⟨fun _ _ _ _ h => coreStep_mono hFG h, fun _ _ h => whnfStep_mono hFG h,
    fun _ _ h => loopStep_mono hFG h⟩

theorem bot_le (F : Fns) : bot.Le F :=
  ⟨fun _ _ _ _ h => (nomatch h), fun _ _ h => (nomatch h), fun _ _ h => (nomatch h)⟩

theorem fns_le_succ (C : Cfg) : ∀ n, (fns C n).Le (fns C (n + 1))
  | 0 => bot_le _
  | n + 1 => step_mono C (fns_le_succ C n)

/-- More fuel never changes an answer. -/
theorem fns_mono (C : Cfg) {n m : Nat} (h : n ≤ m) : (fns C n).Le (fns C m) := by
  induction h with
  | refl => exact Fns.Le.refl _
  | step _ ih => exact ih.trans (fns_le_succ C _)

/-! ## The option-monad mirrors are RecReduce's and NatLit's -/

theorem toCnstrWhenKM_pure (C : Cfg) (w : Expr → Expr) (rv : RecVal) (e : Expr) :
    toCnstrWhenKM C (fun x => some (w x)) rv e = some (toCnstrWhenK C.E (ora C w) rv e) := rfl

theorem kStepM_pure (C : Cfg) (w : Expr → Expr) (rv : RecVal) (m : Expr) :
    kStepM C (fun x => some (w x)) rv m = some (kStep C.E (ora C w) rv m) := by
  unfold kStepM kStep
  cases hk : rv.k
  · simp only [Bool.false_eq_true, ite_false]
  · simp only [ite_true]; rfl

theorem toCnstrWhenStructureM_pure (C : Cfg) (w : Expr → Expr) (I : Name) (e : Expr) :
    toCnstrWhenStructureM C (fun x => some (w x)) I e =
      some (toCnstrWhenStructure C.E (ora C w) I e) := by
  unfold toCnstrWhenStructureM toCnstrWhenStructure
  cases hc : (!C.E.nonRecStruct I || isConstructorApp C.E e)
  · simp only [Bool.false_eq_true, ite_false]; rfl
  · simp only [ite_true]

theorem prepMajorM_pure (C : Cfg) (w : Expr → Expr) (rv : RecVal) (m : Expr) :
    prepMajorM C (fun x => some (w x)) rv m = some (prepMajor C.E (ora C w) rv m) := by
  unfold prepMajorM
  rw [kStepM_pure]
  show afterWhnfM C (fun x => some (w x)) rv (w (kStep C.E (ora C w) rv m)) =
    some (match w (kStep C.E (ora C w) rv m) with
      | .lit v => natLitToConstructor v
      | x => toCnstrWhenStructure C.E (ora C w) rv.majorInduct x)
  generalize w (kStep C.E (ora C w) rv m) = x
  cases x <;> first | rfl | exact toCnstrWhenStructureM_pure C w _ _

theorem reduceRecM_pure (C : Cfg) (w : Expr → Expr) (e : Expr) :
    reduceRecM C (fun x => some (w x)) e = some (reduceRec C.E (ora C w) e) := by
  unfold reduceRecM reduceRec
  cases getAppFn e with
  | const n ls =>
    dsimp only
    cases C.E.recursor n with
    | none => rfl
    | some rv =>
      dsimp only
      cases nth? (getAppArgs e) rv.majorIdx with
      | none => rfl
      | some m =>
        dsimp only
        rw [prepMajorM_pure]
        dsimp only
        cases getRecRuleFor rv (prepMajor C.E (ora C w) rv m) with
        | none => rfl
        | some rule =>
          dsimp only
          split
          · rfl
          · split <;> rfl
  | _ => rfl

/-- `reduce_nat` reads its `whnf` only at its two arguments. -/
theorem reduceNat2_congr (k : Nat) (G : Gmp) (wb M : Nat) {w₁ w₂ : Expr → Expr} {g a b : Expr}
    (ha : w₁ a = w₂ a) (hb : w₁ b = w₂ b) :
    NatLit.reduceNat2 k G wb M w₁ g a b = NatLit.reduceNat2 k G wb M w₂ g a b := by
  simp only [NatLit.reduceNat2, NatLit.reduceBin, NatLit.reducePow, NatLit.reduceShiftLeft,
    NatLit.reduceShiftr, NatLit.reducePred, ha, hb]

theorem reduceNat_app2 (k : Nat) (G : Gmp) (wb M : Nat) (w : Expr → Expr) {g a b : Expr}
    (hne : ∀ f x, g = .app f x → False) :
    reduceNat k G wb M w (.app (.app g a) b) = NatLit.reduceNat2 k G wb M w g a b := by
  cases g with
  | app f x => exact absurd rfl (hne f x)
  | _ => rfl

theorem reduceNat_app1 (k : Nat) (G : Gmp) (wb M : Nat) (w : Expr → Expr) {f a : Expr}
    (hne : ∀ g x, f = .app g x → False) :
    reduceNat k G wb M w (.app f a) =
      if isConstNamed f natSuccN then NatLit.reduceSucc k G wb M w a else .none := by
  cases f with
  | app g x => exact absurd rfl (hne g x)
  | _ => rfl

theorem reduceNat_not_app (k : Nat) (G : Gmp) (wb M : Nat) (w : Expr → Expr) {e : Expr}
    (hne : ∀ f a, e = .app f a → False) : reduceNat k G wb M w e = .none := by
  cases e with
  | app f a => exact absurd rfl (hne f a)
  | _ => rfl

theorem isConstNamed_self (n : Name) : isConstNamed (.const n []) n = true := by
  simp [isConstNamed]

theorem reduceNatM_pure (C : Cfg) (w : Expr → Expr) (e : Expr) :
    reduceNatM C (fun x => some (w x)) e = some (reduceNat C.k C.G C.wb C.M w e) := by
  unfold reduceNatM
  split
  · rfl
  · rename_i g a b hne
    rw [reduceNat_app2 _ _ _ _ _ hne]
    cases hc : natOps.any (fun n => isConstNamed g n)
    · dsimp only
      rw [NatLit.reduceNat2_head]
      intro n hn hg
      subst hg
      have := List.any_eq_false.1 hc n hn
      rw [isConstNamed_self] at this
      exact this rfl
    · dsimp only
      cases hl : litExt (w a)
      · dsimp only
        rw [NatLit.reduceNat2_none (Or.inl hl)]
      · dsimp only
        rw [reduceNat_app2 _ _ _ _ _ hne]
        refine congrArg some (reduceNat2_congr _ _ _ _ (by simp [eqE_self]) ?_)
        by_cases hab : b = a
        · subst hab; simp [eqE_self]
        · simp [eqE_false hab]
  · rename_i f a _ hne
    rw [reduceNat_app1 _ _ _ _ _ hne]
    cases hc : isConstNamed f natSuccN
    · rfl
    · dsimp only
      rw [reduceNat_app1 _ _ _ _ _ hne, hc]
      rfl
  · rename_i hne
    rw [reduceNat_not_app _ _ _ _ _ hne]

/-- `w` with the answers of `W`, and the identity where `W` aborts. -/
def total (W : Expr → Option Expr) (x : Expr) : Expr := (W x).getD x

theorem ext_total (W : Expr → Option Expr) : Ext W (fun x => some (total W x)) := by
  intro a b h
  simp only [total, h, Option.getD_some]

/-- Whenever the option-monad mirror of `inductive_reduce_rec` answers, it answers what
RecReduce's `reduceRec` does on the values its `whnf` returned. -/
theorem reduceRecM_sound {C : Cfg} {W : Expr → Option Expr} {e : Expr} {o : Option Expr}
    (h : reduceRecM C W e = some o) : o = reduceRec C.E (ora C (total W)) e := by
  have := reduceRecM_mono (ext_total W) h
  rw [reduceRecM_pure] at this
  exact (Option.some.inj this).symm

/-- Whenever the option-monad mirror of `reduce_nat` answers, it answers what NatLit's
`reduceNat` does on the values its `whnf` returned. -/
theorem reduceNatM_sound {C : Cfg} {W : Expr → Option Expr} {e : Expr} {o : Out}
    (h : reduceNatM C W e = some o) : o = reduceNat C.k C.G C.wb C.M (total W) e := by
  have := reduceNatM_mono (ext_total W) h
  rw [reduceNatM_pure] at this
  exact (Option.some.inj this).symm

/-! ## (a) The rules, exactly -/

theorem core_mdata (C : Cfg) (n : Nat) (cr cp : Bool) (x : Expr) :
    whnfCore C (n + 1) cr cp (.mdata x) = whnfCore C n cr cp x := rfl

/-- Zeta: `let` substitutes its value into the body through `instantiate`. -/
theorem core_let (C : Cfg) (n : Nat) (cr cp : Bool) (t v b : Expr) :
    whnfCore C (n + 1) cr cp (.letE t v b) = whnfCore C n cr cp (DeBruijn.instantiate b 0 [v]) := rfl

/-- Zeta of a `let` free variable: its value. -/
theorem core_fvar_let {C : Cfg} {x : Nat} {v : Expr} (n : Nat) (cr cp : Bool)
    (h : C.letVal x = some v) : whnfCore C (n + 1) cr cp (.fvar x) = whnfCore C n cr cp v := by
  simp only [whnfCore, fns, step, coreStep, h]

theorem core_fvar {C : Cfg} {x : Nat} (n : Nat) (cr cp : Bool) (h : C.letVal x = none) :
    whnfCore C (n + 1) cr cp (.fvar x) = some (.fvar x) := by
  simp only [whnfCore, fns, step, coreStep, h]

theorem core_proj (C : Cfg) (n : Nat) (cr cp : Bool) (s : Name) (i : Nat) (c : Expr) :
    whnfCore C (n + 1) cr cp (.proj s i c) =
      match reduceProj C (fns C n) cr cp s i c with
      | none => none
      | some none => some (.proj s i c)
      | some (some m) => whnfCore C n cr cp m := rfl

/-- The projection rule fires exactly when the index fits in `unsigned` and the reduced structure
yields a field. -/
theorem reduceProj_eq_some_some {C : Cfg} {F : Fns} {cr cp : Bool} {s : Name} {i : Nat}
    {c x : Expr} :
    reduceProj C F cr cp s i c = some (some x) ↔
      i ≤ uintMax ∧ ∃ c', projWhnf F cr cp c = some c' ∧ reduceProjCore C c' s i = some (some x) := by
  unfold reduceProj toProjIdx
  cases hi : decide (i ≤ uintMax)
  · have : ¬ i ≤ uintMax := of_decide_eq_false hi
    constructor
    · intro h; cases h
    · rintro ⟨h, _⟩; exact absurd h this
  · have : i ≤ uintMax := of_decide_eq_true hi
    simp only [this, true_and]
    constructor
    · intro h
      split at h
      · cases h
      · rename_i c' hc; exact ⟨c', hc, h⟩
    · rintro ⟨c', hc, h⟩
      rw [hc]; exact h

theorem nth?_append_length {α : Type} : ∀ (ps fs : List α) (i : Nat),
    nth? (ps ++ fs) (ps.length + i) = nth? fs i
  | [], fs, i => by rw [List.nil_append, List.length_nil, Nat.zero_add]
  | p :: ps, fs, i => by
      rw [List.cons_append, List.length_cons, Nat.add_right_comm]
      exact nth?_append_length ps fs i

/-- `reduce_proj_core` yields a field exactly when the head is a constructor of the projection's
structure, and the field is argument `nparams + idx`. -/
theorem reduceProjCore_eq_some_iff {C : Cfg} {c : Expr} {s : Name} {i : Nat} {x : Expr} :
    reduceProjCore C c s i = some (some x) ↔
      ∃ n us ci np, getAppFn c = .const n us ∧ C.find n = some ci ∧ ci.kind = .ctor s np ∧
        nth? (getAppArgs c) (np + i) = some x := by
  unfold reduceProjCore
  constructor
  · intro h
    split at h
    · rename_i n us hf
      split at h
      · cases h
      · rename_i ci hci
        split at h
        · rename_i I np hk
          split at h
          · rename_i hI
            subst hI
            exact ⟨n, us, ci, np, hf, hci, hk, Option.some.inj h⟩
          · cases h
        · cases h
    · cases h
  · rintro ⟨n, us, ci, np, hf, hci, hk, hx⟩
    rw [hf]
    dsimp only
    rw [hci]
    dsimp only
    rw [hk]
    dsimp only
    rw [RecReduce.ite_pos' rfl, hx]

/-- On a constructor application `c ps fs` with `|ps| = nparams`, the projection takes the
`idx`-th field. -/
theorem reduceProjCore_ctorApp {C : Cfg} {n s : Name} {us : List Level} {ci : ConstInfo}
    {np i : Nat} {ps fs : List Expr} {x : Expr} (hf : C.find n = some ci)
    (hk : ci.kind = .ctor s np) (hps : ps.length = np) (hx : nth? fs i = some x) :
    reduceProjCore C (mkAppN (.const n us) (ps ++ fs)) s i = some (some x) := by
  refine reduceProjCore_eq_some_iff.2 ⟨n, us, ci, np, getAppFn_mkAppN _ _, hf, hk, ?_⟩
  rw [getAppArgs_mkAppN, ← hps]
  show nth? ([] ++ (ps ++ fs)) (ps.length + i) = some x
  rw [List.nil_append, nth?_append_length, hx]

/-- A constructor of another inductive is never projected. -/
theorem reduceProjCore_other {C : Cfg} {n s I : Name} {us : List Level} {ci : ConstInfo}
    {np i : Nat} {as : List Expr} (hf : C.find n = some ci) (hk : ci.kind = .ctor I np)
    (hI : I ≠ s) : reduceProjCore C (mkAppN (.const n us) as) s i = some none := by
  unfold reduceProjCore
  simp only [getAppFn_mkAppN, getAppFn, hf, hk, hI, ite_false]

theorem getAppArgs_ne_nil {f a : Expr} : getAppArgs (.app f a) ≠ [] := by
  show getAppArgs f ++ [a] ≠ []
  intro h
  cases hf : getAppArgs f <;> rw [hf] at h <;> cases h

/-- Beta: when the head reduces to a lambda, the result is `whnf_core` of the beta step. -/
theorem core_beta {C : Cfg} {n : Nat} {cr cp : Bool} {g a f : Expr}
    (hf : whnfCore C n cr cp (getAppFn (.app g a)) = some f) (hl : isLam f = true) :
    whnfCore C (n + 1) cr cp (.app g a) = whnfCore C n cr cp (beta f (getAppArgs (.app g a))) := by
  show (match (fns C n).core cr cp (getAppFn (.app g a)) with
    | none => none | some f => coreApp C (fns C n) cr cp (.app g a) f) = _
  unfold whnfCore at hf
  rw [hf]
  dsimp only
  unfold coreApp
  rw [hl]
  rfl

/-- Iota and quotient reduction: when the head is already normal and not a lambda, the result is
`whnf_core` of what `reduce_recursor` returns. -/
theorem core_iota {C : Cfg} {n : Nat} {cr cp : Bool} {g a r : Expr}
    (hf : whnfCore C n cr cp (getAppFn (.app g a)) = some (getAppFn (.app g a)))
    (hl : isLam (getAppFn (.app g a)) = false)
    (hr : reduceRecursor C (fns C n) cr cp (.app g a) = some (some r)) :
    whnfCore C (n + 1) cr cp (.app g a) = whnfCore C n cr cp r := by
  show (match (fns C n).core cr cp (getAppFn (.app g a)) with
    | none => none | some f => coreApp C (fns C n) cr cp (.app g a) f) = _
  unfold whnfCore at hf
  rw [hf]
  dsimp only
  unfold coreApp
  rw [hl]
  dsimp only
  rw [eqE_self]
  dsimp only
  rw [hr]
  rfl

/-- Stuck: the head normal, not a lambda, and no recursor or quotient rule: the term itself. -/
theorem core_stuck {C : Cfg} {n : Nat} {cr cp : Bool} {g a : Expr}
    (hf : whnfCore C n cr cp (getAppFn (.app g a)) = some (getAppFn (.app g a)))
    (hl : isLam (getAppFn (.app g a)) = false)
    (hr : reduceRecursor C (fns C n) cr cp (.app g a) = some none) :
    whnfCore C (n + 1) cr cp (.app g a) = some (.app g a) := by
  show (match (fns C n).core cr cp (getAppFn (.app g a)) with
    | none => none | some f => coreApp C (fns C n) cr cp (.app g a) f) = _
  unfold whnfCore at hf
  rw [hf]
  dsimp only
  unfold coreApp
  rw [hl]
  dsimp only
  rw [eqE_self]
  dsimp only
  rw [hr]

/-- Head reduction: when the head reduces to another term that is not a lambda, the result is
`whnf_core` of the new head applied to the same arguments. -/
theorem core_head {C : Cfg} {n : Nat} {cr cp : Bool} {g a f : Expr}
    (hf : whnfCore C n cr cp (getAppFn (.app g a)) = some f) (hl : isLam f = false)
    (hne : f ≠ getAppFn (.app g a)) :
    whnfCore C (n + 1) cr cp (.app g a) = whnfCore C n cr cp (mkAppN f (getAppArgs (.app g a))) := by
  show (match (fns C n).core cr cp (getAppFn (.app g a)) with
    | none => none | some f => coreApp C (fns C n) cr cp (.app g a) f) = _
  unfold whnfCore at hf
  rw [hf]
  dsimp only
  unfold coreApp
  rw [hl]
  dsimp only
  rw [eqE_false hne]
  rfl

/-! ### Beta, on a run of lambdas -/

/-- Beta takes as many leading lambdas as there are arguments, or all of them: the body is
instantiated with the consumed arguments in reverse (the last one for bound variable 0), and the
remaining arguments are re-applied (TB-K-DEBRUIJN, `betaStep_lams`). -/
theorem beta_lams (t : Expr) (ts : List Expr) (body : Expr) (pre post : List Expr)
    (hlen : pre.length = ts.length + 1) (hstop : post = [] ∨ DeBruijn.isLam body = false) :
    beta (DeBruijn.lams (t :: ts) body) (pre ++ post) =
      mkAppN (DeBruijn.instantiate body 0 pre.reverse) post :=
  DeBruijn.betaStep_lams t ts body pre post hlen hstop

/-- The same, as one-argument beta steps of the substitution semantics (`betaStep_betaSeq`). -/
theorem beta_seq (t : Expr) (ts : List Expr) (body : Expr) (pre post : List Expr)
    (hlen : pre.length = ts.length + 1) (hstop : post = [] ∨ DeBruijn.isLam body = false) :
    beta (DeBruijn.lams (t :: ts) body) (pre ++ post) =
      mkAppN (DeBruijn.betaSeq (DeBruijn.lams (t :: ts) body) pre) post :=
  DeBruijn.betaStep_betaSeq t ts body pre post hlen hstop

/-- Zeta substitutes the value for bound variable 0 of the body (TB-K-DEBRUIJN,
`instantiate_zero`). -/
theorem zeta_subst (v b : Expr) :
    DeBruijn.instantiate b 0 [v] = DeBruijn.subst (DeBruijn.scons [v] .bvar) b :=
  DeBruijn.instantiate_zero b [v]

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

theorem Steps.trans {C : Cfg} {F : Fns} {cr cp : Bool} {a b c : Expr}
    (h₁ : Steps C F cr cp a b) (h₂ : Steps C F cr cp b c) : Steps C F cr cp a c := by
  induction h₁ with
  | refl => exact h₂
  | cons s _ ih => exact .cons s (ih h₂)

theorem Steps.single {C : Cfg} {F : Fns} {cr cp : Bool} {a b : Expr} (h : Rule C F cr cp a b) :
    Steps C F cr cp a b := .cons (.rule h) (.refl _)

theorem Rule.mono {C : Cfg} {F G : Fns} (hFG : F.Le G) {cr cp : Bool} {a b : Expr}
    (h : Rule C F cr cp a b) : Rule C G cr cp a b := by
  cases h with
  | mdata _ => exact .mdata _
  | zeta _ _ _ => exact .zeta _ _ _
  | fvar hv => exact .fvar hv
  | proj hp => exact .proj (reduceProj_mono hFG hp)
  | beta happ hl => exact .beta happ hl
  | iota happ hf hl hr => exact .iota happ (hFG.core _ _ _ _ hf) hl (reduceRecursor_mono hFG hr)

theorem Step.mono {C : Cfg} {F G : Fns} (hFG : F.Le G) {cr cp : Bool} {a b : Expr}
    (h : Step C F cr cp a b) : Step C G cr cp a b := by
  induction h with
  | rule h => exact .rule (h.mono hFG)
  | appFn a _ ih => exact .appFn a ih

theorem Steps.mono {C : Cfg} {F G : Fns} (hFG : F.Le G) {cr cp : Bool} {a b : Expr}
    (h : Steps C F cr cp a b) : Steps C G cr cp a b := by
  induction h with
  | refl e => exact .refl e
  | cons s _ ih => exact .cons (s.mono hFG) ih

theorem Steps.appFn {C : Cfg} {F : Fns} {cr cp : Bool} {f f' : Expr} (a : Expr)
    (h : Steps C F cr cp f f') : Steps C F cr cp (.app f a) (.app f' a) := by
  induction h with
  | refl e => exact .refl _
  | cons s _ ih => exact .cons (.appFn a s) ih

theorem Steps.mkAppN {C : Cfg} {F : Fns} {cr cp : Bool} :
    ∀ {f f' : Expr} (as : List Expr), Steps C F cr cp f f' →
      Steps C F cr cp (mkAppN f as) (mkAppN f' as)
  | _, _, [], h => h
  | _, _, a :: as, h => Steps.mkAppN as (h.appFn a)

theorem getAppFn_lam {f : Expr} (h : isLam f = true) : getAppFn f = f := by
  cases f <;> first | rfl | cases h

theorem getAppArgs_lam {f : Expr} (h : isLam f = true) : getAppArgs f = [] := by
  cases f <;> first | rfl | cases h

theorem mkAppN_isApp (f : Expr) : ∀ {as : List Expr}, as ≠ [] → ∃ g a, mkAppN f as = .app g a
  | [], h => absurd rfl h
  | [a], _ => ⟨f, a, rfl⟩
  | a :: b :: as, _ => mkAppN_isApp (.app f a) (as := b :: as) (fun h => by cases h)

/-- From an answer of `whnf_core` at fuel `n` one level down. -/
theorem fns_core_succ {C : Cfg} {n : Nat} {cr cp : Bool} {e r : Expr}
    (h : (fns C (n + 1)).core cr cp e = some r) : coreStep C (fns C n) cr cp e = some r := h

/-- (a) Every answer of `whnf_core` is reached from its input by a chain of the documented rules,
each with its inner calls at the same fuel. -/
theorem core_steps (C : Cfg) : ∀ (n : Nat) {cr cp : Bool} {e r : Expr},
    whnfCore C n cr cp e = some r → Steps C (fns C n) cr cp e r
  | 0, _, _, _, _, h => nomatch h
  | n + 1, cr, cp, e, r, h => by
      have le := fns_le_succ C n
      have hrec : ∀ {x y : Expr}, (fns C n).core cr cp x = some y →
          Steps C (fns C (n + 1)) cr cp x y :=
        fun hxy => (core_steps C n hxy).mono le
      replace h := fns_core_succ h
      unfold coreStep at h
      split at h
      · exact .cons (.rule (.mdata _)) (hrec h)
      · split at h
        · rename_i v hv; exact .cons (.rule (.fvar hv)) (hrec h)
        · cases h; exact .refl _
      · split at h
        · cases h
        · cases h; exact .refl _
        · rename_i hp; exact .cons (.rule (.proj (reduceProj_mono le hp))) (hrec h)
      · rename_i g a
        split at h
        · cases h
        · rename_i f hf
          have hhead : Steps C (fns C (n + 1)) cr cp (.app g a) (mkAppN f (getAppArgs (.app g a))) := by
            have := (hrec hf).mkAppN (getAppArgs (.app g a))
            rwa [mkAppN_getApp] at this
          unfold coreApp at h
          split at h
          · rename_i hl
            obtain ⟨g', a', hga⟩ := mkAppN_isApp f (getAppArgs_ne_nil (f := g) (a := a))
            have hb : Rule C (fns C (n + 1)) cr cp (mkAppN f (getAppArgs (.app g a)))
                (beta f (getAppArgs (.app g a))) := by
              have := Rule.beta (C := C) (F := fns C (n + 1)) (cr := cr) (cp := cp)
                (e := mkAppN f (getAppArgs (.app g a))) ⟨g', a', hga⟩
                (by rw [getAppFn_mkAppN, getAppFn_lam hl]; exact hl)
              rwa [getAppFn_mkAppN, getAppArgs_mkAppN, getAppFn_lam hl, getAppArgs_lam hl,
                List.nil_append] at this
            exact hhead.trans (.cons (.rule hb) (hrec h))
          · rename_i hl
            split at h
            · rename_i hdec
              have hfe : f = getAppFn (.app g a) := eqE_iff.1 hdec
              subst hfe
              split at h
              · cases h
              · cases h; exact .refl _
              · rename_i r' hr
                exact .cons (.rule (.iota ⟨g, a, rfl⟩ ((fns_le_succ C n).core _ _ _ _ hf) hl
                  (reduceRecursor_mono le hr))) (hrec h)
            · exact hhead.trans (hrec h)
      · exact .cons (.rule (.zeta _ _ _)) (hrec h)
      · cases h; exact .refl _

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

theorem CoreNF.mono {C : Cfg} {F G : Fns} (hFG : F.Le G) {cr cp : Bool} {r : Expr}
    (h : CoreNF C F cr cp r) : CoreNF C G cr cp r := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨h1, h2, h3, fun s i c hr => reduceProj_mono hFG (h4 s i c hr), fun f a hr => ?_⟩
  obtain ⟨hf, hl, hrr⟩ := h5 f a hr
  exact ⟨hFG.core _ _ _ _ hf, hl, reduceRecursor_mono hFG hrr⟩

/-- A term that is not metadata, a `let`, a free variable, a projection or an application is
normal. -/
theorem CoreNF.of_atom {C : Cfg} {F : Fns} {cr cp : Bool} {r : Expr}
    (h1 : ∀ x, r ≠ .mdata x) (h2 : ∀ t v b, r ≠ .letE t v b) (h3 : ∀ x, r ≠ .fvar x)
    (h4 : ∀ s i c, r ≠ .proj s i c) (h5 : ∀ f a, r ≠ .app f a) : CoreNF C F cr cp r :=
  ⟨h1, h2, fun x hx => absurd hx (h3 x), fun s i c hx => absurd hx (h4 s i c),
    fun f a hx => absurd hx (h5 f a)⟩

/-- (c) When `whnf_core` answers, no core rule applies at the top of the answer. -/
theorem core_nf (C : Cfg) : ∀ (n : Nat) {cr cp : Bool} {e r : Expr},
    whnfCore C n cr cp e = some r → CoreNF C (fns C n) cr cp r
  | 0, _, _, _, _, h => nomatch h
  | n + 1, cr, cp, e, r, h => by
      have le := fns_le_succ C n
      have hrec : ∀ {x y : Expr}, (fns C n).core cr cp x = some y →
          CoreNF C (fns C (n + 1)) cr cp y :=
        fun hxy => (core_nf C n hxy).mono le
      replace h := fns_core_succ h
      unfold coreStep at h
      split at h
      · exact hrec h
      · split at h
        · exact hrec h
        · rename_i x hx
          cases h
          refine ⟨fun _ h => Expr.noConfusion h, fun _ _ _ h => Expr.noConfusion h, ?_,
            fun _ _ _ h => Expr.noConfusion h, fun _ _ h => Expr.noConfusion h⟩
          intro y hy
          cases hy
          exact hx
      · split at h
        · cases h
        · rename_i s i c hp
          cases h
          refine ⟨fun _ h => Expr.noConfusion h, fun _ _ _ h => Expr.noConfusion h,
            fun _ h => Expr.noConfusion h, ?_, fun _ _ h => Expr.noConfusion h⟩
          intro s' i' c' hc
          cases hc
          exact reduceProj_mono le hp
        · exact hrec h
      · rename_i g a
        split at h
        · cases h
        · rename_i f hf
          unfold coreApp at h
          split at h
          · exact hrec h
          · rename_i hl
            split at h
            · rename_i hdec
              have hfe : f = getAppFn (.app g a) := eqE_iff.1 hdec
              subst hfe
              split at h
              · cases h
              · rename_i hr
                cases h
                refine ⟨fun _ h => Expr.noConfusion h, fun _ _ _ h => Expr.noConfusion h,
                  fun _ h => Expr.noConfusion h, fun _ _ _ h => Expr.noConfusion h, ?_⟩
                intro _ _ _
                exact ⟨le.core _ _ _ _ hf, hl, reduceRecursor_mono le hr⟩
              · exact hrec h
            · exact hrec h
      · exact hrec h
      · rename_i hm hf hp ha hl
        cases h
        exact CoreNF.of_atom (fun x hx => hm x hx) (fun t v b hx => hl t v b hx)
          (fun x hx => hf x hx) (fun s i c hx => hp s i c hx) (fun f a hx => ha f a hx)

/-- A normal term admits no rule at its top. -/
theorem CoreNF.no_rule {C : Cfg} {F : Fns} {cr cp : Bool} {r : Expr} (h : CoreNF C F cr cp r) :
    ∀ r', ¬ Rule C F cr cp r r' := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  intro r' hr
  cases hr with
  | mdata _ => exact h1 _ rfl
  | zeta _ _ _ => exact h2 _ _ _ rfl
  | fvar hv => rw [h3 _ rfl] at hv; cases hv
  | proj hp => rw [h4 _ _ _ rfl] at hp; cases hp
  | beta happ hl =>
    obtain ⟨f, a, he⟩ := happ
    rw [(h5 f a he).2.1] at hl; cases hl
  | iota happ _ _ hr =>
    obtain ⟨f, a, he⟩ := happ
    rw [(h5 f a he).2.2] at hr; cases hr

theorem getAppFn_getAppFn : ∀ e : Expr, getAppFn (getAppFn e) = getAppFn e
  | .app f _ => getAppFn_getAppFn f
  | .bvar _ | .fvar _ | .sort _ | .const _ _ | .lam _ _ | .pi _ _ | .letE _ _ _ | .lit _
  | .mdata _ | .proj _ _ _ => rfl

/-- (c) When `whnf_core` answers, no rule applies at the top of the answer, nor at its head. -/
theorem core_normal (C : Cfg) (n : Nat) {cr cp : Bool} {e r : Expr}
    (h : whnfCore C n cr cp e = some r) :
    (∀ r', ¬ Rule C (fns C n) cr cp r r') ∧ (∀ r', ¬ Rule C (fns C n) cr cp (getAppFn r) r') := by
  have hnf := core_nf C n h
  refine ⟨hnf.no_rule, ?_⟩
  cases r with
  | app f a =>
    have hh := (hnf.2.2.2.2 f a rfl).1
    exact (core_nf C n hh).no_rule
  | _ => exact hnf.no_rule

/-! ### `whnf` -/

/-- What `reduce_nat` returns: a literal or a `Bool` constructor. -/
def NatShape (v : Expr) : Prop := (∃ n, v = .lit n) ∨ (∃ b, v = boolExpr b)

section Shape
variable {k : Nat} {G : Gmp} {wb M : Nat} {w : Expr → Expr} {a b g v : Expr}

theorem reduceBin_shape {op : NatLit.Obj → NatLit.Obj → NatLit.Obj} {chk : Bool}
    (h : NatLit.reduceBin k G wb M w op chk a b = .val v) : ∃ n, v = .lit n := by
  unfold NatLit.reduceBin at h
  split at h
  · split at h
    · cases h
    · cases h; exact ⟨_, rfl⟩
  · cases h

theorem reduceShiftr_shape (h : NatLit.reduceShiftr k G w a b = .val v) : ∃ n, v = .lit n := by
  unfold NatLit.reduceShiftr at h
  split at h
  · split at h
    · cases h; exact ⟨_, rfl⟩
    · cases h
  · cases h

theorem runShiftl_shape {x s : NatLit.Obj} (h : NatLit.runShiftl k G x s = .val v) :
    ∃ n, v = .lit n := by
  unfold NatLit.runShiftl at h
  split at h
  · cases h; exact ⟨_, rfl⟩
  · cases h

theorem reducePow_shape (h : NatLit.reducePow k G wb M w a b = .val v) : ∃ n, v = .lit n := by
  unfold NatLit.reducePow at h
  split at h
  · split at h
    · cases h
    · split at h
      · cases h
      · split at h
        · cases h; exact ⟨_, rfl⟩
        · cases h
  · cases h

theorem reduceShiftLeft_shape (h : NatLit.reduceShiftLeft k G wb M w a b = .val v) :
    ∃ n, v = .lit n := by
  unfold NatLit.reduceShiftLeft at h
  split at h
  · split at h
    · exact runShiftl_shape h
    · split at h
      · cases h
      · split at h
        · cases h
        · exact runShiftl_shape h
  · cases h

theorem reducePred_shape {p : NatLit.Obj → NatLit.Obj → Bool}
    (h : NatLit.reducePred k w p a b = .val v) : ∃ c, v = boolExpr c := by
  unfold NatLit.reducePred at h
  split at h
  · cases h; exact ⟨_, rfl⟩
  · cases h

theorem reduceSucc_shape (h : NatLit.reduceSucc k G wb M w a = .val v) : ∃ n, v = .lit n := by
  unfold NatLit.reduceSucc at h
  split at h
  · split at h
    · cases h
    · cases h; exact ⟨_, rfl⟩
  · cases h

/-- Every value the outcome carries has the shape of a `reduce_nat` result. -/
def OutGood (o : Out) : Prop := ∀ v, o = .val v → NatShape v

theorem ite_good {c : Prop} [Decidable c] {x y : Out} (hx : OutGood x) (hy : OutGood y) :
    OutGood (if c then x else y) := by
  by_cases hc : c
  · rw [RecReduce.ite_pos' hc]; exact hx
  · rw [RecReduce.ite_neg' hc]; exact hy

theorem reduceNat2_shape (h : NatLit.reduceNat2 k G wb M w g a b = .val v) : NatShape v := by
  have hg : OutGood (NatLit.reduceNat2 k G wb M w g a b) := by
    unfold NatLit.reduceNat2
    repeat (first
      | refine ite_good ?_ ?_
      | exact fun _ h => Or.inl (reduceBin_shape h)
      | exact fun _ h => Or.inl (reducePow_shape h)
      | exact fun _ h => Or.inl (reduceShiftLeft_shape h)
      | exact fun _ h => Or.inl (reduceShiftr_shape h)
      | exact fun _ h => Or.inr (reducePred_shape h)
      | exact fun _ h => nomatch h)
  exact hg v h

theorem reduceNat_shape {e : Expr} (h : reduceNat k G wb M w e = .val v) : NatShape v := by
  unfold reduceNat at h
  split at h
  · cases h
  · exact reduceNat2_shape h
  · split at h
    · exact Or.inl (reduceSucc_shape h)
    · cases h
  · cases h

end Shape

/-- No rule of `whnf` applies to `r`: no core rule (with both cheap flags off), no `Nat` literal
rule, no delta. -/
def WhnfNF (C : Cfg) (F : Fns) (r : Expr) : Prop :=
  CoreNF C F false false r ∧ reduceNatM C F.whnf r = some .none ∧ unfoldDefinition C r = none

theorem WhnfNF.mono {C : Cfg} {F G : Fns} (hFG : F.Le G) {r : Expr} (h : WhnfNF C F r) :
    WhnfNF C G r :=
  ⟨h.1.mono hFG, reduceNatM_mono hFG.whnf h.2.1, h.2.2⟩

/-- `Bool.true` and `Bool.false` are not unfolded (they are constructors). -/
def BoolCtors (C : Cfg) : Prop := ∀ b, isDelta C (boolExpr b) = none

theorem whnfNF_lit (C : Cfg) (F : Fns) (n : Nat) : WhnfNF C F (.lit n) :=
  ⟨CoreNF.of_atom (fun _ h => Expr.noConfusion h) (fun _ _ _ h => Expr.noConfusion h)
    (fun _ h => Expr.noConfusion h) (fun _ _ _ h => Expr.noConfusion h)
    (fun _ _ h => Expr.noConfusion h), rfl, rfl⟩

theorem whnfNF_bool {C : Cfg} (hb : BoolCtors C) (F : Fns) (c : Bool) : WhnfNF C F (boolExpr c) := by
  have hd := hb c
  refine ⟨?_, ?_, ?_⟩
  · cases c <;>
    exact CoreNF.of_atom (fun _ h => Expr.noConfusion h) (fun _ _ _ h => Expr.noConfusion h)
      (fun _ h => Expr.noConfusion h) (fun _ _ _ h => Expr.noConfusion h)
      (fun _ _ h => Expr.noConfusion h)
  · cases c <;> rfl
  · cases c
    · have hd' : isDelta C (.const ["Bool", "false"] []) = none := hd
      show unfoldCore C (.const ["Bool", "false"] []) = none
      simp only [unfoldCore, hd']
    · have hd' : isDelta C (.const ["Bool", "true"] []) = none := hd
      show unfoldCore C (.const ["Bool", "true"] []) = none
      simp only [unfoldCore, hd']

theorem whnfNF_atom {C : Cfg} {F : Fns} {r : Expr} (h1 : ∀ x, r ≠ .mdata x)
    (h2 : ∀ t v b, r ≠ .letE t v b) (h3 : ∀ x, r ≠ .fvar x) (h4 : ∀ s i c, r ≠ .proj s i c)
    (h5 : ∀ f a, r ≠ .app f a) (h6 : ∀ n ls, r ≠ .const n ls) : WhnfNF C F r := by
  refine ⟨CoreNF.of_atom h1 h2 h3 h4 h5, ?_, ?_⟩
  · cases r with
    | app f a => exact absurd rfl (h5 f a)
    | _ => rfl
  · cases r with
    | app f a => exact absurd rfl (h5 f a)
    | const n ls => exact absurd rfl (h6 n ls)
    | _ => rfl

/-- (c) When `whnf` (or its loop) answers, neither a core rule, nor `reduce_nat`, nor delta
applies to the answer, provided `Bool.true` and `Bool.false` are not definitions. -/
theorem whnf_nf_loop (C : Cfg) (hb : BoolCtors C) : ∀ n : Nat,
    (∀ {e r : Expr}, (fns C n).whnf e = some r → WhnfNF C (fns C n) r) ∧
    (∀ {t r : Expr}, (fns C n).loop t = some r → WhnfNF C (fns C n) r)
  | 0 => ⟨fun h => (nomatch h), fun h => (nomatch h)⟩
  | n + 1 => by
      have le := fns_le_succ C n
      have ih := whnf_nf_loop C hb n
      refine ⟨fun {e r} h => ?_, fun {t r} h => ?_⟩
      · change whnfStep C (fns C n) e = some r at h
        unfold whnfStep at h
        split at h
        · cases h
          exact whnfNF_atom (fun _ h => Expr.noConfusion h) (fun _ _ _ h => Expr.noConfusion h)
            (fun _ h => Expr.noConfusion h) (fun _ _ _ h => Expr.noConfusion h)
            (fun _ _ h => Expr.noConfusion h) (fun _ _ h => Expr.noConfusion h)
        · cases h
          exact whnfNF_atom (fun _ h => Expr.noConfusion h) (fun _ _ _ h => Expr.noConfusion h)
            (fun _ h => Expr.noConfusion h) (fun _ _ _ h => Expr.noConfusion h)
            (fun _ _ h => Expr.noConfusion h) (fun _ _ h => Expr.noConfusion h)
        · cases h
          exact whnfNF_atom (fun _ h => Expr.noConfusion h) (fun _ _ _ h => Expr.noConfusion h)
            (fun _ h => Expr.noConfusion h) (fun _ _ _ h => Expr.noConfusion h)
            (fun _ _ h => Expr.noConfusion h) (fun _ _ h => Expr.noConfusion h)
        · cases h; exact whnfNF_lit C _ _
        · exact (ih.1 h).mono le
        · split at h
          · exact (ih.2 h).mono le
          · rename_i x _ hx
            cases h
            have hc : CoreNF C (fns C (n + 1)) false false (.fvar x) := by
              refine ⟨fun _ h => Expr.noConfusion h, fun _ _ _ h => Expr.noConfusion h, ?_,
                fun _ _ _ h => Expr.noConfusion h, fun _ _ h => Expr.noConfusion h⟩
              intro y hy; cases hy; exact hx
            exact ⟨hc, rfl, rfl⟩
        · exact (ih.2 h).mono le
      · change loopStep C (fns C n) t = some r at h
        unfold loopStep at h
        split at h
        · cases h
        · rename_i t₁ ht
          have hnf : CoreNF C (fns C (n + 1)) false false t₁ := (core_nf C n ht).mono le
          split at h
          · rename_i v hv
            cases h
            rcases reduceNat_shape (reduceNatM_sound hv).symm with ⟨m, rfl⟩ | ⟨c, rfl⟩
            · exact whnfNF_lit C _ m
            · exact whnfNF_bool hb _ c
          · rename_i hv
            split at h
            · exact (ih.2 h).mono le
            · rename_i hu
              cases h
              exact ⟨hnf, reduceNatM_mono le.whnf hv, hu⟩
          · cases h

/-- (c) When `whnf` answers, no rule applies to the answer. -/
theorem whnf_nf (C : Cfg) (hb : BoolCtors C) {n : Nat} {e r : Expr} (h : whnf C n e = some r) :
    WhnfNF C (fns C n) r :=
  (whnf_nf_loop C hb n).1 h

/-! ## (b) Delta -/

theorem Kind.hasValue_iff (k : Kind) :
    k.hasValue = true ↔ (∃ v h, k = .defn v h) ∨ (∃ v, k = .thm v) := by
  cases k with
  | defn v h => exact ⟨fun _ => Or.inl ⟨v, h, rfl⟩, fun _ => rfl⟩
  | thm v => exact ⟨fun _ => Or.inr ⟨v, rfl⟩, fun _ => rfl⟩
  | _ =>
    refine ⟨fun h => (nomatch h), ?_⟩
    rintro (⟨_, _, h⟩ | ⟨_, h⟩) <;> cases h

theorem unfoldCore_eq_some_iff {C : Cfg} {x r : Expr} :
    unfoldCore C x = some r ↔ ∃ n ls ci, x = .const n ls ∧ C.find n = some ci ∧
      ci.kind.hasValue = true ∧ ls.length = ci.lparams.length ∧ r = instantiateValue ci ls := by
  constructor
  · intro h
    unfold unfoldCore at h
    split at h
    · rename_i n ls
      split at h
      · rename_i ci hd
        cases h
        unfold isDelta at hd
        simp only [getAppFn] at hd
        split at hd
        · rename_i ci' hf
          split at hd
          · rename_i hc
            cases hd
            simp only [Bool.and_eq_true, beq_iff_eq] at hc
            exact ⟨n, ls, ci, rfl, hf, hc.1, hc.2, rfl⟩
          · cases hd
        · cases hd
      · cases h
    · cases h
  · rintro ⟨n, ls, ci, rfl, hf, hv, hl, rfl⟩
    simp only [unfoldCore, isDelta, getAppFn, hf, hv, hl, beq_self_eq_true, Bool.and_self,
      ite_true]

/-- (b) Delta unfolds exactly a head constant that the environment gives a value (a definition
or a theorem) with the right number of universe levels: its value, instantiated at those levels,
applied to the same arguments. -/
theorem unfold_eq_some_iff {C : Cfg} {e r : Expr} :
    unfoldDefinition C e = some r ↔ ∃ n ls ci, getAppFn e = .const n ls ∧ C.find n = some ci ∧
      ci.kind.hasValue = true ∧ ls.length = ci.lparams.length ∧
      r = mkAppN (instantiateValue ci ls) (getAppArgs e) := by
  cases e with
  | app f a =>
    show (unfoldCore C (getAppFn (.app f a))).map (fun g => mkAppN g (getAppArgs (.app f a))) =
      some r ↔ _
    constructor
    · intro h
      cases hu : unfoldCore C (getAppFn (.app f a)) with
      | none => rw [hu] at h; cases h
      | some g =>
        rw [hu] at h
        cases h
        obtain ⟨n, ls, ci, hx, hf, hv, hl, rfl⟩ := unfoldCore_eq_some_iff.1 hu
        exact ⟨n, ls, ci, hx, hf, hv, hl, rfl⟩
    · rintro ⟨n, ls, ci, hx, hf, hv, hl, rfl⟩
      rw [unfoldCore_eq_some_iff.2 ⟨n, ls, ci, hx, hf, hv, hl, rfl⟩]
      rfl
  | const n ls =>
    show unfoldCore C (.const n ls) = some r ↔ _
    rw [unfoldCore_eq_some_iff]
    constructor
    · rintro ⟨n', ls', ci, hx, hf, hv, hl, rfl⟩
      cases hx
      exact ⟨n, ls, ci, rfl, hf, hv, hl, rfl⟩
    · rintro ⟨n', ls', ci, hx, hf, hv, hl, rfl⟩
      cases hx
      exact ⟨n, ls, ci, rfl, hf, hv, hl, rfl⟩
  | _ =>
    constructor
    · intro h; cases h
    · rintro ⟨_, _, _, hx, _⟩; cases hx

/-- (b) What delta unfolds is a definition or a theorem. -/
theorem unfold_kind {C : Cfg} {e r : Expr} (h : unfoldDefinition C e = some r) :
    ∃ n ls ci, getAppFn e = .const n ls ∧ C.find n = some ci ∧
      ((∃ v hs, ci.kind = .defn v hs) ∨ (∃ v, ci.kind = .thm v)) := by
  obtain ⟨n, ls, ci, hx, hf, hv, _⟩ := unfold_eq_some_iff.1 h
  exact ⟨n, ls, ci, hx, hf, (Kind.hasValue_iff _).1 hv⟩

/-- (b) A constant without a value (an opaque constant, an axiom, an inductive type, a
constructor, a recursor, a quotient constant) is never unfolded. -/
theorem unfold_noValue {C : Cfg} {e : Expr} {n : Name} {ls : List Level} {ci : ConstInfo}
    (he : getAppFn e = .const n ls) (hf : C.find n = some ci) (hv : ci.kind.hasValue = false) :
    unfoldDefinition C e = none := by
  cases hu : unfoldDefinition C e with
  | none => rfl
  | some r =>
    obtain ⟨n', ls', ci', hx, hf', hv', _⟩ := unfold_eq_some_iff.1 hu
    rw [he] at hx
    cases hx
    rw [hf] at hf'
    cases hf'
    rw [hv] at hv'
    cases hv'

/-- (b) In particular an `opaque` constant is never unfolded, though it has a value. -/
theorem unfold_opaque {C : Cfg} {e v : Expr} {n : Name} {ls : List Level} {ps : List Nat}
    (he : getAppFn e = .const n ls) (hf : C.find n = some ⟨ps, .opaq v⟩) :
    unfoldDefinition C e = none :=
  unfold_noValue he hf rfl

theorem unfold_axiom {C : Cfg} {e : Expr} {n : Name} {ls : List Level} {ps : List Nat}
    (he : getAppFn e = .const n ls) (hf : C.find n = some ⟨ps, .axiom⟩) :
    unfoldDefinition C e = none :=
  unfold_noValue he hf rfl

theorem lookup_nil (n : Nat) : LevelInst.lookup n [] [] = none := rfl

theorem instT_nil : ∀ l : Level, instT [] [] l = none
  | .zero => rfl
  | .param _ => rfl
  | .succ a => by simp only [instT, instT_nil a, Option.map_none]
  | .max a b => by simp only [instT, instT_nil a, instT_nil b]
  | .imax a b => by simp only [instT, instT_nil a, instT_nil b]

theorem instantiateK_nil (l : Level) : instantiateK [] [] l = l := by
  simp only [instantiateK, instT_nil, Option.getD_none]

theorem map_instantiateK_nil : ∀ us : List Level, us.map (instantiateK [] []) = us
  | [] => rfl
  | u :: us => by rw [List.map_cons, instantiateK_nil, map_instantiateK_nil us]

theorem instLParams_nil : ∀ e : Expr, instLParams [] [] e = e
  | .sort l => by simp only [instLParams, instantiateK_nil]
  | .const n us => by simp only [instLParams, map_instantiateK_nil]
  | .app f a => by simp only [instLParams, instLParams_nil f, instLParams_nil a]
  | .lam t b => by simp only [instLParams, instLParams_nil t, instLParams_nil b]
  | .pi t b => by simp only [instLParams, instLParams_nil t, instLParams_nil b]
  | .letE t v b => by
      simp only [instLParams, instLParams_nil t, instLParams_nil v, instLParams_nil b]
  | .mdata e => by simp only [instLParams, instLParams_nil e]
  | .proj s i e => by simp only [instLParams, instLParams_nil e]
  | .bvar _ | .fvar _ | .lit _ => rfl

theorem length_eq_zero' {α : Type} {l : List α} (h : l.length = 0) : l = [] := by
  cases l with
  | nil => rfl
  | cons _ _ => cases h

/-- (b) The value is instantiated at the constant's universe levels: `instantiate_value_lparams`
is `instantiate_lparams` of the value; its two shortcuts are identities. -/
theorem instantiateValue_eq {ci : ConstInfo} {ls : List Level} {v : Expr}
    (hl : ls.length = ci.lparams.length) (hv : ci.kind.value? = some v) :
    instantiateValue ci ls = instLParams ci.lparams ls v := by
  unfold instantiateValue
  rw [hv]
  dsimp only
  cases hc : (ls.isEmpty || !hasParamUniv v)
  · simp only [Bool.false_eq_true, ite_false]
  · simp only [ite_true]
    simp only [Bool.or_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, List.isEmpty_iff] at hc
    rcases hc with hc | hc
    · subst hc
      rw [length_eq_zero' (hl.symm.trans rfl)]
      exact (instLParams_nil v).symm
    · exact (RecReduce.instLParams_of_noParam _ _ v hc).symm

/-- (b) A definition unfolds to its value at the constant's levels, whatever its reducibility
hints: the result does not mention them. -/
theorem unfold_defn {C : Cfg} {n : Name} {ls : List Level} {ps : List Nat} {v : Expr}
    {hs : Hints} (hf : C.find n = some ⟨ps, .defn v hs⟩) (hl : ls.length = ps.length)
    (args : List Expr) :
    unfoldDefinition C (mkAppN (.const n ls) args) = some (mkAppN (instLParams ps ls v) args) := by
  refine unfold_eq_some_iff.2 ⟨n, ls, _, getAppFn_mkAppN _ _, hf, rfl, hl, ?_⟩
  rw [instantiateValue_eq hl rfl, getAppArgs_mkAppN]
  rfl

/-- (b) A theorem unfolds too, as the C++ does (`has_value` includes theorems). -/
theorem unfold_thm {C : Cfg} {n : Name} {ls : List Level} {ps : List Nat} {v : Expr}
    (hf : C.find n = some ⟨ps, .thm v⟩) (hl : ls.length = ps.length) (args : List Expr) :
    unfoldDefinition C (mkAppN (.const n ls) args) = some (mkAppN (instLParams ps ls v) args) := by
  refine unfold_eq_some_iff.2 ⟨n, ls, _, getAppFn_mkAppN _ _, hf, rfl, hl, ?_⟩
  rw [instantiateValue_eq hl rfl, getAppArgs_mkAppN]
  rfl

/-- (b) With the wrong number of universe levels nothing unfolds. -/
theorem unfold_levels {C : Cfg} {e : Expr} {n : Name} {ls : List Level} {ci : ConstInfo}
    (he : getAppFn e = .const n ls) (hf : C.find n = some ci)
    (hl : ls.length ≠ ci.lparams.length) : unfoldDefinition C e = none := by
  cases hu : unfoldDefinition C e with
  | none => rfl
  | some r =>
    obtain ⟨n', ls', ci', hx, hf', _, hl', _⟩ := unfold_eq_some_iff.1 hu
    rw [he] at hx
    cases hx
    rw [hf] at hf'
    cases hf'
    exact absurd hl' hl

/-! ## (d) Quotients -/

theorem quotLiftN_ne_quotIndN : quotLiftN ≠ quotIndN := by decide

theorem quotPos_eq_some_iff {n : Name} {mp ap : Nat} :
    quotPos n = some (mp, ap) ↔ (n = quotLiftN ∧ mp = 5 ∧ ap = 3) ∨ (n = quotIndN ∧ mp = 4 ∧ ap = 3) := by
  unfold quotPos
  by_cases h1 : n = quotLiftN
  · subst h1
    simp only [ite_true, Option.some.injEq, Prod.mk.injEq, true_and, quotLiftN_ne_quotIndN,
      false_and, or_false]
    exact ⟨fun ⟨a, b⟩ => ⟨a.symm, b.symm⟩, fun ⟨a, b⟩ => ⟨a.symm, b.symm⟩⟩
  · simp only [h1, ite_false, false_and, false_or]
    by_cases h2 : n = quotIndN
    · subst h2
      simp only [ite_true, Option.some.injEq, Prod.mk.injEq, true_and]
      exact ⟨fun ⟨a, b⟩ => ⟨a.symm, b.symm⟩, fun ⟨a, b⟩ => ⟨a.symm, b.symm⟩⟩
    · simp only [h2, ite_false, false_and, iff_false]
      intro h; cases h

theorem getAppArgs_length_three {mk : Expr} (h : (getAppArgs mk).length = 3) :
    ∃ x y z, getAppArgs mk = [x, y, z] := by
  match hm : getAppArgs mk, h with
  | [x, y, z], _ => exact ⟨x, y, z, rfl⟩

/-- `Quot.mk` with exactly three arguments, at any universe levels. -/
theorem isQuotMk_iff {mk : Expr} :
    isQuotMk mk = true ↔ ∃ ls x y z, mk = .app (.app (.app (.const quotMkN ls) x) y) z := by
  constructor
  · intro h
    unfold isQuotMk at h
    split at h
    · rename_i n ls hf
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
      obtain ⟨hn, hl⟩ := h
      subst hn
      obtain ⟨x, y, z, ha⟩ := getAppArgs_length_three hl
      refine ⟨ls, x, y, z, ?_⟩
      rw [← mkAppN_getApp mk, hf, ha]
      rfl
    · cases h
  · rintro ⟨ls, x, y, z, rfl⟩
    simp [isQuotMk, getAppFn, getAppArgs]

/-- (d) Quotient reduction fires exactly on `Quot.lift` or `Quot.ind` whose premise, at position 5
or 4, reduces under `whnf` to `Quot.mk` with three arguments; the result is the function at
position 3 applied to `Quot.mk`'s last argument and to the arguments after the premise. -/
theorem quotReduce_eq_some_iff {W : Expr → Option Expr} {e r : Expr} :
    quotReduce W e = some (some r) ↔
      ∃ n ls mkPos argPos a ls' x y z f, getAppFn e = .const n ls ∧
        quotPos n = some (mkPos, argPos) ∧ nth? (getAppArgs e) mkPos = some a ∧
        W a = some (.app (.app (.app (.const quotMkN ls') x) y) z) ∧
        nth? (getAppArgs e) argPos = some f ∧ r = mkAppN (.app f z) ((getAppArgs e).drop (mkPos + 1)) := by
  unfold quotReduce quotReduceG
  constructor
  · intro h
    split at h
    · rename_i n ls hf
      split at h
      · cases h
      · rename_i mkPos argPos hp
        split at h
        · cases h
        · rename_i a ha
          split at h
          · cases h
          · rename_i mk hmk
            split at h
            · rename_i hq
              obtain ⟨ls', x, y, z, rfl⟩ := isQuotMk_iff.1 hq
              split at h
              · rename_i f hfa
                cases h
                exact ⟨n, ls, mkPos, argPos, a, ls', x, y, z, f, hf, hp, ha, hmk, hfa, rfl⟩
              · cases h
            · cases h
    · cases h
  · rintro ⟨n, ls, mkPos, argPos, a, ls', x, y, z, f, hf, hp, ha, hmk, hfa, rfl⟩
    rw [hf]
    dsimp only
    rw [hp]
    dsimp only
    rw [ha]
    dsimp only
    rw [hmk]
    dsimp only
    rw [RecReduce.ite_pos' (isQuotMk_iff.2 ⟨ls', x, y, z, rfl⟩), hfa]
    rfl

theorem nth?_five {α : Type} (a0 a1 a2 a3 a4 a5 : α) (rest : List α) :
    nth? ([a0, a1, a2, a3, a4, a5] ++ rest) 5 = some a5 := rfl

/-- (d) `Quot.lift f h q` with `q` reducing to `Quot.mk _ _ a`: `f a`, then the extra arguments. -/
theorem quotReduce_lift {W : Expr → Option Expr} {ls ls' : List Level} {α r β f h q x y a : Expr}
    (extras : List Expr) (hq : W q = some (.app (.app (.app (.const quotMkN ls') x) y) a)) :
    quotReduce W (mkAppN (.const quotLiftN ls) ([α, r, β, f, h, q] ++ extras)) =
      some (some (mkAppN (.app f a) extras)) := by
  refine quotReduce_eq_some_iff.2 ⟨quotLiftN, ls, 5, 3, q, ls', x, y, a, f, getAppFn_mkAppN _ _,
    quotPos_eq_some_iff.2 (Or.inl ⟨rfl, rfl, rfl⟩), ?_, hq, ?_, ?_⟩ <;>
    rw [getAppArgs_mkAppN] <;> rfl

/-- (d) `Quot.ind h q` with `q` reducing to `Quot.mk _ _ a`: `h a`, then the extra arguments. -/
theorem quotReduce_ind {W : Expr → Option Expr} {ls ls' : List Level} {α r β h q x y a : Expr}
    (extras : List Expr) (hq : W q = some (.app (.app (.app (.const quotMkN ls') x) y) a)) :
    quotReduce W (mkAppN (.const quotIndN ls) ([α, r, β, h, q] ++ extras)) =
      some (some (mkAppN (.app h a) extras)) := by
  refine quotReduce_eq_some_iff.2 ⟨quotIndN, ls, 4, 3, q, ls', x, y, a, h, getAppFn_mkAppN _ _,
    quotPos_eq_some_iff.2 (Or.inr ⟨rfl, rfl, rfl⟩), ?_, hq, ?_, ?_⟩ <;>
    rw [getAppArgs_mkAppN] <;> rfl

/-- (d) Without `Quot` in the environment, `reduce_recursor` is `inductive_reduce_rec` alone; with
it, quotient reduction comes first and always uses the full `whnf`, whatever the cheap flags. -/
theorem reduceRecursor_noQuot {C : Cfg} (h : C.quotInit = false) (F : Fns) (cr cp : Bool)
    (e : Expr) : reduceRecursor C F cr cp e = reduceRecM C (recWhnf F cr cp) e := by
  unfold reduceRecursor quotStep
  rw [h]

theorem reduceRecursor_quot {C : Cfg} (h : C.quotInit = true) (F : Fns) (cr cp : Bool)
    (e : Expr) : reduceRecursor C F cr cp e =
      match quotReduce F.whnf e with
      | none => none
      | some (some r) => some (some r)
      | some none => reduceRecM C (recWhnf F cr cp) e := by
  unfold reduceRecursor quotStep
  rw [h]

/-- What `reduce_recursor` returns is a quotient reduction or RecReduce's `reduceRec` on the
values the `whnf` it passes returned. -/
theorem reduceRecursor_cases {C : Cfg} {F : Fns} {cr cp : Bool} {e r : Expr}
    (h : reduceRecursor C F cr cp e = some (some r)) :
    (C.quotInit = true ∧ quotReduce F.whnf e = some (some r)) ∨
    (some (reduceRec C.E (ora C (total (recWhnf F cr cp))) e) = some (some r)) := by
  unfold reduceRecursor quotStep at h
  cases hq : C.quotInit
  · rw [hq] at h
    exact Or.inr (congrArg some (reduceRecM_sound h).symm |>.trans rfl)
  · rw [hq] at h
    dsimp only at h
    split at h
    · cases h
    · rename_i r' hr
      cases h
      exact Or.inl ⟨rfl, hr⟩
    · exact Or.inr (congrArg some (reduceRecM_sound h).symm)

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
  have h1 := (fns_mono C (Nat.le_max_left m n)).core cr cp _ _ h
  have h2 := (fns_mono C (Nat.le_max_right m n)).core cr cp _ _ h'
  unfold whnfCore at *
  rw [h1] at h2
  exact Option.some.inj h2

theorem whnf_det {C : Cfg} {m n : Nat} {e r r' : Expr} (h : whnf C m e = some r)
    (h' : whnf C n e = some r') : r = r' := by
  have h1 := (fns_mono C (Nat.le_max_left m n)).whnf _ _ h
  have h2 := (fns_mono C (Nat.le_max_right m n)).whnf _ _ h'
  unfold whnf at *
  rw [h1] at h2
  exact Option.some.inj h2

/-- With both flags off the cache is invisible. -/
theorem cachedCore_full {C : Cfg} {n : Nat} {cache : Expr → Option Expr} {e r : Expr}
    (hc : FullCache C cache) (h : whnfCore C n false false e = some r) :
    cachedCore C n cache false false e = some r := by
  unfold cachedCore
  split
  · split
    · rename_i r' hr
      obtain ⟨m, hm⟩ := hc e r' hr
      rw [whnfCore_det hm h]
    · exact h
  · exact h

/-- A cheap call answers either its own result or a full one: the cache key leaves the flags
out. -/
theorem cachedCore_cases {C : Cfg} {n : Nat} {cache : Expr → Option Expr} {cr cp : Bool}
    {e r : Expr} (hc : FullCache C cache) (h : cachedCore C n cache cr cp e = some r) :
    whnfCore C n cr cp e = some r ∨ ∃ m, whnfCore C m false false e = some r := by
  unfold cachedCore at h
  split at h
  · split at h
    · rename_i r' hr
      cases h
      exact Or.inr (hc e _ hr)
    · exact Or.inl h
  · exact Or.inl h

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
  unfold unfoldCoreCached
  split
  · rename_i n ls
    split
    · rename_i ci hd
      have hu : unfoldCore C (.const n ls) = some (instantiateValue ci ls) := by
        simp only [unfoldCore, hd]
      rw [hu]
      split
      · rfl
      · cases hce : cache (.const n ls) with
        | none => rfl
        | some r =>
          rw [hc _ _ hce] at hu
          simp only [Option.getD_some]
          exact hu
    · rename_i hd
      simp only [unfoldCore, hd]
  · rename_i hne
    cases e with
    | const n ls => exact absurd rfl (hne n ls)
    | _ => rfl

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

/-- A structure `S (α β : Type)` with two fields; a definition `d := S.mk Nat Bool 7 x₀`; a
theorem `t := 1`; an opaque constant `o` with value `2`; an axiom `a`. -/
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
  decide

/-- The projection without the parameters reads the type argument `Nat`. -/
theorem projNoParams_refuted :
    reduceProjCoreNoParams exCfg exCtorApp exS 0 ≠ reduceProjCore exCfg exCtorApp exS 0 := by
  decide

/-- The delta that unfolds opaque constants unfolds `o`; the kernel's does not. -/
theorem unfoldOpaque_refuted :
    unfoldCoreOpaque exCfg (.const exOp []) ≠ unfoldCore exCfg (.const exOp []) := by
  decide

/-- With `Quot.lift`'s premise at 4, `h` is taken for the premise and nothing reduces. -/
theorem quotWrongPos_refuted :
    quotReduceG quotPosWrong (fun x => some x)
        (mkAppN (.const quotLiftN [.zero, .zero]) [.fvar 0, .fvar 1, .fvar 2, .fvar 3, .fvar 4,
          mkAppN (.const quotMkN [.zero]) [.fvar 0, .fvar 1, .fvar 5]]) ≠
      quotReduce (fun x => some x)
        (mkAppN (.const quotLiftN [.zero, .zero]) [.fvar 0, .fvar 1, .fvar 2, .fvar 3, .fvar 4,
          mkAppN (.const quotMkN [.zero]) [.fvar 0, .fvar 1, .fvar 5]]) := by
  decide

/-- The cheap and the full `whnf_core` differ: with `cheap_proj` the structure `d` is not
unfolded, so its projection is stuck. A cached cheap call can therefore return either. -/
theorem cheap_ne_full :
    whnfCore exCfg 6 true true (.proj exS 1 (.const exDef [])) =
      some (.proj exS 1 (.const exDef [])) ∧
    whnfCore exCfg 6 false false (.proj exS 1 (.const exDef [])) = some (.fvar 0) := by
  decide

end Formalization.Kernel.Whnf
