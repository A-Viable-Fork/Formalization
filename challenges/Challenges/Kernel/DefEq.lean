/-
Challenge for Formalization/Kernel/DefEq.lean (draft node for the decision structure of
`is_def_eq` and `is_def_eq_core`, type_checker.cpp 745-1214 and declaration.cpp 24-49 at 470d5ce,
a child of TB-K-DEFEQ).

Written from the solution's source and kept identical to it in every definition: the interface
(`Cfg`, `sortLevel`, `propOracle`, `isProp`), the state and caches (`St`, `pairIn`, `addSucc`,
`addFail`, `bump`), the control combinators, the mirror (binders, `quick`, offsets, `reduce_nat`,
hints and `cmpHints`, `lazyStepG`, `lazyStep`, `lazyLoop`, `lazyProj`, the remaining rules,
`coreStep`, `defEqCore`, `isDefEq`), the derivations (`Red`, `Reach`, `Goal`, `Deriv`,
`DefEqDeriv`, `Good`, `OK`, `OKL`, `Sound`), `bindParts`, `Changed`, the wrong mirrors
(`cmpHintsLow`, `etaCoreWrong`, `proofIrrelNoProp`) and the examples' configuration. Every
definition is compared in full by comparator, none is a hole, and none derives an instance. The
statements are the solution's, with `sorry` proofs. The solution's auxiliary lemmas are not
restated.

The claims: every `true` answer has a derivation from the documented rules (`isDefEq_sound`,
`isDefEq_deriv`); the lazy delta step unfolds the side `compare` orders first, the greater height
on two regular definitions, both on a tie, and never an opaque constant or an axiom; symmetry
where the code is symmetric and its three exceptions; proof irrelevance answers only when
`is_prop` holds for the left side's inferred type; three wrong mirrors refuted.
-/
import Challenges.Kernel.Whnf
import Challenges.Kernel.IsProp

namespace Formalization.Kernel.DefEq

open Formalization.Kernel.Level (Level)
open Formalization.Kernel.Expr (Expr Name)
open Formalization.Kernel.Expr.Expr (getAppFn getAppArgs mkAppN hasLooseBVars)
open Formalization.Kernel.LevelNormalize (isEquivalentK)
open Formalization.Kernel.Whnf (eqE Hints Kind ConstInfo isDelta unfoldDefinition reduceProjCore
  toProjIdx)
open Formalization.Kernel.RecReduce (nth?)

/-! ## The interface -/

/-- The free variables `is_def_eq_binding` introduced, with their types, latest first. -/
abbrev LCtx := List (Nat × Expr)

/-- Everything `is_def_eq` reads and does not compute itself. -/
structure Cfg where
  /-- The environment as `whnf` reads it (TB-K-WHNF): `find`, and `E` for structures. -/
  W : Whnf.Cfg
  /-- `infer_type`. -/
  infer : LCtx → Expr → Option Expr
  /-- `whnf`. -/
  whnf : LCtx → Expr → Option Expr
  /-- `whnf_core(·, cheap_rec, cheap_proj)`. -/
  whnfCore : LCtx → Bool → Bool → Expr → Option Expr
  /-- `reduce_nat`: `some none` when it does not apply. -/
  reduceNat : LCtx → Expr → Option (Option Expr)
  /-- `is_string_lit(t)`, then `string_lit_to_constructor(t)`. -/
  strLit : Expr → Option Expr
  /-- `m_eager_reduce`. -/
  eager : Bool

/-- `is_sort`, then `sort_level`. -/
def sortLevel : Expr → Option Level
  | .sort l => some l
  | _ => none

/-- The oracle TB-K-ISPROP's `is_prop` reads, at a local context. -/
def propOracle (D : Cfg) (Γ : LCtx) : IsProp.Oracle Expr := ⟨D.infer Γ, D.whnf Γ, sortLevel⟩

/-- `is_prop` (TB-K-ISPROP). -/
def isProp (D : Cfg) (Γ : LCtx) (e : Expr) : Option Bool := IsProp.isProp (propOracle D Γ) e

/-! ## State: the name counter and the two caches -/

structure St where
  /-- The next fresh free variable. -/
  next : Nat
  /-- `m_success`. -/
  succ : List (Expr × Expr)
  /-- `m_failure`. -/
  fail : List (Expr × Expr)

/-- A pair-set lookup, in either order (TB-K-DEFEQCACHE, `lookup_storeAll`). -/
def pairIn : List (Expr × Expr) → Expr → Expr → Bool
  | [], _, _ => false
  | p :: ps, t, s => (eqE p.1 t && eqE p.2 s) || (eqE p.1 s && eqE p.2 t) || pairIn ps t s

/-- `cache_success(t, s)`. -/
def addSucc (S : St) (t s : Expr) : St := ⟨S.next, (t, s) :: S.succ, S.fail⟩

/-- `cache_failure(t, s)`. -/
def addFail (S : St) (t s : Expr) : St := ⟨S.next, S.succ, (t, s) :: S.fail⟩

/-- A fresh free variable taken. -/
def bump (S : St) : St := ⟨S.next + 1, S.succ, S.fail⟩

/-- `is_def_eq_core` (or `is_def_eq`) at a lower fuel: local context, the two terms, the state. -/
abbrev Core := LCtx → Expr → Expr → St → Option (Bool × St)

/-! ## Control combinators -/

/-- `a && b`: on `true` continue, on `false` stop. -/
def andB (r : Option (Bool × St)) (k : St → Option (Bool × St)) : Option (Bool × St) :=
  match r with
  | none => none
  | some (false, S1) => some (false, S1)
  | some (true, S1) => k S1

/-- `if (a) return true;`: on `false` continue. -/
def orB (r : Option (Bool × St)) (k : St → Option (Bool × St)) : Option (Bool × St) :=
  match r with
  | none => none
  | some (true, S1) => some (true, S1)
  | some (false, S1) => k S1

/-- `if (r != l_undef) return r == l_true;`: on `l_undef` continue. -/
def orL (r : Option (Option Bool × St)) (k : St → Option (Bool × St)) : Option (Bool × St) :=
  match r with
  | none => none
  | some (some b, S1) => some (b, S1)
  | some (none, S1) => k S1

/-- A `bool` answer as an `lbool`. -/
def lift : Option (Bool × St) → Option (Option Bool × St)
  | none => none
  | some (b, S) => some (some b, S)

/-- `is_def_eq(t, s)`: `is_def_eq_core`, then `cache_success` on success. -/
def isDefEqOf (F : Core) : Core := fun Γ t s S =>
  match F Γ t s S with
  | some (true, S') => some (true, addSucc S' t s)
  | r => r

/-! ## Levels -/

/-- `is_def_eq(levels, levels)` (789-799). -/
def levelsEq : List Level → List Level → Bool
  | [], [] => true
  | a :: as, b :: bs => isEquivalentK a b && levelsEq as bs
  | _, _ => false

/-! ## Binders -/

/-- `*g_dont_care`. -/
def dontCare : Expr := .const ["dontcare"] []

/-- The domains of one binder of `is_def_eq_binding`: skipped when structurally equal. -/
def domEq (F : Core) (Γ : LCtx) (σ : List Expr) (dt ds : Expr) (S : St) : Option (Bool × St) :=
  match eqE dt ds with
  | true => some (true, S)
  | false => isDefEqOf F Γ (DeBruijn.instantiateRev dt σ) (DeBruijn.instantiateRev ds σ) S

/-- One binder of `is_def_eq_binding`: the domains, then the substitution grows by a fresh free
variable (typed by the instantiated domain of `s`) or by `dontcare`; `k` continues with the
bodies. -/
def bindOne (F : Core) (dt ds bt bs : Expr) (Γ : LCtx) (σ : List Expr) (S : St)
    (k : LCtx → List Expr → St → Option (Bool × St)) : Option (Bool × St) :=
  andB (domEq F Γ σ dt ds S) fun S1 =>
    match hasLooseBVars bt || hasLooseBVars bs with
    | true => k ((S1.next, DeBruijn.instantiateRev ds σ) :: Γ) (σ ++ [.fvar S1.next]) (bump S1)
    | false => k Γ (σ ++ [dontCare]) S1

/-- The loop of `is_def_eq_binding` over binders of kind `pi` (a pi when `true`, a lambda when
`false`): while both terms are binders of that kind, one binder; then the bodies. -/
def bindLoop (F : Core) (pi : Bool) : Expr → Expr → LCtx → List Expr → St → Option (Bool × St)
  | .lam dt bt, .lam ds bs, Γ, σ, S =>
    match pi with
    | false => bindOne F dt ds bt bs Γ σ S (bindLoop F pi bt bs)
    | true => isDefEqOf F Γ (DeBruijn.instantiateRev (.lam dt bt) σ)
        (DeBruijn.instantiateRev (.lam ds bs) σ) S
  | .pi dt bt, .pi ds bs, Γ, σ, S =>
    match pi with
    | true => bindOne F dt ds bt bs Γ σ S (bindLoop F pi bt bs)
    | false => isDefEqOf F Γ (DeBruijn.instantiateRev (.pi dt bt) σ)
        (DeBruijn.instantiateRev (.pi ds bs) σ) S
  | t, s, Γ, σ, S => isDefEqOf F Γ (DeBruijn.instantiateRev t σ) (DeBruijn.instantiateRev s σ) S

/-! ## `quick_is_def_eq` -/

/-- `quick_is_def_eq(t, s)` (802-826): `none` in the first component is `l_undef`. -/
def quick (F : Core) (Γ : LCtx) (t s : Expr) (S : St) : Option (Option Bool × St) :=
  match eqE t s || pairIn S.succ t s with
  | true => some (some true, S)
  | false =>
    match t, s with
    | .lam _ _, .lam _ _ => lift (bindLoop F false t s Γ [] S)
    | .pi _ _, .pi _ _ => lift (bindLoop F true t s Γ [] S)
    | .sort l, .sort l' => some (some (isEquivalentK l l'), S)
    | .mdata a, .mdata b => lift (isDefEqOf F Γ a b S)
    | .lit n, .lit m => some (some (decide (n = m)), S)
    | _, _ => some (none, S)

/-! ## Natural number offsets and `reduce_nat` -/

def natZeroC : Expr := .const ["Nat", "zero"] []
def natSuccC : Expr := .const ["Nat", "succ"] []

/-- `is_nat_zero` (1025-1027). -/
def isNatZero (t : Expr) : Bool :=
  match eqE t natZeroC with
  | true => true
  | false =>
    match t with
    | .lit 0 => true
    | _ => false

/-- `is_nat_succ` (1029-1041): the predecessor. -/
def isNatSucc : Expr → Option Expr
  | .lit (n + 1) => some (.lit n)
  | .app f a =>
    match eqE f natSuccC with
    | true => some a
    | false => none
  | _ => none

/-- `is_def_eq_offset(t, s)` (1043-1052). -/
def offset (F : Core) (Γ : LCtx) (t s : Expr) (S : St) : Option (Option Bool × St) :=
  match isNatZero t && isNatZero s with
  | true => some (some true, S)
  | false =>
    match isNatSucc t, isNatSucc s with
    | some t', some s' => lift (F Γ t' s' S)
    | _, _ => some (none, S)

/-- The `reduce_nat` step of `lazy_delta_reduction` (1060-1066). -/
def natStep (D : Cfg) (F : Core) (Γ : LCtx) (t s : Expr) (S : St) : Option (Option Bool × St) :=
  match (!DeBruijn.hasFVar t && !DeBruijn.hasFVar s) || D.eager with
  | false => some (none, S)
  | true =>
    match D.reduceNat Γ t with
    | none => none
    | some (some v) => lift (F Γ v s S)
    | some none =>
      match D.reduceNat Γ s with
      | none => none
      | some (some v) => lift (F Γ t v S)
      | some none => some (none, S)

/-! ## The lazy delta step -/

/-- `constant_info::get_hints()` (declaration.cpp 294-299): a definition's own, else opaque. -/
def hintsOf (ci : ConstInfo) : Hints :=
  match ci.kind with
  | .defn _ h => h
  | _ => .opaque

/-- `reducibility_hints::is_regular()`. -/
def isRegular : Hints → Bool
  | .regular _ => true
  | _ => false

/-- `compare(h1, h2)` (declaration.cpp 24-49): `lt` is `-1` (unfold the first), `gt` is `1`
(unfold the second), `eq` is `0` (unfold both). -/
def cmpHints : Hints → Hints → Ordering
  | .regular a, .regular b => if a = b then .eq else if b < a then .lt else .gt
  | .opaque, .opaque => .eq
  | .abbrev, .abbrev => .eq
  | .opaque, _ => .gt
  | _, .opaque => .lt
  | .abbrev, _ => .lt
  | _, .abbrev => .gt

/-- The results of `lazy_delta_reduction_step`. -/
inductive Status where
  | cont
  | unknown
  | eq
  | diff

def isProjE : Expr → Bool
  | .proj _ _ _ => true
  | _ => false

def isApp : Expr → Bool
  | .app _ _ => true
  | _ => false

def isLam : Expr → Bool
  | .lam _ _ => true
  | _ => false

/-- `try_unfold_proj_app(e)` (950-957): `some none` when it does not apply. -/
def tryUnfoldProjApp (D : Cfg) (Γ : LCtx) (e : Expr) : Option (Option Expr) :=
  match isProjE (getAppFn e) with
  | false => some none
  | true =>
    match D.whnfCore Γ false false e with
    | none => none
    | some e' =>
      match eqE e' e with
      | true => some none
      | false => some (some e')

/-- `whnf_core(*unfold_definition(e), false, true)`. -/
def unfoldCheap (D : Cfg) (Γ : LCtx) (e : Expr) : Option Expr :=
  match unfoldDefinition D.W e with
  | none => none
  | some u => D.whnfCore Γ false true u

/-- `is_def_eq_args(t, s)` (830-838): the arguments from the last, then neither is an
application. -/
def defEqArgs (F : Core) (Γ : LCtx) : Expr → Expr → St → Option (Bool × St)
  | .app f a, .app g b, S => andB (isDefEqOf F Γ a b S) (defEqArgs F Γ f g)
  | .app _ _, _, S => some (false, S)
  | _, .app _ _, S => some (false, S)
  | _, _, S => some (true, S)

def headName (e : Expr) : Option Name :=
  match getAppFn e with
  | .const n _ => some n
  | _ => none

def headLevels (e : Expr) : List Level :=
  match getAppFn e with
  | .const _ ls => ls
  | _ => []

/-- The argument shortcut of the tie case (999-1012): two applications of the same regular
definition whose pair has not failed before; a failure is cached. -/
def lazyArgs (F : Core) (Γ : LCtx) (dt : ConstInfo) (t s : Expr) (S : St) : Option (Bool × St) :=
  match isApp t && isApp s && decide (headName t = headName s) && isRegular (hintsOf dt) with
  | false => some (false, S)
  | true =>
    match pairIn S.fail t s with
    | true => some (false, S)
    | false =>
      match levelsEq (headLevels t) (headLevels s) with
      | false => some (false, addFail S t s)
      | true =>
        orB (defEqArgs F Γ t s S) fun S1 => some (false, addFail S1 t s)

/-- After the step: `quick_is_def_eq` decides `DefEqual`, `DefDiff` or `Continue`. -/
def afterStep (F : Core) (Γ : LCtx) (t s : Expr) (S : St) :
    Option (Status × Expr × Expr × St) :=
  match quick F Γ t s S with
  | none => none
  | some (some true, S1) => some (.eq, t, s, S1)
  | some (some false, S1) => some (.diff, t, s, S1)
  | some (none, S1) => some (.cont, t, s, S1)

/-- `lazy_delta_reduction_step(t_n, s_n)` (966-1023), with the updated terms, over a comparison of
hints `cmp` (the kernel's is `cmpHints`). -/
def lazyStepG (cmp : Hints → Hints → Ordering) (D : Cfg) (F : Core) (Γ : LCtx) (t s : Expr)
    (S : St) : Option (Status × Expr × Expr × St) :=
  match isDelta D.W t, isDelta D.W s with
  | none, none => some (.unknown, t, s, S)
  | some _, none =>
    match tryUnfoldProjApp D Γ s with
    | none => none
    | some (some s') => afterStep F Γ t s' S
    | some none =>
      match unfoldCheap D Γ t with
      | none => none
      | some t' => afterStep F Γ t' s S
  | none, some _ =>
    match tryUnfoldProjApp D Γ t with
    | none => none
    | some (some t') => afterStep F Γ t' s S
    | some none =>
      match unfoldCheap D Γ s with
      | none => none
      | some s' => afterStep F Γ t s' S
  | some dt, some ds =>
    match cmp (hintsOf dt) (hintsOf ds) with
    | .lt =>
      match unfoldCheap D Γ t with
      | none => none
      | some t' => afterStep F Γ t' s S
    | .gt =>
      match unfoldCheap D Γ s with
      | none => none
      | some s' => afterStep F Γ t s' S
    | .eq =>
      match lazyArgs F Γ dt t s S with
      | none => none
      | some (true, S1) => some (.eq, t, s, S1)
      | some (false, S1) =>
        match unfoldCheap D Γ t with
        | none => none
        | some t' =>
          match unfoldCheap D Γ s with
          | none => none
          | some s' => afterStep F Γ t' s' S1

/-- `lazy_delta_reduction_step(t_n, s_n)`. -/
def lazyStep (D : Cfg) (F : Core) (Γ : LCtx) (t s : Expr) (S : St) :
    Option (Status × Expr × Expr × St) := lazyStepG cmpHints D F Γ t s S

/-- `lazy_delta_reduction(t_n, s_n)` (1055-1075), at most `m` rounds, with the updated terms. -/
def lazyLoop (D : Cfg) (F : Core) (Γ : LCtx) : Nat → Expr → Expr → St →
    Option (Option Bool × Expr × Expr × St)
  | 0, _, _, _ => none
  | m + 1, t, s, S =>
    match offset F Γ t s S with
    | none => none
    | some (some b, S1) => some (some b, t, s, S1)
    | some (none, S1) =>
      match natStep D F Γ t s S1 with
      | none => none
      | some (some b, S2) => some (some b, t, s, S2)
      | some (none, S2) =>
        match lazyStep D F Γ t s S2 with
        | none => none
        | some (.cont, t', s', S3) => lazyLoop D F Γ m t' s' S3
        | some (.unknown, t', s', S3) => some (none, t', s', S3)
        | some (.eq, t', s', S3) => some (some true, t', s', S3)
        | some (.diff, t', s', S3) => some (some false, t', s', S3)

/-- The fallback of `lazy_delta_proj_reduction` (1089-1098): the fields when both structures
project, else the structures. -/
def projFallback (D : Cfg) (F : Core) (Γ : LCtx) (sn : Name) (i : Nat) (t s : Expr) (S : St) :
    Option (Bool × St) :=
  match toProjIdx i with
  | false => F Γ t s S
  | true =>
    match reduceProjCore D.W t sn i with
    | none => none
    | some none => F Γ t s S
    | some (some x) =>
      match reduceProjCore D.W s sn i with
      | none => none
      | some none => F Γ t s S
      | some (some y) => F Γ x y S

/-- `lazy_delta_proj_reduction(t_n, s_n, sname, idx)` (1084-1101), at most `m` rounds. -/
def lazyProj (D : Cfg) (F : Core) (Γ : LCtx) (sn : Name) (i : Nat) : Nat → Expr → Expr → St →
    Option (Bool × St)
  | 0, _, _, _ => none
  | m + 1, t, s, S =>
    match lazyStep D F Γ t s S with
    | none => none
    | some (.cont, t', s', S1) => lazyProj D F Γ sn i m t' s' S1
    | some (.eq, _, _, S1) => some (true, S1)
    | some (.unknown, t', s', S1) => projFallback D F Γ sn i t' s' S1
    | some (.diff, t', s', S1) => projFallback D F Γ sn i t' s' S1

/-! ## The remaining rules -/

def boolTrueN : Name := ["Bool", "true"]

/-- `is_constant(e, n)`: a constant named `n`, at any levels. -/
def isConstOf (e : Expr) (n : Name) : Bool :=
  match e with
  | .const m _ => decide (m = n)
  | _ => false

/-- The `Bool.true` shortcut (1142-1146). -/
def boolTrueStep (D : Cfg) (Γ : LCtx) (t s : Expr) : Option Bool :=
  match (!DeBruijn.hasFVar t || D.eager) && isConstOf s boolTrueN with
  | false => some false
  | true =>
    match D.whnf Γ t with
    | none => none
    | some w => some (isConstOf w boolTrueN)

/-- `is_def_eq_proof_irrel(t, s)` (899-906). -/
def proofIrrel (D : Cfg) (F : Core) (Γ : LCtx) (t s : Expr) (S : St) :
    Option (Option Bool × St) :=
  match D.infer Γ t with
  | none => none
  | some T =>
    match isProp D Γ T with
    | none => none
    | some false => some (none, S)
    | some true =>
      match D.infer Γ s with
      | none => none
      | some U => lift (isDefEqOf F Γ T U S)

/-- Equal constants with equivalent levels (1170-1172), or equal free variables (1174-1175). -/
def atomSame : Expr → Expr → Bool
  | .const n ls, .const n' ls' => decide (n = n') && levelsEq ls ls'
  | .fvar x, .fvar y => decide (x = y)
  | _, _ => false

/-- Two projections of the same field (1177-1182); `false` when it does not apply. -/
def projCase (D : Cfg) (F : Core) (n : Nat) (Γ : LCtx) (t s : Expr) (S : St) :
    Option (Bool × St) :=
  match t, s with
  | .proj sn i a, .proj sn' i' b =>
    match decide (sn = sn') && decide (i = i') with
    | true => lazyProj D F Γ sn i n a b S
    | false => some (false, S)
  | _, _ => some (false, S)

/-- The arguments of `is_def_eq_app`, from the first. -/
def argsLoop (F : Core) (Γ : LCtx) : List Expr → List Expr → St → Option (Bool × St)
  | a :: as, b :: bs, S => andB (isDefEqOf F Γ a b S) (argsLoop F Γ as bs)
  | _, _, S => some (true, S)

/-- `is_def_eq_app(t, s)` (878-895). -/
def defEqApp (F : Core) (Γ : LCtx) (t s : Expr) (S : St) : Option (Bool × St) :=
  match isApp t && isApp s with
  | false => some (false, S)
  | true =>
    andB (isDefEqOf F Γ (getAppFn t) (getAppFn s) S) fun S1 =>
      match decide ((getAppArgs t).length = (getAppArgs s).length) with
      | false => some (false, S1)
      | true => argsLoop F Γ (getAppArgs t) (getAppArgs s) S1

/-- `try_eta_expansion_core(t, s)` (841-853). -/
def etaCore (D : Cfg) (F : Core) (Γ : LCtx) (t s : Expr) (S : St) : Option (Bool × St) :=
  match isLam t && !isLam s with
  | false => some (false, S)
  | true =>
    match D.infer Γ s with
    | none => none
    | some T =>
      match D.whnf Γ T with
      | none => none
      | some (.pi d _) => isDefEqOf F Γ t (.lam d (.app s (.bvar 0))) S
      | some _ => some (false, S)

/-- `try_eta_expansion(t, s)` (type_checker.h 94-96): both orders. -/
def eta (D : Cfg) (F : Core) (Γ : LCtx) (t s : Expr) (S : St) : Option (Bool × St) :=
  orB (etaCore D F Γ t s S) (etaCore D F Γ s t)

/-- The field loop of `try_eta_struct_core`: `proj I j t` against the `j`-th field. -/
def fieldsLoop (F : Core) (Γ : LCtx) (I : Name) (t : Expr) : Nat → List Expr → St →
    Option (Bool × St)
  | _, [], S => some (true, S)
  | j, a :: as, S => andB (isDefEqOf F Γ (.proj I j t) a S) (fieldsLoop F Γ I t (j + 1) as)

/-- `try_eta_struct_core(t, s)` (856-872): `s` a full constructor application of a
non-recursive structure, the types equal, every field equal to the projection of `t`. -/
def etaStructCore (D : Cfg) (F : Core) (Γ : LCtx) (t s : Expr) (S : St) : Option (Bool × St) :=
  match getAppFn s with
  | .const c _ =>
    match D.W.find c with
    | none => none
    | some ci =>
      match ci.kind with
      | .ctor I np =>
        match decide ((getAppArgs s).length = np + D.W.E.ctorNFields c) &&
            D.W.E.nonRecStruct I with
        | false => some (false, S)
        | true =>
          match D.infer Γ t, D.infer Γ s with
          | some T, some U =>
            andB (isDefEqOf F Γ T U S) (fieldsLoop F Γ I t 0 ((getAppArgs s).drop np))
          | _, _ => none
      | _ => some (false, S)
  | _ => some (false, S)

/-- `try_eta_struct(t, s)` (type_checker.h 98-100): both orders. -/
def etaStruct (D : Cfg) (F : Core) (Γ : LCtx) (t s : Expr) (S : St) : Option (Bool × St) :=
  orB (etaStructCore D F Γ t s S) (etaStructCore D F Γ s t)

def strMkC : Expr := .const ["String", "ofList"] []

/-- `try_string_lit_expansion_core(t, s)` (1106-1111). -/
def strCore (D : Cfg) (F : Core) (Γ : LCtx) (t s : Expr) (S : St) : Option (Option Bool × St) :=
  match D.strLit t, s with
  | some u, .app f _ =>
    match eqE f strMkC with
    | false => some (none, S)
    | true =>
      match D.whnf Γ u with
      | none => none
      | some w => lift (F Γ w s S)
  | _, _ => some (none, S)

/-- `try_string_lit_expansion(t, s)` (1113-1117): both orders. -/
def strExp (D : Cfg) (F : Core) (Γ : LCtx) (t s : Expr) (S : St) : Option (Option Bool × St) :=
  match strCore D F Γ t s S with
  | some (none, S1) => strCore D F Γ s t S1
  | r => r

/-- `is_def_eq_unit_like(t, s)` (1120-1130). -/
def unitLike (D : Cfg) (F : Core) (Γ : LCtx) (t s : Expr) (S : St) : Option (Bool × St) :=
  match D.infer Γ t with
  | none => none
  | some T0 =>
    match D.whnf Γ T0 with
    | none => none
    | some T =>
      match getAppFn T with
      | .const I _ =>
        match D.W.E.nonRecStruct I with
        | false => some (false, S)
        | true =>
          match D.W.E.firstCtor I with
          | none => none
          | some c =>
            match decide (D.W.E.ctorNFields c = 0) with
            | false => some (false, S)
            | true =>
              match D.infer Γ s with
              | none => none
              | some U => F Γ T U S
      | _ => some (false, S)

/-- The last rules of `is_def_eq_core` (1191-1206), on terms in weak head normal form. -/
def tail (D : Cfg) (F : Core) (Γ : LCtx) (t s : Expr) (S : St) : Option (Bool × St) :=
  orB (defEqApp F Γ t s S) fun S1 =>
  orB (eta D F Γ t s S1) fun S2 =>
  orB (etaStruct D F Γ t s S2) fun S3 =>
  orL (strExp D F Γ t s S3) fun S4 =>
  unitLike D F Γ t s S4

/-- `is_def_eq_core` after lazy delta (1170-1206). -/
def afterLazy (D : Cfg) (F : Core) (n : Nat) (Γ : LCtx) (t s : Expr) (S : St) :
    Option (Bool × St) :=
  match atomSame t s with
  | true => some (true, S)
  | false =>
  orB (projCase D F n Γ t s S) fun S1 =>
  match D.whnfCore Γ false false t, D.whnfCore Γ false false s with
  | some t', some s' =>
    match eqE t' t && eqE s' s with
    | true => tail D F Γ t s S1
    | false => F Γ t' s' S1
  | _, _ => none

/-- The quick check after `whnf_core`, only when a side changed (1158-1161). -/
def quickAgain (F : Core) (Γ : LCtx) (t s tn sn : Expr) (S : St) : Option (Option Bool × St) :=
  match eqE tn t && eqE sn s with
  | true => some (none, S)
  | false => quick F Γ tn sn S

/-- The lazy delta loop, then the rules after it (1166-1206). -/
def lazyThen (D : Cfg) (F : Core) (n : Nat) (Γ : LCtx) (t s : Expr) (S : St) :
    Option (Bool × St) :=
  match lazyLoop D F Γ n t s S with
  | none => none
  | some (some b, _, _, S1) => some (b, S1)
  | some (none, t', s', S1) => afterLazy D F n Γ t' s' S1

/-- `is_def_eq_core` after `whnf_core(·, false, true)` gave `tn` and `sn` (1158-1206). -/
def afterCore (D : Cfg) (F : Core) (n : Nat) (Γ : LCtx) (t s tn sn : Expr) (S : St) :
    Option (Bool × St) :=
  orL (quickAgain F Γ t s tn sn S) fun S1 =>
  orL (proofIrrel D F Γ tn sn S1) fun S2 =>
  lazyThen D F n Γ tn sn S2

/-- `is_def_eq_core(t, s)` (1132-1207) at one fuel level, with the recursive calls in `F`. -/
def coreStep (D : Cfg) (F : Core) (n : Nat) : Core := fun Γ t s S =>
  orL (quick F Γ t s S) fun S1 =>
  match boolTrueStep D Γ t s with
  | none => none
  | some true => some (true, S1)
  | some false =>
  match D.whnfCore Γ false true t, D.whnfCore Γ false true s with
  | some tn, some sn => afterCore D F n Γ t s tn sn S1
  | _, _ => none

/-- `is_def_eq_core` with fuel `n`. -/
def defEqCore (D : Cfg) : Nat → Core
  | 0 => fun _ _ _ _ => none
  | n + 1 => coreStep D (defEqCore D n) n

/-- `is_def_eq` with fuel `n`. -/
def isDefEq (D : Cfg) (n : Nat) : Core := isDefEqOf (defEqCore D n)

/-! ## Derivations -/

/-- One reduction a run performs: an oracle answer at some local context, or TB-K-WHNF's delta
and projection functions. -/
inductive Red (D : Cfg) : Expr → Expr → Prop
  /-- `whnf_core`. -/
  | core {Γ : LCtx} {cr cp : Bool} {t t' : Expr} : D.whnfCore Γ cr cp t = some t' → Red D t t'
  /-- `whnf`. -/
  | whnf {Γ : LCtx} {t t' : Expr} : D.whnf Γ t = some t' → Red D t t'
  /-- `unfold_definition` (TB-K-WHNF). -/
  | unfold {t t' : Expr} : unfoldDefinition D.W t = some t' → Red D t t'
  /-- `reduce_nat`. -/
  | nat {Γ : LCtx} {t t' : Expr} : D.reduceNat Γ t = some (some t') → Red D t t'
  /-- A reduction of a projected structure. -/
  | projArg {sn : Name} {i : Nat} {a a' : Expr} : Red D a a' → Red D (.proj sn i a) (.proj sn i a')
  /-- `reduce_proj_core` (TB-K-WHNF). -/
  | projRed {sn : Name} {i : Nat} {a x : Expr} : toProjIdx i = true →
      reduceProjCore D.W a sn i = some (some x) → Red D (.proj sn i a) x

/-- Reductions in sequence. -/
inductive Reach (D : Cfg) : Expr → Expr → Prop
  | refl (t : Expr) : Reach D t t
  | step {t u v : Expr} : Red D t u → Reach D u v → Reach D t v

/-- What a derivation concludes: two terms equal, a binder loop that succeeds from a
substitution, or two domains under a substitution. -/
inductive Goal where
  | eq (t s : Expr)
  | bind (pi : Bool) (σ : List Expr) (t s : Expr)
  | dom (σ : List Expr) (d d' : Expr)

/-- A binder of kind `pi` (a pi when `true`, a lambda when `false`). -/
def bindKind (pi : Bool) : Expr → Bool
  | .lam _ _ => !pi
  | .pi _ _ => pi
  | _ => false

def mkBind (pi : Bool) (d b : Expr) : Expr :=
  match pi with
  | true => .pi d b
  | false => .lam d b

/-- The variable a binder step substitutes: a free variable, or `dontcare` when neither body
uses the bound variable. -/
def BindVar (bt bs x : Expr) : Prop :=
  (∃ n, x = .fvar n) ∨ (x = dontCare ∧ hasLooseBVars bt = false ∧ hasLooseBVars bs = false)

/-- The documented rules of `is_def_eq`. Oracle facts hold at some local context. -/
inductive Deriv (D : Cfg) : Goal → Prop
  /-- `t == s`, two equal free variables, two equal literals. -/
  | refl (t : Expr) : Deriv D (.eq t t)
  /-- Symmetry: the success cache answers either order, and eta, structure eta and string
  literals run their core with the arguments swapped. -/
  | symm {t s : Expr} : Deriv D (.eq t s) → Deriv D (.eq s t)
  /-- Two sorts with `is_equivalent` levels. -/
  | sort {l l' : Level} : isEquivalentK l l' = true → Deriv D (.eq (.sort l) (.sort l'))
  /-- Two metadata nodes. -/
  | mdata {a b : Expr} : Deriv D (.eq a b) → Deriv D (.eq (.mdata a) (.mdata b))
  /-- Two binders of the same kind: the binder loop from the empty substitution. -/
  | binding {pi : Bool} {t s : Expr} : bindKind pi t = true → bindKind pi s = true →
      Deriv D (.bind pi [] t s) → Deriv D (.eq t s)
  /-- One binder: the domains, then the bodies under one more variable. -/
  | bindStep {pi : Bool} {σ : List Expr} {dt ds bt bs x : Expr} : Deriv D (.dom σ dt ds) →
      BindVar bt bs x → Deriv D (.bind pi (σ ++ [x]) bt bs) →
      Deriv D (.bind pi σ (mkBind pi dt bt) (mkBind pi ds bs))
  /-- The end of the loop: the bodies, instantiated. -/
  | bindEnd {pi : Bool} {σ : List Expr} {t s : Expr} : (bindKind pi t && bindKind pi s) = false →
      Deriv D (.eq (DeBruijn.instantiateRev t σ) (DeBruijn.instantiateRev s σ)) →
      Deriv D (.bind pi σ t s)
  /-- Structurally equal domains. -/
  | domEq {σ : List Expr} {d : Expr} : Deriv D (.dom σ d d)
  /-- Domains equal once instantiated. -/
  | domDeq {σ : List Expr} {d d' : Expr} :
      Deriv D (.eq (DeBruijn.instantiateRev d σ) (DeBruijn.instantiateRev d' σ)) →
      Deriv D (.dom σ d d')
  /-- `whnf` of `t` is `Bool.true` and `s` is `Bool.true`. -/
  | boolTrue {Γ : LCtx} {t s w : Expr} : D.whnf Γ t = some w → isConstOf w boolTrueN = true →
      isConstOf s boolTrueN = true → Deriv D (.eq t s)
  /-- Proof irrelevance: `t`'s type is a proposition and the two types are equal. -/
  | proofIrrel {Γ : LCtx} {t s T U : Expr} : D.infer Γ t = some T → isProp D Γ T = some true →
      D.infer Γ s = some U → Deriv D (.eq T U) → Deriv D (.eq t s)
  /-- Both zero. -/
  | natZero {t s : Expr} : isNatZero t = true → isNatZero s = true → Deriv D (.eq t s)
  /-- Both successors, of equal predecessors. -/
  | natSucc {t s t' s' : Expr} : isNatSucc t = some t' → isNatSucc s = some s' →
      Deriv D (.eq t' s') → Deriv D (.eq t s)
  /-- A reduction on the left. -/
  | redL {t t' s : Expr} : Red D t t' → Deriv D (.eq t' s) → Deriv D (.eq t s)
  /-- A reduction on the right. -/
  | redR {t s s' : Expr} : Red D s s' → Deriv D (.eq t s') → Deriv D (.eq t s)
  /-- The same constant at equivalent levels. -/
  | const {n : Name} {ls ls' : List Level} : levelsEq ls ls' = true →
      Deriv D (.eq (.const n ls) (.const n ls'))
  /-- Application congruence. -/
  | app {f g a b : Expr} : Deriv D (.eq f g) → Deriv D (.eq a b) →
      Deriv D (.eq (.app f a) (.app g b))
  /-- Projection congruence. -/
  | proj {sn : Name} {i : Nat} {a b : Expr} : Deriv D (.eq a b) →
      Deriv D (.eq (.proj sn i a) (.proj sn i b))
  /-- Eta: `t` a lambda, `s` not, `s`'s type a pi; `t` against the expansion of `s`. -/
  | eta {Γ : LCtx} {t s T d b : Expr} : isLam t = true → isLam s = false →
      D.infer Γ s = some T → D.whnf Γ T = some (.pi d b) →
      Deriv D (.eq t (.lam d (.app s (.bvar 0)))) → Deriv D (.eq t s)
  /-- Structure eta: `s` a full constructor application of a non-recursive structure, the types
  equal, every field equal to the projection of `t`. -/
  | etaStruct {Γ : LCtx} {t s T U : Expr} {c : Name} {ls : List Level} {ci : ConstInfo} {I : Name}
      {np : Nat} : getAppFn s = .const c ls → D.W.find c = some ci → ci.kind = .ctor I np →
      (getAppArgs s).length = np + D.W.E.ctorNFields c → D.W.E.nonRecStruct I = true →
      D.infer Γ t = some T → D.infer Γ s = some U → Deriv D (.eq T U) →
      (∀ j a, nth? ((getAppArgs s).drop np) j = some a → Deriv D (.eq (.proj I j t) a)) →
      Deriv D (.eq t s)
  /-- A string literal against `String.ofList _`: the literal's constructor form, reduced. -/
  | str {Γ : LCtx} {t u w a : Expr} : D.strLit t = some u → D.whnf Γ u = some w →
      Deriv D (.eq w (.app strMkC a)) → Deriv D (.eq t (.app strMkC a))
  /-- Unit-like: `t`'s type reduces to a non-recursive structure whose constructor has no fields,
  and the two types are equal. -/
  | unitLike {Γ : LCtx} {t s T0 T U : Expr} {I c : Name} {ls : List Level} :
      D.infer Γ t = some T0 → D.whnf Γ T0 = some T → getAppFn T = .const I ls →
      D.W.E.nonRecStruct I = true → D.W.E.firstCtor I = some c → D.W.E.ctorNFields c = 0 →
      D.infer Γ s = some U → Deriv D (.eq T U) → Deriv D (.eq t s)

/-- `t` and `s` are definitionally equal by the documented rules. -/
def DefEqDeriv (D : Cfg) (t s : Expr) : Prop := Deriv D (.eq t s)

/-! ## Transport along reductions -/

/-! ## The cache invariant and result predicates -/

/-- Every pair the success cache answers is derivable. -/
def Good (D : Cfg) (S : St) : Prop := ∀ a b, pairIn S.succ a b = true → Deriv D (.eq a b)

/-- Every answer leaves the cache good, and a `true` answer comes with `P`. -/
def OK (D : Cfg) (r : Option (Bool × St)) (P : Prop) : Prop :=
  ∀ b S', r = some (b, S') → Good D S' ∧ (b = true → P)

/-- The same for an `lbool` answer. -/
def OKL (D : Cfg) (r : Option (Option Bool × St)) (P : Prop) : Prop :=
  ∀ ob S', r = some (ob, S') → Good D S' ∧ (ob = some true → P)

/-- `F` answers `true` only on derivable pairs, and keeps the cache good. -/
def Sound (D : Cfg) (F : Core) : Prop :=
  ∀ Γ t s S, Good D S → OK D (F Γ t s S) (Deriv D (.eq t s))

/-! ## Binders -/

/-- The binder pair `bindLoop` steps into, if any. -/
def bindParts (pi : Bool) : Expr → Expr → Option (Expr × Expr × Expr × Expr)
  | .lam dt bt, .lam ds bs =>
    match pi with
    | false => some (dt, bt, ds, bs)
    | true => none
  | .pi dt bt, .pi ds bs =>
    match pi with
    | true => some (dt, bt, ds, bs)
    | false => none
  | _, _ => none

/-! ## `quick_is_def_eq` -/

/-! ## Offsets and `reduce_nat` -/

/-! ## The lazy delta step -/

/-! ## Lazy delta -/

/-! ## The remaining rules -/

/-- (a) Soundness skeleton. Every `true` answer of `is_def_eq` has a derivation from the
documented rules, provided the success cache it starts from holds only derivable pairs; the
cache it leaves does too. -/
theorem isDefEq_sound {D : Cfg} {n : Nat} {Γ : LCtx} {t s : Expr} {S S' : St} (hS : Good D S)
    (h : isDefEq D n Γ t s S = some (true, S')) : DefEqDeriv D t s ∧ Good D S' := by
  sorry

/-- (a) From an empty success cache, as at the start of every kernel check. -/
theorem isDefEq_deriv {D : Cfg} {n : Nat} {Γ : LCtx} {t s : Expr} {k : Nat}
    {fl : List (Expr × Expr)} {S' : St} (h : isDefEq D n Γ t s ⟨k, [], fl⟩ = some (true, S')) :
    DefEqDeriv D t s := by
  sorry

/-! ## (b) The lazy delta step unfolds by height, and only definitions and theorems -/

/-- (b) On two regular definitions, `compare` unfolds the greater height, and both on a tie. -/
theorem cmpHints_regular (a b : Nat) :
    (cmpHints (.regular a) (.regular b) = .lt ↔ b < a) ∧
    (cmpHints (.regular a) (.regular b) = .gt ↔ a < b) ∧
    (cmpHints (.regular a) (.regular b) = .eq ↔ a = b) := by
  sorry

/-- (b) A definition of any hints is unfolded before a theorem or an opaque-hinted definition,
and an abbreviation before a regular definition. -/
theorem cmpHints_order :
    cmpHints .abbrev .opaque = .lt ∧ (∀ a, cmpHints (.regular a) .opaque = .lt) ∧
    (∀ a, cmpHints .abbrev (.regular a) = .lt) := by
  sorry

/-- A theorem has opaque hints (declaration.cpp 294-299). -/
theorem hintsOf_thm {ci : ConstInfo} {v : Expr} (h : ci.kind = .thm v) : hintsOf ci = .opaque := by
  sorry

/-- What the lazy step did to one side: nothing, an unfolding followed by the cheap `whnf_core`,
or `whnf_core` of a projection-headed application. -/
def Changed (D : Cfg) (Γ : LCtx) (e e' : Expr) : Prop :=
  e' = e ∨ (∃ u, unfoldDefinition D.W e = some u ∧ D.whnfCore Γ false true u = some e') ∨
    (isProjE (getAppFn e) = true ∧ D.whnfCore Γ false false e = some e')

theorem lazyStepG_changed {cmp : Hints → Hints → Ordering} {D : Cfg} {F : Core} {Γ : LCtx}
    {t s : Expr} {S : St} {st : Status} {t' s' : Expr} {S' : St}
    (h : lazyStepG cmp D F Γ t s S = some (st, t', s', S')) :
    Changed D Γ t t' ∧ Changed D Γ s s' := by
  sorry

/-- (b) When both sides are delta targets and `compare` orders the left first (the greater
height, or the left a definition and the right a theorem or opaque-hinted, or the left an
abbreviation), the step unfolds the left side only. -/
theorem lazyStepG_lt {cmp : Hints → Hints → Ordering} {D : Cfg} {F : Core} {Γ : LCtx}
    {t s : Expr} {S : St} {dt ds : ConstInfo} {st : Status} {t' s' : Expr} {S' : St}
    (hdt : isDelta D.W t = some dt) (hds : isDelta D.W s = some ds)
    (hc : cmp (hintsOf dt) (hintsOf ds) = .lt)
    (h : lazyStepG cmp D F Γ t s S = some (st, t', s', S')) :
    s' = s ∧ ∃ u, unfoldDefinition D.W t = some u ∧ D.whnfCore Γ false true u = some t' := by
  sorry

/-- (b) The mirror image: the right side only. -/
theorem lazyStepG_gt {cmp : Hints → Hints → Ordering} {D : Cfg} {F : Core} {Γ : LCtx}
    {t s : Expr} {S : St} {dt ds : ConstInfo} {st : Status} {t' s' : Expr} {S' : St}
    (hdt : isDelta D.W t = some dt) (hds : isDelta D.W s = some ds)
    (hc : cmp (hintsOf dt) (hintsOf ds) = .gt)
    (h : lazyStepG cmp D F Γ t s S = some (st, t', s', S')) :
    t' = t ∧ ∃ u, unfoldDefinition D.W s = some u ∧ D.whnfCore Γ false true u = some s' := by
  sorry

/-- (b) On a tie: either the argument shortcut answered (nothing unfolded), or both sides are
unfolded. -/
theorem lazyStepG_eq {cmp : Hints → Hints → Ordering} {D : Cfg} {F : Core} {Γ : LCtx}
    {t s : Expr} {S : St} {dt ds : ConstInfo} {st : Status} {t' s' : Expr} {S' : St}
    (hdt : isDelta D.W t = some dt) (hds : isDelta D.W s = some ds)
    (hc : cmp (hintsOf dt) (hintsOf ds) = .eq)
    (h : lazyStepG cmp D F Γ t s S = some (st, t', s', S')) :
    (t' = t ∧ s' = s ∧ lazyArgs F Γ dt t s S = some (true, S')) ∨
    ((∃ u, unfoldDefinition D.W t = some u ∧ D.whnfCore Γ false true u = some t') ∧
      (∃ u, unfoldDefinition D.W s = some u ∧ D.whnfCore Γ false true u = some s')) := by
  sorry

/-- (b) The kernel's step on two regular definitions: the greater height is unfolded. -/
theorem lazyStep_higher {D : Cfg} {F : Core} {Γ : LCtx} {t s : Expr} {S : St}
    {dt ds : ConstInfo} {a b : Nat} {st : Status} {t' s' : Expr} {S' : St}
    (hdt : isDelta D.W t = some dt) (hds : isDelta D.W s = some ds)
    (ha : hintsOf dt = .regular a) (hb : hintsOf ds = .regular b) (hlt : b < a)
    (h : lazyStep D F Γ t s S = some (st, t', s', S')) :
    s' = s ∧ ∃ u, unfoldDefinition D.W t = some u ∧ D.whnfCore Γ false true u = some t' := by
  sorry

/-- (b) The mirror image. -/
theorem lazyStep_lower {D : Cfg} {F : Core} {Γ : LCtx} {t s : Expr} {S : St}
    {dt ds : ConstInfo} {a b : Nat} {st : Status} {t' s' : Expr} {S' : St}
    (hdt : isDelta D.W t = some dt) (hds : isDelta D.W s = some ds)
    (ha : hintsOf dt = .regular a) (hb : hintsOf ds = .regular b) (hlt : a < b)
    (h : lazyStep D F Γ t s S = some (st, t', s', S')) :
    t' = t ∧ ∃ u, unfoldDefinition D.W s = some u ∧ D.whnfCore Γ false true u = some s' := by
  sorry

/-- (b) Equal heights: the arguments answered, or both sides are unfolded. -/
theorem lazyStep_same {D : Cfg} {F : Core} {Γ : LCtx} {t s : Expr} {S : St}
    {dt ds : ConstInfo} {a : Nat} {st : Status} {t' s' : Expr} {S' : St}
    (hdt : isDelta D.W t = some dt) (hds : isDelta D.W s = some ds)
    (ha : hintsOf dt = .regular a) (hb : hintsOf ds = .regular a)
    (h : lazyStep D F Γ t s S = some (st, t', s', S')) :
    (t' = t ∧ s' = s ∧ lazyArgs F Γ dt t s S = some (true, S')) ∨
    ((∃ u, unfoldDefinition D.W t = some u ∧ D.whnfCore Γ false true u = some t') ∧
      (∃ u, unfoldDefinition D.W s = some u ∧ D.whnfCore Γ false true u = some s')) := by
  sorry

/-- (b) What the lazy step unfolds is a definition or a theorem (TB-K-WHNF, `unfold_kind`). -/
theorem changed_unfold_kind {D : Cfg} {Γ : LCtx} {e e' : Expr} (h : Changed D Γ e e') :
    e' = e ∨ (∃ n ls ci, getAppFn e = .const n ls ∧ D.W.find n = some ci ∧
      ((∃ v hs, ci.kind = .defn v hs) ∨ (∃ v, ci.kind = .thm v))) ∨
    (isProjE (getAppFn e) = true ∧ D.whnfCore Γ false false e = some e') := by
  sorry

/-- (b) A side headed by a constant without a value (an opaque constant, an axiom, an inductive
type, a constructor, a recursor) is never changed by the lazy step (TB-K-WHNF,
`unfold_noValue`). -/
theorem changed_noValue {D : Cfg} {Γ : LCtx} {e e' : Expr} {n : Name} {ls : List Level}
    {ci : ConstInfo} (he : getAppFn e = .const n ls) (hf : D.W.find n = some ci)
    (hv : ci.kind.hasValue = false) (h : Changed D Γ e e') : e' = e := by
  sorry

/-- (b) In particular the lazy step never unfolds an opaque constant or an axiom, on either
side. -/
theorem lazyStep_opaque_axiom {D : Cfg} {F : Core} {Γ : LCtx} {t s : Expr} {S : St}
    {st : Status} {t' s' : Expr} {S' : St} (h : lazyStep D F Γ t s S = some (st, t', s', S')) :
    (∀ n ls ps, getAppFn t = .const n ls →
      (∀ v, D.W.find n = some ⟨ps, .opaq v⟩ ∨ D.W.find n = some ⟨ps, .axiom⟩ → t' = t)) ∧
    (∀ n ls ps, getAppFn s = .const n ls →
      (∀ v, D.W.find n = some ⟨ps, .opaq v⟩ ∨ D.W.find n = some ⟨ps, .axiom⟩ → s' = s)) := by
  sorry

/-! ## (c) Symmetry -/

/-- (c) `compare` is antisymmetric: the step picks the same constant to unfold whichever side it
is on. -/
theorem cmpHints_swap (h1 h2 : Hints) : cmpHints h2 h1 = (cmpHints h1 h2).swap := by
  sorry

theorem isEquivalentK_comm (l l' : Level) : isEquivalentK l l' = isEquivalentK l' l := by
  sorry

/-- (c) Level lists compare symmetrically. -/
theorem levelsEq_comm : ∀ ls ls' : List Level, levelsEq ls ls' = levelsEq ls' ls := by
  sorry

/-- (c) Constants and free variables compare symmetrically. -/
theorem atomSame_comm (t s : Expr) : atomSame t s = atomSame s t := by
  sorry

/-- (c) Eta, structure eta and string literals run their core in both orders. -/
theorem eta_both {D : Cfg} {F : Core} {Γ : LCtx} {t s : Expr} {S S' : St}
    (h : eta D F Γ t s S = some (false, S')) :
    ∃ S1, etaCore D F Γ t s S = some (false, S1) ∧ etaCore D F Γ s t S1 = some (false, S') := by
  sorry

theorem etaStruct_both {D : Cfg} {F : Core} {Γ : LCtx} {t s : Expr} {S S' : St}
    (h : etaStruct D F Γ t s S = some (false, S')) :
    ∃ S1, etaStructCore D F Γ t s S = some (false, S1) ∧
      etaStructCore D F Γ s t S1 = some (false, S') := by
  sorry

/-- (c) Where the code is not symmetric: proof irrelevance reads only the left side's type.
When `is_prop` of the left type is false, the rule declines whatever the right side is. -/
theorem proofIrrel_left_only {D : Cfg} {F : Core} {Γ : LCtx} {t s T : Expr} {S : St}
    (hT : D.infer Γ t = some T) (hp : isProp D Γ T = some false) :
    proofIrrel D F Γ t s S = some (none, S) := by
  sorry

/-- (c) Unit-like reads only the left side's type: when it does not reduce to a structure, the
rule declines whatever the right side is. -/
theorem unitLike_left_only {D : Cfg} {F : Core} {Γ : LCtx} {t s T0 T : Expr} {S : St}
    (hT0 : D.infer Γ t = some T0) (hT : D.whnf Γ T0 = some T)
    (hI : ∀ I ls, getAppFn T ≠ .const I ls) : unitLike D F Γ t s S = some (false, S) := by
  sorry

/-- (c) The `Bool.true` shortcut reads only the right side's head. -/
theorem boolTrue_right_only {D : Cfg} {Γ : LCtx} {t s : Expr} (hs : isConstOf s boolTrueN = false) :
    boolTrueStep D Γ t s = some false := by
  sorry

/-! ## (d) Proof irrelevance fires only on a proposition -/

/-- (d) Whenever proof irrelevance answers, the left side's inferred type is a proposition by
`is_prop` (TB-K-ISPROP). -/
theorem proofIrrel_fires {D : Cfg} {F : Core} {Γ : LCtx} {t s : Expr} {S S' : St} {b : Bool}
    (h : proofIrrel D F Γ t s S = some (some b, S')) :
    ∃ T, D.infer Γ t = some T ∧ isProp D Γ T = some true := by
  sorry

/-- (d) Unfolded through TB-K-ISPROP (`isProp_eq_some_iff`, `normalizesToZero_iff`): the type of
the left side's type is a sort, directly or after `whnf`, whose level is zero under every
assignment. -/
theorem proofIrrel_prop {D : Cfg} {F : Core} {Γ : LCtx} {t s : Expr} {S S' : St} {b : Bool}
    (h : proofIrrel D F Γ t s S = some (some b, S')) :
    ∃ T U l, D.infer Γ t = some T ∧ D.infer Γ T = some U ∧
      IsProp.ensureSort (propOracle D Γ) U = some l ∧ ∀ σ, Level.eval σ l = 0 := by
  sorry

/-! ## Non-degeneracy -/

/-- Wrong: `compare` unfolding the lower height first. -/
def cmpHintsLow : Hints → Hints → Ordering
  | .regular a, .regular b => if a = b then .eq else if a < b then .lt else .gt
  | h1, h2 => cmpHints h1 h2

/-- Wrong: eta that expands the lambda side, typed by the lambda's own type. -/
def etaCoreWrong (D : Cfg) (F : Core) (Γ : LCtx) (t s : Expr) (S : St) : Option (Bool × St) :=
  match isLam t && !isLam s with
  | false => some (false, S)
  | true =>
    match D.infer Γ t with
    | none => none
    | some T =>
      match D.whnf Γ T with
      | none => none
      | some (.pi d _) => isDefEqOf F Γ (.lam d (.app t (.bvar 0))) s S
      | some _ => some (false, S)

/-- Wrong: proof irrelevance without the `Prop` check. -/
def proofIrrelNoProp (D : Cfg) (F : Core) (Γ : LCtx) (t s : Expr) (S : St) :
    Option (Option Bool × St) :=
  match D.infer Γ t, D.infer Γ s with
  | some T, some U => lift (isDefEqOf F Γ T U S)
  | _, _ => none

def exNat : Expr := .const ["Nat"] []
def exF : Name := ["f"]
def exG : Name := ["g"]
def exC : Name := ["c"]
def exU : Name := ["U"]
def exUmk : Name := ["U", "mk"]

/-- Two regular definitions `f := 1` (height 2) and `g := 1` (height 1), `Bool.true` a
constructor of `Bool`, an axiom `c`, a structure `U` with a field-less constructor `U.mk`. -/
def exFind (n : Name) : Option ConstInfo :=
  if n = exF then some ⟨[], .defn (.lit 1) (.regular 2)⟩
  else if n = exG then some ⟨[], .defn (.lit 1) (.regular 1)⟩
  else if n = boolTrueN then some ⟨[], .ctor ["Bool"] 0⟩
  else if n = exC then some ⟨[], .axiom⟩
  else if n = exU then some ⟨[], .induct⟩
  else if n = exUmk then some ⟨[], .ctor exU 0⟩
  else none

def exE : RecReduce.Env :=
  ⟨fun _ => none, fun n => decide (n = exUmk), fun n => if n = exU then some exUmk else none,
    fun _ => 0, fun _ => 0, fun n => decide (n = exU)⟩

def exW : Whnf.Cfg := { Whnf.exCfg with find := exFind, E := exE }

/-- Types: `x₀ x₄ : P`, `x₁ : Q`, `P : Prop`, `Q : Type`, `x₂ : U`, `x₃ : V`, lambdas
`Nat → Nat`, everything else `Type`. -/
def exInfer : Expr → Option Expr
  | .fvar 0 => some (.fvar 10)
  | .fvar 4 => some (.fvar 10)
  | .fvar 1 => some (.fvar 11)
  | .fvar 10 => some (.sort .zero)
  | .fvar 11 => some (.sort (.succ .zero))
  | .fvar 2 => some (.const exU [])
  | .fvar 3 => some (.const ["V"] [])
  | .lam _ _ => some (.pi exNat exNat)
  | _ => some (.sort (.succ .zero))

/-- `whnf`: `c` reduces to `Bool.true` (an oracle the model allows), everything else is
normal. -/
def exWhnf (e : Expr) : Option Expr :=
  match e with
  | .const n _ => if n = exC then some (.const boolTrueN []) else some e
  | _ => some e

/-- `whnf_core`: metadata stripped, everything else normal. -/
def exCore (e : Expr) : Option Expr :=
  match e with
  | .mdata x => some x
  | _ => some e

def exD : Cfg := ⟨exW, fun _ => exInfer, fun _ => exWhnf, fun _ _ _ => exCore,
  fun _ _ => some none, fun _ => none, false⟩

/-- A recursive call that always answers true. -/
def fTrue : Core := fun _ _ _ S => some (true, S)

def exS0 : St := ⟨100, [], []⟩

/-- The right mirror on the examples: `f` and `g` are equal by lazy delta; two proofs of `P`
are equal by proof irrelevance; two identical lambdas, and two lambdas whose domains differ by
metadata, by the binder rule; `3` and `Nat.succ 2` as offsets; `x₀ : P` and `x₁ : Q` are not
equal. (Sorts are left out: `normalize` uses well-founded recursion, which `decide` does not
evaluate; TB-K-LEVELNORM covers them.) -/
theorem examples :
    (isDefEq exD 20 [] (.const exF []) (.const exG []) exS0).map Prod.fst = some true ∧
    (isDefEq exD 20 [] (.fvar 0) (.fvar 4) exS0).map Prod.fst = some true ∧
    (isDefEq exD 20 [] (.lam exNat (.bvar 0)) (.lam exNat (.bvar 0)) exS0).map Prod.fst =
      some true ∧
    (isDefEq exD 20 [] (.lam (.mdata exNat) (.bvar 0)) (.lam exNat (.bvar 0)) exS0).map
      Prod.fst = some true ∧
    (isDefEq exD 20 [] (.lit 3) (.app natSuccC (.lit 2)) exS0).map Prod.fst = some true ∧
    (isDefEq exD 20 [] (.fvar 0) (.fvar 1) exS0).map Prod.fst = some false := by
  sorry

/-- (b) non-degeneracy: on `f` (height 2) against `g` (height 1) the kernel's step unfolds `f`;
the step that unfolds the lower height unfolds `g` instead. -/
theorem wrongHeight_refuted :
    (lazyStep exD fTrue [] (.const exF []) (.const exG []) exS0).map (fun r => (r.2.1, r.2.2.1)) =
      some (.lit 1, .const exG []) ∧
    (lazyStepG cmpHintsLow exD fTrue [] (.const exF []) (.const exG []) exS0).map
      (fun r => (r.2.1, r.2.2.1)) = some (.const exF [], .lit 1) := by
  sorry

/-- Eta non-degeneracy: on `fun x => x` against `x₁ : Q`, whose type is not a pi, eta declines;
the wrong-direction eta, typing the expansion by the lambda's own type, answers true. -/
theorem etaWrong_refuted :
    (etaCore exD fTrue [] (.lam exNat (.bvar 0)) (.fvar 1) exS0).map Prod.fst = some false ∧
    (etaCoreWrong exD fTrue [] (.lam exNat (.bvar 0)) (.fvar 1) exS0).map Prod.fst = some true ∧
    exD.whnf [] (.fvar 11) = some (.fvar 11) := by
  sorry

/-- (d) non-degeneracy: on two terms of type `Q : Type`, proof irrelevance declines; without the
`Prop` check it answers true. -/
theorem proofIrrelNoProp_refuted :
    (proofIrrel exD fTrue [] (.fvar 1) (.fvar 1) exS0).map Prod.fst = some none ∧
    (proofIrrelNoProp exD fTrue [] (.fvar 1) (.fvar 1) exS0).map Prod.fst = some (some true) := by
  sorry

/-- (c) The asymmetric rules answer differently with the sides swapped: proof irrelevance from a
proof of `P` against a term of type `Q`; unit-like from `x₂ : U` against `x₃ : V`; and the whole
procedure on the axiom `c`, which this oracle's `whnf` takes to `Bool.true`, against
`Bool.true`. -/
theorem asym_examples :
    (proofIrrel exD fTrue [] (.fvar 0) (.fvar 1) exS0).map Prod.fst = some (some true) ∧
    (proofIrrel exD fTrue [] (.fvar 1) (.fvar 0) exS0).map Prod.fst = some none ∧
    (unitLike exD fTrue [] (.fvar 2) (.fvar 3) exS0).map Prod.fst = some true ∧
    (unitLike exD fTrue [] (.fvar 3) (.fvar 2) exS0).map Prod.fst = some false ∧
    (isDefEq exD 20 [] (.const exC []) (.const boolTrueN []) exS0).map Prod.fst = some true ∧
    (isDefEq exD 20 [] (.const boolTrueN []) (.const exC []) exS0).map Prod.fst = some false := by
  sorry

end Formalization.Kernel.DefEq
