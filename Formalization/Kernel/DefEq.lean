/-
The decision structure of definitional equality, on a mirror of `is_def_eq` and `is_def_eq_core`
(src/kernel/type_checker.cpp 745-1214, declaration.cpp 24-49 and 294-299, type_checker.h 93-105
at 470d5ce).

What is mirrored, case for case:

* `is_def_eq(t, s)` (1209-1214): `is_def_eq_core`, and on success `cache_success`.
* `quick_is_def_eq` (802-826): `t == s` or the success cache; two lambdas or two pis through
  `is_def_eq_binding` (752-779: domains compared when not structurally equal, a fresh free
  variable typed by the instantiated domain of `s` when a body has a loose bound variable, else
  `dontcare`, over the maximal run of binders of the same kind, then the bodies); two sorts by
  `is_equivalent` (781-787, TB-K-LEVELNORM); two metadata nodes by their contents; two literals
  by value.
* `is_def_eq_core` (1132-1207), in order: `quick_is_def_eq`; the `Bool.true` shortcut (1142-1146);
  `whnf_core(·, false, true)` on both sides and `quick_is_def_eq` again if either changed; proof
  irrelevance (`is_def_eq_proof_irrel`, 899-906: `is_prop` of `t`'s inferred type, then
  `is_def_eq` of the two inferred types); `lazy_delta_reduction`; equal constants with equivalent
  levels (789-799); equal free variables; projections through `lazy_delta_proj_reduction`
  (1084-1101); `whnf_core` with full projections and a restart if either side changed;
  `is_def_eq_app` (878-895); `try_eta_expansion` (841-853, both orders); `try_eta_struct`
  (856-872, both orders); `try_string_lit_expansion` (1106-1117, both orders);
  `is_def_eq_unit_like` (1120-1130); `false`.
* `lazy_delta_reduction` (1055-1075): `is_def_eq_offset` (1025-1052: zero against zero, successor
  against successor), `reduce_nat` on either side when neither has a free variable or
  `m_eager_reduce` is set, then `lazy_delta_reduction_step` (966-1023): unfold the side that is a
  delta target (or first a projection-headed application on the other side, 950-957); when both
  are, `compare` of the reducibility hints (declaration.cpp 24-49) unfolds the side with the
  greater height, or both, after trying the arguments when the two heads are the same regular
  definition and the pair has not failed before; then `quick_is_def_eq`.
* The caches: `m_success` (answered by `quick_is_def_eq`, filled by `is_def_eq`) and `m_failure`
  (read and filled by the argument shortcut), as pair lists answered in either order, which is
  what TB-K-DEFEQCACHE proves the hashed lookups compute (`lookup_storeAll`).

Interface (`Cfg`). The environment is TB-K-WHNF's (`Whnf.Cfg`: `find`, and `E` for structures and
constructors); `is_delta` and `unfold_definition` are TB-K-WHNF's functions. Inference, `whnf`,
`whnf_core`, `reduce_nat` and string-literal expansion are oracles, each given the local
context of the free variables `is_def_eq_binding` introduced; `none` is a thrown exception.
`is_prop` is TB-K-ISPROP's mirror over these oracles. A fresh free variable is the next number
of a counter kept in the state (the kernel's name generator, TB-K-FVARCACHE).

Fuel. `is_def_eq_core` and its loops are one family indexed by fuel (`defEqCore D n`); every
recursive call goes to fuel `n`, the two `while (true)` loops of lazy delta run at most `n`
times, and fuel `0` aborts. `none` is an abort.

Modelling choices.
* Terms are Expr.lean's: no metavariables, no binder names or information, no string literals
  (`strLit` is an oracle; no mirror term is one). `expr ==` and `!=` are `eqE` (TB-K-WHNF,
  `eqE_iff`).
* `is_eqp` (pointer equality) is read as `eqE`. The kernel's `whnf_core` returns its argument's
  pointer when it changes nothing, except that a cached answer may be a structurally equal copy;
  the kernel then runs one more round (`quick_is_def_eq` again, or `is_def_eq_core` on the same
  terms), which gives the same answer. `is_eqp` of two `constant_info`s is read as equality of
  the heads' names: the environment holds one object per name.
* The constructor's field count comes from `E.ctorNFields` (RecReduce.lean).

What is proved.
* (a) `isDefEq_sound`, `isDefEq_deriv`: every `true` answer has a derivation (`DefEqDeriv`, the
  inductive `Deriv`) from the documented rules (structural equality, sorts by `is_equivalent`,
  binders, proof irrelevance with the left type a proposition, offsets, a reduction on either
  side, constants at equivalent levels, application and projection congruence, eta, structure
  eta, unit-like, string literals, the `Bool.true` shortcut, symmetry), each applied to answers
  that are themselves derivable and to oracle facts (inference, `whnf`, `whnf_core`,
  `reduce_nat`, `is_prop`, delta unfolding, projection) at some local context; provided every
  pair in the success cache has one (`Good`), which every run preserves. From an empty cache, as
  at the start of every check, no proviso.
* (b) `lazyStepG_lt`, `lazyStepG_gt`, `lazyStepG_eq` with `cmpHints_regular`, `cmpHints_order`,
  `hintsOf_thm`; for the kernel's comparison `lazyStep_higher`, `lazyStep_lower`,
  `lazyStep_same`: the lazy delta step unfolds exactly the side `compare` orders first (the
  greater height on two regular definitions, a definition before a theorem or an
  opaque-hinted definition, an abbreviation first) or both on a tie, unless the argument
  shortcut answered. `lazyStepG_changed`, `changed_unfold_kind`, `changed_noValue`,
  `lazyStep_opaque_axiom`: what it unfolds is a definition or a theorem, never an opaque
  constant or an axiom (TB-K-WHNF, `unfold_kind`, `unfold_noValue`).
* (c) Symmetry where the code is symmetric: `cmpHints_swap`, `isEquivalentK_comm`,
  `levelsEq_comm`, `atomSame_comm`; eta and structure eta run their core in both orders
  (`eta_both`, `etaStruct_both`). Precisely where it is not: proof irrelevance reads only the left
  side's type (`proofIrrel_left_only`), unit-like only the left side's type
  (`unitLike_left_only`), the `Bool.true` shortcut only the right side (`boolTrue_right_only`);
  each answers differently with the sides swapped on a concrete configuration, the last through
  the whole procedure (`asym_examples`).
* (d) `proofIrrel_fires`, `proofIrrel_prop`: proof irrelevance answers only when `is_prop` holds
  for the left side's inferred type, which by TB-K-ISPROP (`isProp_eq_some_iff`,
  `normalizesToZero_iff`) means the sort of that type has level zero under every assignment.
* Non-degeneracy: a lazy step that unfolds the lower height, eta that expands the lambda side, and
  proof irrelevance without the `Prop` check are each refuted on a concrete configuration
  (`wrongHeight_refuted`, `etaWrong_refuted`, `proofIrrelNoProp_refuted`); the right mirror
  computes the expected answers (`examples`).

Crux record (CONTRACT.md). Hard step: (a), because the success cache answers pairs proved
elsewhere in the run, in either order, and lazy delta compares terms other than its inputs.
Disposition: proved, through the cache invariant `Good` (stored pairs are derivable; symmetric
lookup is the rule `symm`) and reachability (`Reach`) of the terms lazy delta reaches. The
meaning of the oracle facts (that inference is correct, that reduction preserves meaning) is not
addressed: it needs a typing judgment (TB-K-DEFEQ).
-/
import Formalization.Kernel.Whnf
import Formalization.Kernel.IsProp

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

theorem Deriv.reachL {D : Cfg} {t t' s : Expr} (h : Reach D t t') (d : Deriv D (.eq t' s)) :
    Deriv D (.eq t s) := by
  induction h with
  | refl => exact d
  | step r _ ih => exact .redL r (ih d)

theorem Deriv.reachR {D : Cfg} {t s s' : Expr} (h : Reach D s s') (d : Deriv D (.eq t s')) :
    Deriv D (.eq t s) := by
  induction h with
  | refl => exact d
  | step r _ ih => exact .redR r (ih d)

theorem Deriv.reach {D : Cfg} {t t' s s' : Expr} (ht : Reach D t t') (hs : Reach D s s')
    (d : Deriv D (.eq t' s')) : Deriv D (.eq t s) :=
  Deriv.reachL ht (Deriv.reachR hs d)

theorem Reach.trans {D : Cfg} {a b c : Expr} (h₁ : Reach D a b) (h₂ : Reach D b c) : Reach D a c := by
  induction h₁ with
  | refl => exact h₂
  | step r _ ih => exact .step r (ih h₂)

theorem Reach.single {D : Cfg} {a b : Expr} (h : Red D a b) : Reach D a b := .step h (.refl _)

theorem Reach.proj {D : Cfg} {sn : Name} {i : Nat} {a a' : Expr} (h : Reach D a a') :
    Reach D (.proj sn i a) (.proj sn i a') := by
  induction h with
  | refl => exact .refl _
  | step r _ ih => exact .step (.projArg r) ih

theorem reach_unfoldCheap {D : Cfg} {Γ : LCtx} {t t' : Expr} (h : unfoldCheap D Γ t = some t') :
    Reach D t t' := by
  unfold unfoldCheap at h
  split at h
  · cases h
  · rename_i u hu
    exact .step (.unfold hu) (.single (.core h))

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

theorem Good.empty (D : Cfg) (k : Nat) (fl : List (Expr × Expr)) : Good D ⟨k, [], fl⟩ :=
  fun _ _ h => nomatch h

theorem Good.addSucc {D : Cfg} {S : St} {t s : Expr} (hS : Good D S) (d : Deriv D (.eq t s)) :
    Good D (addSucc S t s) := by
  intro a b h
  simp only [DefEq.addSucc, pairIn, Bool.or_eq_true, Bool.and_eq_true, Whnf.eqE_iff] at h
  rcases h with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | h
  · exact d
  · exact .symm d
  · exact hS a b h

theorem Good.addFail {D : Cfg} {S : St} {t s : Expr} (hS : Good D S) : Good D (addFail S t s) := hS

theorem Good.bump {D : Cfg} {S : St} (hS : Good D S) : Good D (bump S) := hS

theorem OK.none' {D : Cfg} {P : Prop} : OK D none P := fun _ _ h => nomatch h

theorem OK.false' {D : Cfg} {S : St} {P : Prop} (hS : Good D S) : OK D (some (false, S)) P := by
  intro b S' h
  cases h
  exact ⟨hS, fun h => nomatch h⟩

theorem OK.true' {D : Cfg} {S : St} {P : Prop} (hS : Good D S) (p : P) : OK D (some (true, S)) P := by
  intro b S' h
  cases h
  exact ⟨hS, fun _ => p⟩

theorem OK.mono {D : Cfg} {r : Option (Bool × St)} {P Q : Prop} (h : OK D r P) (f : P → Q) :
    OK D r Q := fun b S' e => let ⟨g, p⟩ := h b S' e; ⟨g, fun hb => f (p hb)⟩

theorem OK.andB {D : Cfg} {r : Option (Bool × St)} {k : St → Option (Bool × St)} {P Q : Prop}
    (hr : OK D r P) (hk : ∀ S1, Good D S1 → OK D (k S1) Q) : OK D (DefEq.andB r k) (P ∧ Q) := by
  intro b S' h
  rcases r with _ | ⟨_ | _, S1⟩
  · cases h
  · dsimp only [DefEq.andB] at h
    cases h
    exact ⟨(hr _ _ rfl).1, fun h => nomatch h⟩
  · dsimp only [DefEq.andB] at h
    obtain ⟨g, p⟩ := hr _ _ rfl
    obtain ⟨g', q⟩ := hk S1 g b S' h
    exact ⟨g', fun hb => ⟨p rfl, q hb⟩⟩

theorem OK.orB {D : Cfg} {r : Option (Bool × St)} {k : St → Option (Bool × St)} {P Q : Prop}
    (hr : OK D r P) (hk : ∀ S1, Good D S1 → OK D (k S1) Q) : OK D (DefEq.orB r k) (P ∨ Q) := by
  intro b S' h
  rcases r with _ | ⟨_ | _, S1⟩
  · cases h
  · dsimp only [DefEq.orB] at h
    obtain ⟨g, _⟩ := hr _ _ rfl
    obtain ⟨g', q⟩ := hk S1 g b S' h
    exact ⟨g', fun hb => .inr (q hb)⟩
  · dsimp only [DefEq.orB] at h
    cases h
    obtain ⟨g, p⟩ := hr _ _ rfl
    exact ⟨g, fun _ => .inl (p rfl)⟩

theorem OKL.orL {D : Cfg} {r : Option (Option Bool × St)} {k : St → Option (Bool × St)}
    {P Q : Prop} (hr : OKL D r P) (hk : ∀ S1, Good D S1 → OK D (k S1) Q) :
    OK D (DefEq.orL r k) (P ∨ Q) := by
  intro b S' h
  rcases r with _ | ⟨_ | b', S1⟩
  · cases h
  · dsimp only [DefEq.orL] at h
    obtain ⟨g, _⟩ := hr _ _ rfl
    obtain ⟨g', q⟩ := hk S1 g b S' h
    exact ⟨g', fun hb => .inr (q hb)⟩
  · dsimp only [DefEq.orL] at h
    cases h
    obtain ⟨g, p⟩ := hr _ _ rfl
    exact ⟨g, fun hb => .inl (p (by rw [hb]))⟩

theorem OK.lift {D : Cfg} {r : Option (Bool × St)} {P : Prop} (h : OK D r P) :
    OKL D (DefEq.lift r) P := by
  intro ob S' e
  rcases r with _ | ⟨b, S1⟩
  · cases e
  · dsimp only [DefEq.lift] at e
    cases e
    obtain ⟨g, p⟩ := h b S' rfl
    exact ⟨g, fun hb => p (by cases hb; rfl)⟩

theorem OKL.none' {D : Cfg} {P : Prop} : OKL D none P := fun _ _ h => nomatch h

theorem OKL.undef {D : Cfg} {S : St} {P : Prop} (hS : Good D S) : OKL D (some (none, S)) P := by
  intro ob S' h
  cases h
  exact ⟨hS, fun h => nomatch h⟩

theorem OKL.val {D : Cfg} {S : St} {b : Bool} {P : Prop} (hS : Good D S) (p : b = true → P) :
    OKL D (some (some b, S)) P := by
  intro ob S' h
  cases h
  exact ⟨hS, fun hb => p (by cases hb; rfl)⟩

theorem OKL.mono {D : Cfg} {r : Option (Option Bool × St)} {P Q : Prop} (h : OKL D r P)
    (f : P → Q) : OKL D r Q := fun b S' e => let ⟨g, p⟩ := h b S' e; ⟨g, fun hb => f (p hb)⟩

theorem isDefEqOf_sound {D : Cfg} {F : Core} (hF : Sound D F) : Sound D (isDefEqOf F) := by
  intro Γ t s S hS b S' h
  have hF' := hF Γ t s S hS
  unfold isDefEqOf at h
  revert hF' h
  rcases F Γ t s S with _ | ⟨_ | _, S1⟩ <;> intro h hF'
  · cases h
  · exact hF' b S' h
  · cases h
    obtain ⟨g, p⟩ := hF' true S1 rfl
    exact ⟨g.addSucc (p rfl), fun _ => p rfl⟩

theorem OK.of {D : Cfg} {S : St} {b : Bool} {P : Prop} (hS : Good D S) (p : b = true → P) :
    OK D (some (b, S)) P := by
  intro b' S' h
  cases h
  exact ⟨hS, p⟩

theorem or_self' {P : Prop} : P ∨ P → P := fun h => h.elim id id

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

theorem bindLoop_eq (F : Core) (pi : Bool) (t s : Expr) (Γ : LCtx) (σ : List Expr) (S : St) :
    bindLoop F pi t s Γ σ S =
      match bindParts pi t s with
      | some (dt, bt, ds, bs) => bindOne F dt ds bt bs Γ σ S (bindLoop F pi bt bs)
      | none => isDefEqOf F Γ (DeBruijn.instantiateRev t σ) (DeBruijn.instantiateRev s σ) S := by
  cases t <;> cases s <;> cases pi <;> rfl

theorem bindParts_none {pi : Bool} {t s : Expr} (h : bindParts pi t s = none) :
    (bindKind pi t && bindKind pi s) = false := by
  cases t <;> cases s <;> cases pi <;> simp_all [bindParts, bindKind]

theorem domEq_sound {D : Cfg} {F : Core} (hF : Sound D F) {Γ : LCtx} {σ : List Expr}
    {dt ds : Expr} {S : St} (hS : Good D S) :
    OK D (domEq F Γ σ dt ds S) (Deriv D (.dom σ dt ds)) := by
  unfold domEq
  cases h : eqE dt ds
  · exact (isDefEqOf_sound hF Γ _ _ S hS).mono .domDeq
  · rw [Whnf.eqE_iff] at h
    subst h
    exact OK.true' hS .domEq

theorem bindOne_sound {D : Cfg} {F : Core} (hF : Sound D F) {pi : Bool} {dt ds bt bs : Expr}
    {Γ : LCtx} {σ : List Expr} {S : St} {k : LCtx → List Expr → St → Option (Bool × St)}
    (hS : Good D S)
    (hk : ∀ Γ' x S1, Good D S1 → BindVar bt bs x →
      OK D (k Γ' (σ ++ [x]) S1) (Deriv D (.bind pi (σ ++ [x]) bt bs))) :
    OK D (bindOne F dt ds bt bs Γ σ S k)
      (Deriv D (.bind pi σ (mkBind pi dt bt) (mkBind pi ds bs))) := by
  unfold bindOne
  refine (OK.andB (Q := Deriv D (.dom σ dt ds) →
    Deriv D (.bind pi σ (mkBind pi dt bt) (mkBind pi ds bs))) (domEq_sound hF hS)
    fun S1 h1 => ?_).mono fun h => h.2 h.1
  cases hl : (hasLooseBVars bt || hasLooseBVars bs)
  · have hv : BindVar bt bs dontCare :=
      Or.inr ⟨rfl, (Bool.or_eq_false_iff.1 hl).1, (Bool.or_eq_false_iff.1 hl).2⟩
    exact (hk Γ dontCare S1 h1 hv).mono fun d dd => .bindStep dd hv d
  · have hv : BindVar bt bs (.fvar S1.next) := Or.inl ⟨_, rfl⟩
    exact (hk _ _ (bump S1) h1.bump hv).mono fun d dd => .bindStep dd hv d

theorem bindLoop_sound {D : Cfg} {F : Core} (hF : Sound D F) (pi : Bool) :
    ∀ (t s : Expr) (Γ : LCtx) (σ : List Expr) (S : St), Good D S →
      OK D (bindLoop F pi t s Γ σ S) (Deriv D (.bind pi σ t s)) := by
  intro t
  induction t with
  | lam dt bt _ ihb =>
    intro s Γ σ S hS
    rw [bindLoop_eq]
    cases hp : bindParts pi (.lam dt bt) s with
    | none => exact (isDefEqOf_sound hF Γ _ _ S hS).mono (Deriv.bindEnd (bindParts_none hp))
    | some q =>
      obtain ⟨dt', bt', ds, bs⟩ := q
      cases pi <;> cases s <;> simp [bindParts] at hp
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hp
      exact bindOne_sound (pi := false) hF hS fun Γ' x S1 h1 _ => ihb _ Γ' _ S1 h1
  | pi dt bt _ ihb =>
    intro s Γ σ S hS
    rw [bindLoop_eq]
    cases hp : bindParts pi (.pi dt bt) s with
    | none => exact (isDefEqOf_sound hF Γ _ _ S hS).mono (Deriv.bindEnd (bindParts_none hp))
    | some q =>
      obtain ⟨dt', bt', ds, bs⟩ := q
      cases pi <;> cases s <;> simp [bindParts] at hp
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hp
      exact bindOne_sound (pi := true) hF hS fun Γ' x S1 h1 _ => ihb _ Γ' _ S1 h1
  | _ =>
    intro s Γ σ S hS
    rw [bindLoop_eq]
    cases hp : bindParts pi _ s with
    | none => exact (isDefEqOf_sound hF Γ _ _ S hS).mono (Deriv.bindEnd (bindParts_none hp))
    | some q => cases s <;> simp [bindParts] at hp

/-! ## `quick_is_def_eq` -/

theorem quick_sound {D : Cfg} {F : Core} (hF : Sound D F) {Γ : LCtx} {t s : Expr} {S : St}
    (hS : Good D S) : OKL D (quick F Γ t s S) (Deriv D (.eq t s)) := by
  unfold quick
  cases hq : (eqE t s || pairIn S.succ t s)
  · dsimp only
    split
    · exact (bindLoop_sound hF false _ _ Γ [] S hS).lift.mono (Deriv.binding rfl rfl)
    · exact (bindLoop_sound hF true _ _ Γ [] S hS).lift.mono (Deriv.binding rfl rfl)
    · exact OKL.val hS Deriv.sort
    · exact (isDefEqOf_sound hF Γ _ _ S hS).lift.mono Deriv.mdata
    · exact OKL.val hS fun h => by rw [of_decide_eq_true h]; exact .refl _
    · exact OKL.undef hS
  · refine OKL.val hS fun _ => ?_
    simp only [Bool.or_eq_true] at hq
    rcases hq with h | h
    · rw [Whnf.eqE_iff.1 h]; exact .refl _
    · exact hS _ _ h

/-! ## Offsets and `reduce_nat` -/

theorem offset_sound {D : Cfg} {F : Core} (hF : Sound D F) {Γ : LCtx} {t s : Expr} {S : St}
    (hS : Good D S) : OKL D (offset F Γ t s S) (Deriv D (.eq t s)) := by
  unfold offset
  cases hz : (isNatZero t && isNatZero s)
  · dsimp only
    cases ht : isNatSucc t with
    | none => exact OKL.undef hS
    | some t' =>
      cases hs : isNatSucc s with
      | none => exact OKL.undef hS
      | some s' => exact (hF Γ t' s' S hS).lift.mono (Deriv.natSucc ht hs)
  · simp only [Bool.and_eq_true] at hz
    exact OKL.val hS fun _ => Deriv.natZero hz.1 hz.2

theorem natStep_sound {D : Cfg} {F : Core} (hF : Sound D F) {Γ : LCtx} {t s : Expr} {S : St}
    (hS : Good D S) : OKL D (natStep D F Γ t s S) (Deriv D (.eq t s)) := by
  unfold natStep
  cases hc : ((!DeBruijn.hasFVar t && !DeBruijn.hasFVar s) || D.eager)
  · exact OKL.undef hS
  · dsimp only
    cases ht : D.reduceNat Γ t with
    | none => exact OKL.none'
    | some ot =>
      cases ot with
      | some v => exact (hF Γ v s S hS).lift.mono (Deriv.redL (.nat ht))
      | none =>
        dsimp only
        cases hs : D.reduceNat Γ s with
        | none => exact OKL.none'
        | some os =>
          cases os with
          | some v => exact (hF Γ t v S hS).lift.mono (Deriv.redR (.nat hs))
          | none => exact OKL.undef hS

/-! ## The lazy delta step -/

theorem isDelta_some {C : Whnf.Cfg} {e : Expr} {ci : ConstInfo} (h : isDelta C e = some ci) :
    ∃ n ls, getAppFn e = .const n ls ∧ C.find n = some ci ∧ ci.kind.hasValue = true ∧
      ls.length = ci.lparams.length := by
  unfold isDelta at h
  split at h
  · rename_i n ls hf
    split at h
    · rename_i ci' hc
      split at h
      · rename_i hv
        cases h
        simp only [Bool.and_eq_true, beq_iff_eq] at hv
        exact ⟨n, ls, hf, hc, hv.1, hv.2⟩
      · cases h
    · cases h
  · cases h

theorem defEqArgs_sound {D : Cfg} {F : Core} (hF : Sound D F) (Γ : LCtx) :
    ∀ (t s : Expr) (S : St), Good D S →
      OK D (defEqArgs F Γ t s S) (Deriv D (.eq (getAppFn t) (getAppFn s)) → Deriv D (.eq t s)) := by
  intro t
  induction t with
  | app f a ihf _ =>
    intro s S hS
    cases s with
    | app g b =>
      exact (OK.andB (isDefEqOf_sound hF Γ a b S hS) fun S1 h1 => ihf g S1 h1).mono
        fun ⟨d, k⟩ h => .app (k h) d
    | _ => exact OK.false' hS
  | _ =>
    intro s S hS
    cases s with
    | app g b => exact OK.false' hS
    | _ => exact OK.true' hS id

theorem lazyArgs_sound {D : Cfg} {F : Core} (hF : Sound D F) {Γ : LCtx} {dt ds : ConstInfo}
    {t s : Expr} {S : St} (hS : Good D S) (ht : isDelta D.W t = some dt)
    (hs : isDelta D.W s = some ds) : OK D (lazyArgs F Γ dt t s S) (Deriv D (.eq t s)) := by
  obtain ⟨n, ls, hn, -⟩ := isDelta_some ht
  obtain ⟨n', ls', hn', -⟩ := isDelta_some hs
  unfold lazyArgs
  cases hc : (isApp t && isApp s && decide (headName t = headName s) && isRegular (hintsOf dt))
  · exact OK.false' hS
  · dsimp only
    cases hf : pairIn S.fail t s
    · dsimp only
      cases hl : levelsEq (headLevels t) (headLevels s)
      · exact OK.false' hS.addFail
      · dsimp only
        have hnn : n = n' := by
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
          have h3 := hc.1.2
          simp only [headName, hn, hn', Option.some.injEq] at h3
          exact h3
        subst hnn
        have hlv : levelsEq ls ls' = true := by simpa [headLevels, hn, hn'] using hl
        refine (OK.orB (defEqArgs_sound hF Γ t s S hS) fun S1 h1 =>
          OK.false' (P := False) h1.addFail).mono ?_
        rintro (k | h)
        · exact k (by rw [hn, hn']; exact .const hlv)
        · exact h.elim
    · exact OK.false' hS

theorem afterStep_sound {D : Cfg} {F : Core} (hF : Sound D F) {Γ : LCtx} {t s : Expr} {S : St}
    {st : Status} {t' s' : Expr} {S' : St} (hS : Good D S)
    (h : afterStep F Γ t s S = some (st, t', s', S')) :
    Good D S' ∧ t' = t ∧ s' = s ∧ (st = .eq → Deriv D (.eq t s)) := by
  have hq := quick_sound hF (Γ := Γ) (t := t) (s := s) hS
  unfold afterStep at h
  cases hr : quick F Γ t s S with
  | none => simp only [hr] at h; cases h
  | some r =>
    obtain ⟨ob, S1⟩ := r
    obtain ⟨g, d⟩ := hq _ _ hr
    rcases ob with _ | _ | _ <;> simp only [hr, Option.some.injEq, Prod.mk.injEq] at h <;>
      obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    · exact ⟨g, rfl, rfl, fun h => nomatch h⟩
    · exact ⟨g, rfl, rfl, fun h => nomatch h⟩
    · exact ⟨g, rfl, rfl, fun _ => d rfl⟩

theorem afterStep_goal {D : Cfg} {F : Core} (hF : Sound D F) {Γ : LCtx} {t s a b : Expr}
    {S1 : St} {st : Status} {t' s' : Expr} {S' : St} (hS : Good D S1) (ha : Reach D t a)
    (hb : Reach D s b) (h : afterStep F Γ a b S1 = some (st, t', s', S')) :
    Good D S' ∧ Reach D t t' ∧ Reach D s s' ∧ (st = .eq → Deriv D (.eq t' s')) := by
  obtain ⟨g, rfl, rfl, d⟩ := afterStep_sound hF hS h
  exact ⟨g, ha, hb, d⟩

theorem tryUnfoldProjApp_some {D : Cfg} {Γ : LCtx} {e e' : Expr}
    (h : tryUnfoldProjApp D Γ e = some (some e')) : D.whnfCore Γ false false e = some e' := by
  unfold tryUnfoldProjApp at h
  split at h
  · cases h
  · split at h
    · cases h
    · rename_i e'' he
      split at h
      · cases h
      · cases h
        exact he

theorem lazyStepG_sound {D : Cfg} {F : Core} (hF : Sound D F) (cmp : Hints → Hints → Ordering)
    {Γ : LCtx} {t s : Expr} {S : St} {st : Status} {t' s' : Expr} {S' : St} (hS : Good D S)
    (h : lazyStepG cmp D F Γ t s S = some (st, t', s', S')) :
    Good D S' ∧ Reach D t t' ∧ Reach D s s' ∧ (st = .eq → Deriv D (.eq t' s')) := by
  unfold lazyStepG at h
  cases hdt : isDelta D.W t with
  | none =>
    cases hds : isDelta D.W s with
    | none =>
      simp only [hdt, hds, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl⟩ := h
      exact ⟨hS, .refl _, .refl _, fun h => nomatch h⟩
    | some ds =>
      simp only [hdt, hds] at h
      cases hp : tryUnfoldProjApp D Γ t with
      | none => simp only [hp] at h; cases h
      | some o =>
        cases o with
        | some t1 =>
          simp only [hp] at h
          exact afterStep_goal hF hS (.single (.core (tryUnfoldProjApp_some hp))) (.refl _) h
        | none =>
          simp only [hp] at h
          cases hu : unfoldCheap D Γ s with
          | none => simp only [hu] at h; cases h
          | some s1 =>
            simp only [hu] at h
            exact afterStep_goal hF hS (.refl _) (reach_unfoldCheap hu) h
  | some dt =>
    cases hds : isDelta D.W s with
    | none =>
      simp only [hdt, hds] at h
      cases hp : tryUnfoldProjApp D Γ s with
      | none => simp only [hp] at h; cases h
      | some o =>
        cases o with
        | some s1 =>
          simp only [hp] at h
          exact afterStep_goal hF hS (.refl _) (.single (.core (tryUnfoldProjApp_some hp))) h
        | none =>
          simp only [hp] at h
          cases hu : unfoldCheap D Γ t with
          | none => simp only [hu] at h; cases h
          | some t1 =>
            simp only [hu] at h
            exact afterStep_goal hF hS (reach_unfoldCheap hu) (.refl _) h
    | some ds =>
      simp only [hdt, hds] at h
      cases hc : cmp (hintsOf dt) (hintsOf ds) with
      | lt =>
        simp only [hc] at h
        cases hu : unfoldCheap D Γ t with
        | none => simp only [hu] at h; cases h
        | some t1 =>
          simp only [hu] at h
          exact afterStep_goal hF hS (reach_unfoldCheap hu) (.refl _) h
      | gt =>
        simp only [hc] at h
        cases hu : unfoldCheap D Γ s with
        | none => simp only [hu] at h; cases h
        | some s1 =>
          simp only [hu] at h
          exact afterStep_goal hF hS (.refl _) (reach_unfoldCheap hu) h
      | eq =>
        simp only [hc] at h
        have ha := lazyArgs_sound hF (Γ := Γ) hS hdt hds
        cases hr : lazyArgs F Γ dt t s S with
        | none => simp only [hr] at h; cases h
        | some r =>
          obtain ⟨b, S1⟩ := r
          obtain ⟨g1, d⟩ := ha _ _ hr
          cases b with
          | true =>
            simp only [hr, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl, rfl, rfl⟩ := h
            exact ⟨g1, .refl _, .refl _, fun _ => d rfl⟩
          | false =>
            simp only [hr] at h
            cases hu : unfoldCheap D Γ t with
            | none => simp only [hu] at h; cases h
            | some t1 =>
              cases hv : unfoldCheap D Γ s with
              | none => simp only [hu, hv] at h; cases h
              | some s1 =>
                simp only [hu, hv] at h
                exact afterStep_goal hF g1 (reach_unfoldCheap hu) (reach_unfoldCheap hv) h

theorem lazyStep_sound {D : Cfg} {F : Core} (hF : Sound D F) {Γ : LCtx} {t s : Expr} {S : St}
    {st : Status} {t' s' : Expr} {S' : St} (hS : Good D S)
    (h : lazyStep D F Γ t s S = some (st, t', s', S')) :
    Good D S' ∧ Reach D t t' ∧ Reach D s s' ∧ (st = .eq → Deriv D (.eq t' s')) :=
  lazyStepG_sound hF cmpHints hS h

/-! ## Lazy delta -/

theorem lazyLoop_sound {D : Cfg} {F : Core} (hF : Sound D F) (Γ : LCtx) :
    ∀ (m : Nat) (t s : Expr) (S : St) (ob : Option Bool) (t' s' : Expr) (S' : St), Good D S →
      lazyLoop D F Γ m t s S = some (ob, t', s', S') →
      Good D S' ∧ Reach D t t' ∧ Reach D s s' ∧ (ob = some true → Deriv D (.eq t s)) := by
  intro m
  induction m with
  | zero => intro t s S ob t' s' S' _ h; cases h
  | succ m ih =>
    intro t s S ob t' s' S' hS h
    have ho := offset_sound hF (Γ := Γ) (t := t) (s := s) hS
    unfold lazyLoop at h
    cases hr : offset F Γ t s S with
    | none => simp only [hr] at h; cases h
    | some r =>
      obtain ⟨ob1, S1⟩ := r
      obtain ⟨g1, d1⟩ := ho _ _ hr
      cases ob1 with
      | some b =>
        simp only [hr, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl, rfl⟩ := h
        exact ⟨g1, .refl _, .refl _, d1⟩
      | none =>
        simp only [hr] at h
        have hn := natStep_sound hF (Γ := Γ) (t := t) (s := s) g1
        cases hr2 : natStep D F Γ t s S1 with
        | none => simp only [hr2] at h; cases h
        | some r2 =>
          obtain ⟨ob2, S2⟩ := r2
          obtain ⟨g2, d2⟩ := hn _ _ hr2
          cases ob2 with
          | some b =>
            simp only [hr2, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl, rfl, rfl⟩ := h
            exact ⟨g2, .refl _, .refl _, d2⟩
          | none =>
            simp only [hr2] at h
            cases hl : lazyStep D F Γ t s S2 with
            | none => simp only [hl] at h; cases h
            | some r =>
              obtain ⟨st, t1, s1, S3⟩ := r
              obtain ⟨g3, rt, rs, d⟩ := lazyStep_sound hF g2 hl
              cases st with
              | cont =>
                simp only [hl] at h
                obtain ⟨g, rt', rs', d'⟩ := ih t1 s1 S3 ob t' s' S' g3 h
                exact ⟨g, rt.trans rt', rs.trans rs', fun hb => Deriv.reach rt rs (d' hb)⟩
              | unknown =>
                simp only [hl, Option.some.injEq, Prod.mk.injEq] at h
                obtain ⟨rfl, rfl, rfl, rfl⟩ := h
                exact ⟨g3, rt, rs, fun h => nomatch h⟩
              | eq =>
                simp only [hl, Option.some.injEq, Prod.mk.injEq] at h
                obtain ⟨rfl, rfl, rfl, rfl⟩ := h
                exact ⟨g3, rt, rs, fun _ => Deriv.reach rt rs (d rfl)⟩
              | diff =>
                simp only [hl, Option.some.injEq, Prod.mk.injEq] at h
                obtain ⟨rfl, rfl, rfl, rfl⟩ := h
                exact ⟨g3, rt, rs, fun h => nomatch h⟩

theorem projFallback_sound {D : Cfg} {F : Core} (hF : Sound D F) {Γ : LCtx} {sn : Name}
    {i : Nat} {t s : Expr} {S : St} (hS : Good D S) :
    OK D (projFallback D F Γ sn i t s S) (Deriv D (.eq (.proj sn i t) (.proj sn i s))) := by
  unfold projFallback
  cases hi : toProjIdx i
  · exact (hF Γ t s S hS).mono Deriv.proj
  · dsimp only
    cases hx : reduceProjCore D.W t sn i with
    | none => exact OK.none'
    | some ox =>
      cases ox with
      | none => exact (hF Γ t s S hS).mono Deriv.proj
      | some x =>
        dsimp only
        cases hy : reduceProjCore D.W s sn i with
        | none => exact OK.none'
        | some oy =>
          cases oy with
          | none => exact (hF Γ t s S hS).mono Deriv.proj
          | some y =>
            exact (hF Γ x y S hS).mono fun d => .redL (.projRed hi hx) (.redR (.projRed hi hy) d)

theorem lazyProj_sound {D : Cfg} {F : Core} (hF : Sound D F) (Γ : LCtx) (sn : Name) (i : Nat) :
    ∀ (m : Nat) (t s : Expr) (S : St), Good D S →
      OK D (lazyProj D F Γ sn i m t s S) (Deriv D (.eq (.proj sn i t) (.proj sn i s))) := by
  intro m
  induction m with
  | zero => intro t s S _; exact OK.none'
  | succ m ih =>
    intro t s S hS
    unfold lazyProj
    cases hl : lazyStep D F Γ t s S with
    | none => exact OK.none'
    | some r =>
      obtain ⟨st, t', s', S1⟩ := r
      obtain ⟨g, rt, rs, d⟩ := lazyStep_sound hF hS hl
      have tr : Deriv D (.eq (.proj sn i t') (.proj sn i s')) →
          Deriv D (.eq (.proj sn i t) (.proj sn i s)) := Deriv.reach rt.proj rs.proj
      cases st with
      | cont => exact (ih t' s' S1 g).mono tr
      | unknown => exact (projFallback_sound hF g).mono tr
      | eq => exact OK.true' g (.proj (Deriv.reach rt rs (d rfl)))
      | diff => exact (projFallback_sound hF g).mono tr

/-! ## The remaining rules -/

theorem boolTrue_sound {D : Cfg} {Γ : LCtx} {t s : Expr} (h : boolTrueStep D Γ t s = some true) :
    Deriv D (.eq t s) := by
  unfold boolTrueStep at h
  cases hc : ((!DeBruijn.hasFVar t || D.eager) && isConstOf s boolTrueN)
  · simp only [hc] at h; cases h
  · simp only [hc] at h
    cases hw : D.whnf Γ t with
    | none => simp only [hw] at h; cases h
    | some w =>
      simp only [hw, Option.some.injEq] at h
      simp only [Bool.and_eq_true] at hc
      exact Deriv.boolTrue hw h hc.2

theorem proofIrrel_sound {D : Cfg} {F : Core} (hF : Sound D F) {Γ : LCtx} {t s : Expr} {S : St}
    (hS : Good D S) : OKL D (proofIrrel D F Γ t s S) (Deriv D (.eq t s)) := by
  unfold proofIrrel
  cases hT : D.infer Γ t with
  | none => exact OKL.none'
  | some T =>
    dsimp only
    cases hp : isProp D Γ T with
    | none => exact OKL.none'
    | some b =>
      cases b with
      | false => exact OKL.undef hS
      | true =>
        dsimp only
        cases hU : D.infer Γ s with
        | none => exact OKL.none'
        | some U => exact (isDefEqOf_sound hF Γ T U S hS).lift.mono (Deriv.proofIrrel hT hp hU)

theorem atomSame_sound {D : Cfg} {t s : Expr} (h : atomSame t s = true) : Deriv D (.eq t s) := by
  cases t <;> cases s <;> simp only [atomSame, Bool.false_eq_true] at h
  · simp only [decide_eq_true_eq] at h
    subst h
    exact .refl _
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨rfl, h⟩ := h
    exact .const h

theorem projCase_sound {D : Cfg} {F : Core} (hF : Sound D F) (n : Nat) {Γ : LCtx} {t s : Expr}
    {S : St} (hS : Good D S) : OK D (projCase D F n Γ t s S) (Deriv D (.eq t s)) := by
  unfold projCase
  split
  · rename_i sn i a sn' i' b
    cases hc : (decide (sn = sn') && decide (i = i'))
    · exact OK.false' hS
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      obtain ⟨rfl, rfl⟩ := hc
      exact lazyProj_sound hF Γ sn i n a b S hS
  · exact OK.false' hS

theorem argsLoop_sound {D : Cfg} {F : Core} (hF : Sound D F) (Γ : LCtx) :
    ∀ (as bs : List Expr) (f g : Expr) (S : St), Good D S → as.length = bs.length →
      OK D (argsLoop F Γ as bs S) (Deriv D (.eq f g) → Deriv D (.eq (mkAppN f as) (mkAppN g bs)))
  | [], [], _, _, _, hS, _ => OK.true' hS id
  | a :: as, b :: bs, f, g, S, hS, hl =>
    (OK.andB (isDefEqOf_sound hF Γ a b S hS) fun S1 h1 =>
      argsLoop_sound hF Γ as bs (.app f a) (.app g b) S1 h1 (Nat.succ.inj hl)).mono
      fun ⟨d, k⟩ hfg => k (.app hfg d)
  | [], _ :: _, _, _, _, _, hl => (Nat.succ_ne_zero _ hl.symm).elim
  | _ :: _, [], _, _, _, _, hl => (Nat.succ_ne_zero _ hl).elim

theorem defEqApp_sound {D : Cfg} {F : Core} (hF : Sound D F) {Γ : LCtx} {t s : Expr} {S : St}
    (hS : Good D S) : OK D (defEqApp F Γ t s S) (Deriv D (.eq t s)) := by
  unfold defEqApp
  cases hc : (isApp t && isApp s)
  · exact OK.false' hS
  · dsimp only
    refine (OK.andB (Q := Deriv D (.eq (getAppFn t) (getAppFn s)) → Deriv D (.eq t s))
      (isDefEqOf_sound hF Γ _ _ S hS) fun S1 h1 => ?_).mono fun h => h.2 h.1
    cases hl : decide ((getAppArgs t).length = (getAppArgs s).length)
    · exact OK.false' h1
    · dsimp only
      have := argsLoop_sound hF Γ (getAppArgs t) (getAppArgs s) (getAppFn t) (getAppFn s) S1 h1
        (of_decide_eq_true hl)
      rw [Expr.Expr.mkAppN_getApp, Expr.Expr.mkAppN_getApp] at this
      exact this

theorem etaCore_sound {D : Cfg} {F : Core} (hF : Sound D F) {Γ : LCtx} {t s : Expr} {S : St}
    (hS : Good D S) : OK D (etaCore D F Γ t s S) (Deriv D (.eq t s)) := by
  unfold etaCore
  cases hc : (isLam t && !isLam s)
  · exact OK.false' hS
  · dsimp only
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
    have h1 : isLam t = true := hc.1
    have h2 : isLam s = false := hc.2
    cases hT : D.infer Γ s with
    | none => exact OK.none'
    | some T =>
      dsimp only
      cases hw : D.whnf Γ T with
      | none => exact OK.none'
      | some W =>
        cases W with
        | pi d b => exact (isDefEqOf_sound hF Γ _ _ S hS).mono (Deriv.eta h1 h2 hT hw)
        | _ => exact OK.false' hS

theorem eta_sound {D : Cfg} {F : Core} (hF : Sound D F) {Γ : LCtx} {t s : Expr} {S : St}
    (hS : Good D S) : OK D (eta D F Γ t s S) (Deriv D (.eq t s)) :=
  (OK.orB (etaCore_sound hF hS) fun _ h1 => etaCore_sound hF h1).mono fun h => h.elim id .symm

theorem fieldsLoop_sound {D : Cfg} {F : Core} (hF : Sound D F) (Γ : LCtx) (I : Name) (t : Expr) :
    ∀ (as : List Expr) (j : Nat) (S : St), Good D S →
      OK D (fieldsLoop F Γ I t j as S)
        (∀ k a, nth? as k = some a → Deriv D (.eq (.proj I (j + k) t) a))
  | [], _, _, hS => OK.true' hS fun k a h => by cases k <;> cases h
  | a :: as, j, S, hS =>
    (OK.andB (isDefEqOf_sound hF Γ _ _ S hS) fun S1 h1 =>
      fieldsLoop_sound hF Γ I t as (j + 1) S1 h1).mono fun ⟨d, k⟩ => by
      intro k' a' h
      cases k' with
      | zero => cases h; exact d
      | succ k' =>
        have := k k' a' h
        rw [Nat.add_right_comm] at this
        exact this

theorem etaStructCore_sound {D : Cfg} {F : Core} (hF : Sound D F) {Γ : LCtx} {t s : Expr}
    {S : St} (hS : Good D S) : OK D (etaStructCore D F Γ t s S) (Deriv D (.eq t s)) := by
  unfold etaStructCore
  cases hf : getAppFn s with
  | const c ls =>
    dsimp only
    cases hc : D.W.find c with
    | none => exact OK.none'
    | some ci =>
      dsimp only
      cases hk : ci.kind with
      | ctor I np =>
        dsimp only
        cases hb : (decide ((getAppArgs s).length = np + D.W.E.ctorNFields c) &&
            D.W.E.nonRecStruct I)
        · exact OK.false' hS
        · simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
          cases hT : D.infer Γ t with
          | none => exact OK.none'
          | some T =>
            cases hU : D.infer Γ s with
            | none => exact OK.none'
            | some U =>
              exact (OK.andB (isDefEqOf_sound hF Γ T U S hS) fun S1 h1 =>
                fieldsLoop_sound hF Γ I t _ 0 S1 h1).mono fun ⟨d, k⟩ =>
                Deriv.etaStruct hf hc hk hb.1 hb.2 hT hU d fun j a h => by
                  have := k j a h
                  rw [Nat.zero_add] at this
                  exact this
      | _ => exact OK.false' hS
  | _ => exact OK.false' hS

theorem etaStruct_sound {D : Cfg} {F : Core} (hF : Sound D F) {Γ : LCtx} {t s : Expr} {S : St}
    (hS : Good D S) : OK D (etaStruct D F Γ t s S) (Deriv D (.eq t s)) :=
  (OK.orB (etaStructCore_sound hF hS) fun _ h1 => etaStructCore_sound hF h1).mono
    fun h => h.elim id .symm

theorem strCore_sound {D : Cfg} {F : Core} (hF : Sound D F) {Γ : LCtx} {t s : Expr} {S : St}
    (hS : Good D S) : OKL D (strCore D F Γ t s S) (Deriv D (.eq t s)) := by
  unfold strCore
  cases hu : D.strLit t with
  | none => exact OKL.undef hS
  | some u =>
    cases s with
    | app f a =>
      dsimp only
      cases hf : eqE f strMkC
      · exact OKL.undef hS
      · rw [Whnf.eqE_iff] at hf
        subst hf
        dsimp only
        cases hw : D.whnf Γ u with
        | none => exact OKL.none'
        | some w => exact (hF Γ w _ S hS).lift.mono (Deriv.str hu hw)
    | _ => exact OKL.undef hS

theorem strExp_sound {D : Cfg} {F : Core} (hF : Sound D F) {Γ : LCtx} {t s : Expr} {S : St}
    (hS : Good D S) : OKL D (strExp D F Γ t s S) (Deriv D (.eq t s)) := by
  have h1 := strCore_sound hF (Γ := Γ) (t := t) (s := s) hS
  unfold strExp
  cases hr : strCore D F Γ t s S with
  | none => exact OKL.none'
  | some r =>
    obtain ⟨ob, S1⟩ := r
    rw [hr] at h1
    cases ob with
    | none => exact (strCore_sound hF (h1 _ _ rfl).1).mono Deriv.symm
    | some b => exact h1

theorem unitLike_sound {D : Cfg} {F : Core} (hF : Sound D F) {Γ : LCtx} {t s : Expr} {S : St}
    (hS : Good D S) : OK D (unitLike D F Γ t s S) (Deriv D (.eq t s)) := by
  unfold unitLike
  cases hT0 : D.infer Γ t with
  | none => exact OK.none'
  | some T0 =>
    dsimp only
    cases hT : D.whnf Γ T0 with
    | none => exact OK.none'
    | some T =>
      dsimp only
      cases hI : getAppFn T with
      | const I ls =>
        dsimp only
        cases hn : D.W.E.nonRecStruct I
        · exact OK.false' hS
        · dsimp only
          cases hc : D.W.E.firstCtor I with
          | none => exact OK.none'
          | some c =>
            dsimp only
            cases hz : decide (D.W.E.ctorNFields c = 0)
            · exact OK.false' hS
            · dsimp only
              cases hU : D.infer Γ s with
              | none => exact OK.none'
              | some U =>
                exact (hF Γ T U S hS).mono
                  (Deriv.unitLike hT0 hT hI hn hc (of_decide_eq_true hz) hU)
      | _ => exact OK.false' hS

theorem tail_sound {D : Cfg} {F : Core} (hF : Sound D F) {Γ : LCtx} {t s : Expr} {S : St}
    (hS : Good D S) : OK D (tail D F Γ t s S) (Deriv D (.eq t s)) :=
  (OK.orB (defEqApp_sound hF hS) fun _ h1 =>
    (OK.orB (eta_sound hF h1) fun _ h2 =>
      (OK.orB (etaStruct_sound hF h2) fun _ h3 =>
        (OKL.orL (strExp_sound hF h3) fun _ h4 => unitLike_sound hF h4).mono or_self').mono
        or_self').mono or_self').mono or_self'

theorem afterLazy_sound {D : Cfg} {F : Core} (hF : Sound D F) (n : Nat) {Γ : LCtx} {t s : Expr}
    {S : St} (hS : Good D S) : OK D (afterLazy D F n Γ t s S) (Deriv D (.eq t s)) := by
  unfold afterLazy
  cases ha : atomSame t s
  · dsimp only
    refine (OK.orB (projCase_sound hF n hS) fun S1 h1 => ?_).mono or_self'
    cases ht : D.whnfCore Γ false false t with
    | none => exact OK.none'
    | some t' =>
      cases hs : D.whnfCore Γ false false s with
      | none => exact OK.none'
      | some s' =>
        dsimp only
        cases he : (eqE t' t && eqE s' s)
        · exact (hF Γ t' s' S1 h1).mono fun d => .redL (.core ht) (.redR (.core hs) d)
        · exact tail_sound hF h1
  · exact OK.true' hS (atomSame_sound ha)

theorem lazyThen_sound {D : Cfg} {F : Core} (hF : Sound D F) (n : Nat) {Γ : LCtx} {t s : Expr}
    {S : St} (hS : Good D S) : OK D (lazyThen D F n Γ t s S) (Deriv D (.eq t s)) := by
  unfold lazyThen
  cases hl : lazyLoop D F Γ n t s S with
  | none => exact OK.none'
  | some r =>
    obtain ⟨ob, t', s', S1⟩ := r
    obtain ⟨g, rt, rs, d⟩ := lazyLoop_sound hF Γ n t s S ob t' s' S1 hS hl
    cases ob with
    | none => exact (afterLazy_sound hF n g).mono (Deriv.reach rt rs)
    | some b => exact OK.of g fun hb => d (by rw [hb])

theorem quickAgain_sound {D : Cfg} {F : Core} (hF : Sound D F) {Γ : LCtx} {t s tn sn : Expr}
    {S : St} (hS : Good D S) : OKL D (quickAgain F Γ t s tn sn S) (Deriv D (.eq tn sn)) := by
  unfold quickAgain
  cases eqE tn t && eqE sn s
  · exact quick_sound hF hS
  · exact OKL.undef hS

theorem afterCore_sound {D : Cfg} {F : Core} (hF : Sound D F) (n : Nat) {Γ : LCtx}
    {t s tn sn : Expr} {S : St} (hS : Good D S) (htn : D.whnfCore Γ false true t = some tn)
    (hsn : D.whnfCore Γ false true s = some sn) :
    OK D (afterCore D F n Γ t s tn sn S) (Deriv D (.eq t s)) :=
  (OKL.orL (quickAgain_sound hF hS) fun _ h1 =>
    (OKL.orL (proofIrrel_sound hF h1) fun _ h2 => lazyThen_sound hF n h2).mono or_self').mono
    fun h => Deriv.redL (.core htn) (Deriv.redR (.core hsn) (or_self' h))

theorem coreStep_sound {D : Cfg} {F : Core} (hF : Sound D F) (n : Nat) :
    Sound D (coreStep D F n) := by
  intro Γ t s S hS
  refine (OKL.orL (quick_sound hF hS) fun S1 h1 => ?_).mono or_self'
  cases hb : boolTrueStep D Γ t s with
  | none => exact OK.none'
  | some b =>
    cases b with
    | true => exact OK.true' h1 (boolTrue_sound hb)
    | false =>
      dsimp only
      cases htn : D.whnfCore Γ false true t with
      | none => exact OK.none'
      | some tn =>
        cases hsn : D.whnfCore Γ false true s with
        | none => exact OK.none'
        | some sn => exact afterCore_sound hF n h1 htn hsn

theorem defEqCore_sound (D : Cfg) : ∀ n, Sound D (defEqCore D n)
  | 0 => fun _ _ _ _ _ => OK.none'
  | n + 1 => coreStep_sound (defEqCore_sound D n) n

/-- (a) Soundness skeleton. Every `true` answer of `is_def_eq` has a derivation from the
documented rules, provided the success cache it starts from holds only derivable pairs; the
cache it leaves does too. -/
theorem isDefEq_sound {D : Cfg} {n : Nat} {Γ : LCtx} {t s : Expr} {S S' : St} (hS : Good D S)
    (h : isDefEq D n Γ t s S = some (true, S')) : DefEqDeriv D t s ∧ Good D S' :=
  let ⟨g, d⟩ := isDefEqOf_sound (defEqCore_sound D n) Γ t s S hS true S' h
  ⟨d rfl, g⟩

/-- (a) From an empty success cache, as at the start of every kernel check. -/
theorem isDefEq_deriv {D : Cfg} {n : Nat} {Γ : LCtx} {t s : Expr} {k : Nat}
    {fl : List (Expr × Expr)} {S' : St} (h : isDefEq D n Γ t s ⟨k, [], fl⟩ = some (true, S')) :
    DefEqDeriv D t s :=
  (isDefEq_sound (Good.empty D k fl) h).1

/-! ## (b) The lazy delta step unfolds by height, and only definitions and theorems -/

/-- (b) On two regular definitions, `compare` unfolds the greater height, and both on a tie. -/
theorem cmpHints_regular (a b : Nat) :
    (cmpHints (.regular a) (.regular b) = .lt ↔ b < a) ∧
    (cmpHints (.regular a) (.regular b) = .gt ↔ a < b) ∧
    (cmpHints (.regular a) (.regular b) = .eq ↔ a = b) := by
  unfold cmpHints
  by_cases hab : a = b
  · subst hab
    simp [Nat.lt_irrefl]
  · by_cases hba : b < a
    · have : ¬ a < b := Nat.lt_asymm hba
      simp [hab, hba, this]
    · have : a < b := (Nat.lt_or_gt_of_ne hab).resolve_right hba
      simp [hab, hba, this]

/-- (b) A definition of any hints is unfolded before a theorem or an opaque-hinted definition,
and an abbreviation before a regular definition. -/
theorem cmpHints_order :
    cmpHints .abbrev .opaque = .lt ∧ (∀ a, cmpHints (.regular a) .opaque = .lt) ∧
    (∀ a, cmpHints .abbrev (.regular a) = .lt) := ⟨rfl, fun _ => rfl, fun _ => rfl⟩

/-- A theorem has opaque hints (declaration.cpp 294-299). -/
theorem hintsOf_thm {ci : ConstInfo} {v : Expr} (h : ci.kind = .thm v) : hintsOf ci = .opaque := by
  simp [hintsOf, h]

theorem afterStep_terms {F : Core} {Γ : LCtx} {a b : Expr} {S : St} {st : Status} {t' s' : Expr}
    {S' : St} (h : afterStep F Γ a b S = some (st, t', s', S')) : t' = a ∧ s' = b := by
  unfold afterStep at h
  split at h <;> simp only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h <;>
    exact ⟨h.2.1.symm, h.2.2.1.symm⟩

theorem unfoldCheap_some {D : Cfg} {Γ : LCtx} {e e' : Expr} (h : unfoldCheap D Γ e = some e') :
    ∃ u, unfoldDefinition D.W e = some u ∧ D.whnfCore Γ false true u = some e' := by
  unfold unfoldCheap at h
  split at h
  · cases h
  · rename_i u hu
    exact ⟨u, hu, h⟩

theorem tryUnfoldProjApp_proj {D : Cfg} {Γ : LCtx} {e e' : Expr}
    (h : tryUnfoldProjApp D Γ e = some (some e')) :
    isProjE (getAppFn e) = true ∧ D.whnfCore Γ false false e = some e' := by
  refine ⟨?_, tryUnfoldProjApp_some h⟩
  unfold tryUnfoldProjApp at h
  cases hp : isProjE (getAppFn e)
  · simp only [hp] at h; cases h
  · rfl

/-- What the lazy step did to one side: nothing, an unfolding followed by the cheap `whnf_core`,
or `whnf_core` of a projection-headed application. -/
def Changed (D : Cfg) (Γ : LCtx) (e e' : Expr) : Prop :=
  e' = e ∨ (∃ u, unfoldDefinition D.W e = some u ∧ D.whnfCore Γ false true u = some e') ∨
    (isProjE (getAppFn e) = true ∧ D.whnfCore Γ false false e = some e')

theorem lazyStepG_changed {cmp : Hints → Hints → Ordering} {D : Cfg} {F : Core} {Γ : LCtx}
    {t s : Expr} {S : St} {st : Status} {t' s' : Expr} {S' : St}
    (h : lazyStepG cmp D F Γ t s S = some (st, t', s', S')) :
    Changed D Γ t t' ∧ Changed D Γ s s' := by
  unfold lazyStepG at h
  cases hdt : isDelta D.W t with
  | none =>
    cases hds : isDelta D.W s with
    | none =>
      simp only [hdt, hds, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl⟩ := h
      exact ⟨.inl rfl, .inl rfl⟩
    | some ds =>
      simp only [hdt, hds] at h
      cases hp : tryUnfoldProjApp D Γ t with
      | none => simp only [hp] at h; cases h
      | some o =>
        cases o with
        | some t1 =>
          simp only [hp] at h
          obtain ⟨rfl, rfl⟩ := afterStep_terms h
          exact ⟨.inr (.inr (tryUnfoldProjApp_proj hp)), .inl rfl⟩
        | none =>
          simp only [hp] at h
          cases hu : unfoldCheap D Γ s with
          | none => simp only [hu] at h; cases h
          | some s1 =>
            simp only [hu] at h
            obtain ⟨rfl, rfl⟩ := afterStep_terms h
            exact ⟨.inl rfl, .inr (.inl (unfoldCheap_some hu))⟩
  | some dt =>
    cases hds : isDelta D.W s with
    | none =>
      simp only [hdt, hds] at h
      cases hp : tryUnfoldProjApp D Γ s with
      | none => simp only [hp] at h; cases h
      | some o =>
        cases o with
        | some s1 =>
          simp only [hp] at h
          obtain ⟨rfl, rfl⟩ := afterStep_terms h
          exact ⟨.inl rfl, .inr (.inr (tryUnfoldProjApp_proj hp))⟩
        | none =>
          simp only [hp] at h
          cases hu : unfoldCheap D Γ t with
          | none => simp only [hu] at h; cases h
          | some t1 =>
            simp only [hu] at h
            obtain ⟨rfl, rfl⟩ := afterStep_terms h
            exact ⟨.inr (.inl (unfoldCheap_some hu)), .inl rfl⟩
    | some ds =>
      simp only [hdt, hds] at h
      cases hc : cmp (hintsOf dt) (hintsOf ds) with
      | lt =>
        simp only [hc] at h
        cases hu : unfoldCheap D Γ t with
        | none => simp only [hu] at h; cases h
        | some t1 =>
          simp only [hu] at h
          obtain ⟨rfl, rfl⟩ := afterStep_terms h
          exact ⟨.inr (.inl (unfoldCheap_some hu)), .inl rfl⟩
      | gt =>
        simp only [hc] at h
        cases hu : unfoldCheap D Γ s with
        | none => simp only [hu] at h; cases h
        | some s1 =>
          simp only [hu] at h
          obtain ⟨rfl, rfl⟩ := afterStep_terms h
          exact ⟨.inl rfl, .inr (.inl (unfoldCheap_some hu))⟩
      | eq =>
        simp only [hc] at h
        cases hr : lazyArgs F Γ dt t s S with
        | none => simp only [hr] at h; cases h
        | some r =>
          obtain ⟨b, S1⟩ := r
          cases b with
          | true =>
            simp only [hr, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl, rfl, rfl⟩ := h
            exact ⟨.inl rfl, .inl rfl⟩
          | false =>
            simp only [hr] at h
            cases hu : unfoldCheap D Γ t with
            | none => simp only [hu] at h; cases h
            | some t1 =>
              cases hv : unfoldCheap D Γ s with
              | none => simp only [hu, hv] at h; cases h
              | some s1 =>
                simp only [hu, hv] at h
                obtain ⟨rfl, rfl⟩ := afterStep_terms h
                exact ⟨.inr (.inl (unfoldCheap_some hu)), .inr (.inl (unfoldCheap_some hv))⟩

/-- (b) When both sides are delta targets and `compare` orders the left first (the greater
height, or the left a definition and the right a theorem or opaque-hinted, or the left an
abbreviation), the step unfolds the left side only. -/
theorem lazyStepG_lt {cmp : Hints → Hints → Ordering} {D : Cfg} {F : Core} {Γ : LCtx}
    {t s : Expr} {S : St} {dt ds : ConstInfo} {st : Status} {t' s' : Expr} {S' : St}
    (hdt : isDelta D.W t = some dt) (hds : isDelta D.W s = some ds)
    (hc : cmp (hintsOf dt) (hintsOf ds) = .lt)
    (h : lazyStepG cmp D F Γ t s S = some (st, t', s', S')) :
    s' = s ∧ ∃ u, unfoldDefinition D.W t = some u ∧ D.whnfCore Γ false true u = some t' := by
  unfold lazyStepG at h
  simp only [hdt, hds, hc] at h
  cases hu : unfoldCheap D Γ t with
  | none => simp only [hu] at h; cases h
  | some t1 =>
    simp only [hu] at h
    obtain ⟨rfl, rfl⟩ := afterStep_terms h
    exact ⟨rfl, unfoldCheap_some hu⟩

/-- (b) The mirror image: the right side only. -/
theorem lazyStepG_gt {cmp : Hints → Hints → Ordering} {D : Cfg} {F : Core} {Γ : LCtx}
    {t s : Expr} {S : St} {dt ds : ConstInfo} {st : Status} {t' s' : Expr} {S' : St}
    (hdt : isDelta D.W t = some dt) (hds : isDelta D.W s = some ds)
    (hc : cmp (hintsOf dt) (hintsOf ds) = .gt)
    (h : lazyStepG cmp D F Γ t s S = some (st, t', s', S')) :
    t' = t ∧ ∃ u, unfoldDefinition D.W s = some u ∧ D.whnfCore Γ false true u = some s' := by
  unfold lazyStepG at h
  simp only [hdt, hds, hc] at h
  cases hu : unfoldCheap D Γ s with
  | none => simp only [hu] at h; cases h
  | some s1 =>
    simp only [hu] at h
    obtain ⟨rfl, rfl⟩ := afterStep_terms h
    exact ⟨rfl, unfoldCheap_some hu⟩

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
  unfold lazyStepG at h
  simp only [hdt, hds, hc] at h
  cases hr : lazyArgs F Γ dt t s S with
  | none => simp only [hr] at h; cases h
  | some r =>
    obtain ⟨b, S1⟩ := r
    cases b with
    | true =>
      simp only [hr, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl⟩ := h
      exact .inl ⟨rfl, rfl, rfl⟩
    | false =>
      simp only [hr] at h
      cases hu : unfoldCheap D Γ t with
      | none => simp only [hu] at h; cases h
      | some t1 =>
        cases hv : unfoldCheap D Γ s with
        | none => simp only [hu, hv] at h; cases h
        | some s1 =>
          simp only [hu, hv] at h
          obtain ⟨rfl, rfl⟩ := afterStep_terms h
          exact .inr ⟨unfoldCheap_some hu, unfoldCheap_some hv⟩

/-- (b) The kernel's step on two regular definitions: the greater height is unfolded. -/
theorem lazyStep_higher {D : Cfg} {F : Core} {Γ : LCtx} {t s : Expr} {S : St}
    {dt ds : ConstInfo} {a b : Nat} {st : Status} {t' s' : Expr} {S' : St}
    (hdt : isDelta D.W t = some dt) (hds : isDelta D.W s = some ds)
    (ha : hintsOf dt = .regular a) (hb : hintsOf ds = .regular b) (hlt : b < a)
    (h : lazyStep D F Γ t s S = some (st, t', s', S')) :
    s' = s ∧ ∃ u, unfoldDefinition D.W t = some u ∧ D.whnfCore Γ false true u = some t' :=
  lazyStepG_lt hdt hds (by rw [ha, hb]; exact (cmpHints_regular a b).1.2 hlt) h

/-- (b) The mirror image. -/
theorem lazyStep_lower {D : Cfg} {F : Core} {Γ : LCtx} {t s : Expr} {S : St}
    {dt ds : ConstInfo} {a b : Nat} {st : Status} {t' s' : Expr} {S' : St}
    (hdt : isDelta D.W t = some dt) (hds : isDelta D.W s = some ds)
    (ha : hintsOf dt = .regular a) (hb : hintsOf ds = .regular b) (hlt : a < b)
    (h : lazyStep D F Γ t s S = some (st, t', s', S')) :
    t' = t ∧ ∃ u, unfoldDefinition D.W s = some u ∧ D.whnfCore Γ false true u = some s' :=
  lazyStepG_gt hdt hds (by rw [ha, hb]; exact (cmpHints_regular a b).2.1.2 hlt) h

/-- (b) Equal heights: the arguments answered, or both sides are unfolded. -/
theorem lazyStep_same {D : Cfg} {F : Core} {Γ : LCtx} {t s : Expr} {S : St}
    {dt ds : ConstInfo} {a : Nat} {st : Status} {t' s' : Expr} {S' : St}
    (hdt : isDelta D.W t = some dt) (hds : isDelta D.W s = some ds)
    (ha : hintsOf dt = .regular a) (hb : hintsOf ds = .regular a)
    (h : lazyStep D F Γ t s S = some (st, t', s', S')) :
    (t' = t ∧ s' = s ∧ lazyArgs F Γ dt t s S = some (true, S')) ∨
    ((∃ u, unfoldDefinition D.W t = some u ∧ D.whnfCore Γ false true u = some t') ∧
      (∃ u, unfoldDefinition D.W s = some u ∧ D.whnfCore Γ false true u = some s')) :=
  lazyStepG_eq hdt hds (by rw [ha, hb]; exact (cmpHints_regular a a).2.2.2 rfl) h

/-- (b) What the lazy step unfolds is a definition or a theorem (TB-K-WHNF, `unfold_kind`). -/
theorem changed_unfold_kind {D : Cfg} {Γ : LCtx} {e e' : Expr} (h : Changed D Γ e e') :
    e' = e ∨ (∃ n ls ci, getAppFn e = .const n ls ∧ D.W.find n = some ci ∧
      ((∃ v hs, ci.kind = .defn v hs) ∨ (∃ v, ci.kind = .thm v))) ∨
    (isProjE (getAppFn e) = true ∧ D.whnfCore Γ false false e = some e') := by
  rcases h with h | ⟨u, hu, _⟩ | h
  · exact .inl h
  · exact .inr (.inl (Whnf.unfold_kind hu))
  · exact .inr (.inr h)

/-- (b) A side headed by a constant without a value (an opaque constant, an axiom, an inductive
type, a constructor, a recursor) is never changed by the lazy step (TB-K-WHNF,
`unfold_noValue`). -/
theorem changed_noValue {D : Cfg} {Γ : LCtx} {e e' : Expr} {n : Name} {ls : List Level}
    {ci : ConstInfo} (he : getAppFn e = .const n ls) (hf : D.W.find n = some ci)
    (hv : ci.kind.hasValue = false) (h : Changed D Γ e e') : e' = e := by
  rcases h with h | ⟨u, hu, _⟩ | ⟨hp, _⟩
  · exact h
  · rw [Whnf.unfold_noValue he hf hv] at hu; cases hu
  · rw [he] at hp; cases hp

/-- (b) In particular the lazy step never unfolds an opaque constant or an axiom, on either
side. -/
theorem lazyStep_opaque_axiom {D : Cfg} {F : Core} {Γ : LCtx} {t s : Expr} {S : St}
    {st : Status} {t' s' : Expr} {S' : St} (h : lazyStep D F Γ t s S = some (st, t', s', S')) :
    (∀ n ls ps, getAppFn t = .const n ls →
      (∀ v, D.W.find n = some ⟨ps, .opaq v⟩ ∨ D.W.find n = some ⟨ps, .axiom⟩ → t' = t)) ∧
    (∀ n ls ps, getAppFn s = .const n ls →
      (∀ v, D.W.find n = some ⟨ps, .opaq v⟩ ∨ D.W.find n = some ⟨ps, .axiom⟩ → s' = s)) := by
  obtain ⟨ct, cs⟩ := lazyStepG_changed h
  refine ⟨fun n ls ps he v hf => ?_, fun n ls ps he v hf => ?_⟩
  · rcases hf with hf | hf
    · exact changed_noValue he hf rfl ct
    · exact changed_noValue he hf rfl ct
  · rcases hf with hf | hf
    · exact changed_noValue he hf rfl cs
    · exact changed_noValue he hf rfl cs

/-! ## (c) Symmetry -/

/-- (c) `compare` is antisymmetric: the step picks the same constant to unfold whichever side it
is on. -/
theorem cmpHints_swap (h1 h2 : Hints) : cmpHints h2 h1 = (cmpHints h1 h2).swap := by
  cases h1 <;> cases h2 <;> try rfl
  rename_i a b
  rcases (cmpHints_regular a b) with ⟨hl, hg, he⟩
  rcases (cmpHints_regular b a) with ⟨hl', hg', he'⟩
  cases hab : cmpHints (.regular a) (.regular b)
  · rw [Ordering.swap, hg'.2 (hl.1 hab)]
  · rw [Ordering.swap, he'.2 (he.1 hab).symm]
  · rw [Ordering.swap, hl'.2 (hg.1 hab)]

theorem beq_symm' {α : Type} [DecidableEq α] (a b : α) : (a == b) = (b == a) := by
  exact Bool.eq_iff_iff.2 ⟨fun h => beq_iff_eq.2 (beq_iff_eq.1 h).symm,
    fun h => beq_iff_eq.2 (beq_iff_eq.1 h).symm⟩

theorem isEquivalentK_comm (l l' : Level) : isEquivalentK l l' = isEquivalentK l' l := by
  unfold isEquivalentK LevelNormalize.isEquivalent
  rw [beq_symm' l l', beq_symm' (LevelGeq.normalize _ l)]

/-- (c) Level lists compare symmetrically. -/
theorem levelsEq_comm : ∀ ls ls' : List Level, levelsEq ls ls' = levelsEq ls' ls
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | a :: as, b :: bs => by simp only [levelsEq, isEquivalentK_comm a b, levelsEq_comm as bs]

/-- (c) Constants and free variables compare symmetrically. -/
theorem atomSame_comm (t s : Expr) : atomSame t s = atomSame s t := by
  cases t <;> cases s <;> simp only [atomSame] <;>
    first
    | rfl
    | (rename_i x y; by_cases h : x = y <;> simp [h, eq_comm])
    | (rename_i n ls n' ls'; rw [levelsEq_comm]; by_cases h : n = n' <;> simp [h, eq_comm])

/-- (c) Eta, structure eta and string literals run their core in both orders. -/
theorem eta_both {D : Cfg} {F : Core} {Γ : LCtx} {t s : Expr} {S S' : St}
    (h : eta D F Γ t s S = some (false, S')) :
    ∃ S1, etaCore D F Γ t s S = some (false, S1) ∧ etaCore D F Γ s t S1 = some (false, S') := by
  unfold eta orB at h
  split at h
  · cases h
  · cases h
  · rename_i S1 e
    exact ⟨S1, e, h⟩

theorem etaStruct_both {D : Cfg} {F : Core} {Γ : LCtx} {t s : Expr} {S S' : St}
    (h : etaStruct D F Γ t s S = some (false, S')) :
    ∃ S1, etaStructCore D F Γ t s S = some (false, S1) ∧
      etaStructCore D F Γ s t S1 = some (false, S') := by
  unfold etaStruct orB at h
  split at h
  · cases h
  · cases h
  · rename_i S1 e
    exact ⟨S1, e, h⟩

/-- (c) Where the code is not symmetric: proof irrelevance reads only the left side's type.
When `is_prop` of the left type is false, the rule declines whatever the right side is. -/
theorem proofIrrel_left_only {D : Cfg} {F : Core} {Γ : LCtx} {t s T : Expr} {S : St}
    (hT : D.infer Γ t = some T) (hp : isProp D Γ T = some false) :
    proofIrrel D F Γ t s S = some (none, S) := by
  simp [proofIrrel, hT, hp]

/-- (c) Unit-like reads only the left side's type: when it does not reduce to a structure, the
rule declines whatever the right side is. -/
theorem unitLike_left_only {D : Cfg} {F : Core} {Γ : LCtx} {t s T0 T : Expr} {S : St}
    (hT0 : D.infer Γ t = some T0) (hT : D.whnf Γ T0 = some T)
    (hI : ∀ I ls, getAppFn T ≠ .const I ls) : unitLike D F Γ t s S = some (false, S) := by
  cases h : getAppFn T with
  | const I ls => exact absurd h (hI I ls)
  | _ => simp [unitLike, hT0, hT, h]

/-- (c) The `Bool.true` shortcut reads only the right side's head. -/
theorem boolTrue_right_only {D : Cfg} {Γ : LCtx} {t s : Expr} (hs : isConstOf s boolTrueN = false) :
    boolTrueStep D Γ t s = some false := by
  simp [boolTrueStep, hs]

/-! ## (d) Proof irrelevance fires only on a proposition -/

/-- (d) Whenever proof irrelevance answers, the left side's inferred type is a proposition by
`is_prop` (TB-K-ISPROP). -/
theorem proofIrrel_fires {D : Cfg} {F : Core} {Γ : LCtx} {t s : Expr} {S S' : St} {b : Bool}
    (h : proofIrrel D F Γ t s S = some (some b, S')) :
    ∃ T, D.infer Γ t = some T ∧ isProp D Γ T = some true := by
  unfold proofIrrel at h
  cases hT : D.infer Γ t with
  | none => simp only [hT] at h; cases h
  | some T =>
    simp only [hT] at h
    cases hp : isProp D Γ T with
    | none => simp only [hp] at h; cases h
    | some c =>
      cases c with
      | false => simp only [hp, Option.some.injEq, Prod.mk.injEq, reduceCtorEq, false_and] at h
      | true => exact ⟨T, rfl, hp⟩

/-- (d) Unfolded through TB-K-ISPROP (`isProp_eq_some_iff`, `normalizesToZero_iff`): the type of
the left side's type is a sort, directly or after `whnf`, whose level is zero under every
assignment. -/
theorem proofIrrel_prop {D : Cfg} {F : Core} {Γ : LCtx} {t s : Expr} {S S' : St} {b : Bool}
    (h : proofIrrel D F Γ t s S = some (some b, S')) :
    ∃ T U l, D.infer Γ t = some T ∧ D.infer Γ T = some U ∧
      IsProp.ensureSort (propOracle D Γ) U = some l ∧ ∀ σ, Level.eval σ l = 0 := by
  obtain ⟨T, hT, hp⟩ := proofIrrel_fires h
  obtain ⟨U, l, hU, hl, hz⟩ := (IsProp.isProp_eq_some_iff _ T true).1 hp
  exact ⟨T, U, l, hT, hU, hl, (Level.normalizesToZero_iff l).1 hz⟩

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
  decide

/-- (b) non-degeneracy: on `f` (height 2) against `g` (height 1) the kernel's step unfolds `f`;
the step that unfolds the lower height unfolds `g` instead. -/
theorem wrongHeight_refuted :
    (lazyStep exD fTrue [] (.const exF []) (.const exG []) exS0).map (fun r => (r.2.1, r.2.2.1)) =
      some (.lit 1, .const exG []) ∧
    (lazyStepG cmpHintsLow exD fTrue [] (.const exF []) (.const exG []) exS0).map
      (fun r => (r.2.1, r.2.2.1)) = some (.const exF [], .lit 1) := by
  decide

/-- Eta non-degeneracy: on `fun x => x` against `x₁ : Q`, whose type is not a pi, eta declines;
the wrong-direction eta, typing the expansion by the lambda's own type, answers true. -/
theorem etaWrong_refuted :
    (etaCore exD fTrue [] (.lam exNat (.bvar 0)) (.fvar 1) exS0).map Prod.fst = some false ∧
    (etaCoreWrong exD fTrue [] (.lam exNat (.bvar 0)) (.fvar 1) exS0).map Prod.fst = some true ∧
    exD.whnf [] (.fvar 11) = some (.fvar 11) := by
  decide

/-- (d) non-degeneracy: on two terms of type `Q : Type`, proof irrelevance declines; without the
`Prop` check it answers true. -/
theorem proofIrrelNoProp_refuted :
    (proofIrrel exD fTrue [] (.fvar 1) (.fvar 1) exS0).map Prod.fst = some none ∧
    (proofIrrelNoProp exD fTrue [] (.fvar 1) (.fvar 1) exS0).map Prod.fst = some (some true) := by
  decide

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
  decide

end Formalization.Kernel.DefEq
