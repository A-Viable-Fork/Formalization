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
* (a) `isDefEq_sound`: every `true` answer has a derivation (`DefEqDeriv`) from the documented
  rules, each applied to answers that are themselves derivable and to oracle facts (inference,
  `whnf`, `whnf_core`, `reduce_nat`, `is_prop`, delta unfolding, projection) at some local
  context; provided every pair in the success cache has one (`Good`), which every run preserves.
* (b) `lazyStep_lt`, `lazyStep_gt`, `lazyStep_eq`, `cmpHints_regular`: the lazy delta step unfolds
  exactly the side the hints order (the greater height, a definition before a theorem or an
  opaque-hinted definition, an abbreviation first) or both on a tie; `lazyStep_unfolded`: what it
  unfolds is a definition or a theorem, never an opaque constant or an axiom (TB-K-WHNF,
  `unfold_kind`, `unfold_noValue`).
* (c) Symmetry where the code is symmetric: `cmpHints_swap`, `levelsEq_comm`, `offset` and
  `eta`, `etaStruct`, `strExp` try both orders (`eta_comm`); and precisely where it is not: proof
  irrelevance reads only the left type, unit-like only the left type, the `Bool.true` shortcut
  only the right side, `reduce_nat` the left side first (`proofIrrel_asym`, `unitLike_asym`,
  `boolTrue_asym`).
* (d) `proofIrrel_fires`: proof irrelevance answers only when `is_prop` holds for the inferred type
  of the left side, which by TB-K-ISPROP (`isProp_true_iff`) means its sort's level is zero under
  every assignment.
* Non-degeneracy: a lazy step that unfolds the lower height, eta that expands the lambda side, and
  proof irrelevance without the `Prop` check are each refuted on a concrete configuration
  (`wrongHeight_refuted`, `etaWrong_refuted`, `proofIrrelNoProp_refuted`).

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

/-- `is_def_eq_core` (or `is_def_eq`) at a lower fuel: local context, the two terms, the state. -/
abbrev Core := LCtx → Expr → Expr → St → Option (Bool × St)

/-- `is_def_eq(t, s)`: `is_def_eq_core`, then `cache_success` on success. -/
def isDefEqOf (F : Core) : Core := fun Γ t s S =>
  match F Γ t s S with
  | some (true, S') => some (true, addSucc S' t s)
  | r => r

/-- A `bool` answer as an `lbool`. -/
def lift : Option (Bool × St) → Option (Option Bool × St)
  | none => none
  | some (b, S) => some (some b, S)

/-! ## Levels -/

/-- `is_def_eq(levels, levels)` (789-799). -/
def levelsEq : List Level → List Level → Bool
  | [], [] => true
  | a :: as, b :: bs => isEquivalentK a b && levelsEq as bs
  | _, _ => false

/-! ## Binders -/

/-- `*g_dont_care`. -/
def dontCare : Expr := .const ["dontcare"] []

/-- One binder of `is_def_eq_binding`: the domains, then the substitution grows by a fresh free
variable (typed by the instantiated domain of `s`) or by `dontcare`; `k` continues with the
bodies. -/
def bindOne (F : Core) (dt ds bt bs : Expr) (Γ : LCtx) (σ : List Expr) (S : St)
    (k : LCtx → List Expr → St → Option (Bool × St)) : Option (Bool × St) :=
  match (match eqE dt ds with
    | true => some (true, S)
    | false => isDefEqOf F Γ (DeBruijn.instantiateRev dt σ) (DeBruijn.instantiateRev ds σ) S) with
  | none => none
  | some (false, S1) => some (false, S1)
  | some (true, S1) =>
    match hasLooseBVars bt || hasLooseBVars bs with
    | true => k ((S1.next, DeBruijn.instantiateRev ds σ) :: Γ) (σ ++ [.fvar S1.next])
        ⟨S1.next + 1, S1.succ, S1.fail⟩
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
  | .app f a, .app g b, S =>
    match isDefEqOf F Γ a b S with
    | none => none
    | some (false, S1) => some (false, S1)
    | some (true, S1) => defEqArgs F Γ f g S1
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
definition whose pair has not failed before. -/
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
        match defEqArgs F Γ t s S with
        | none => none
        | some (true, S1) => some (true, S1)
        | some (false, S1) => some (false, addFail S1 t s)

/-- After the step: `quick_is_def_eq` decides `DefEqual`, `DefDiff` or `Continue`. -/
def afterStep (F : Core) (Γ : LCtx) (t s : Expr) (S : St) :
    Option (Status × Expr × Expr × St) :=
  match quick F Γ t s S with
  | none => none
  | some (some true, S1) => some (.eq, t, s, S1)
  | some (some false, S1) => some (.diff, t, s, S1)
  | some (none, S1) => some (.cont, t, s, S1)

/-- `lazy_delta_reduction_step(t_n, s_n)` (966-1023), with the updated terms. -/
def lazyStep (D : Cfg) (F : Core) (Γ : LCtx) (t s : Expr) (S : St) :
    Option (Status × Expr × Expr × St) :=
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
    match cmpHints (hintsOf dt) (hintsOf ds) with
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

/-- Equal constants with equivalent levels (1170-1172). -/
def constSame : Expr → Expr → Bool
  | .const n ls, .const n' ls' => decide (n = n') && levelsEq ls ls'
  | _, _ => false

/-- Equal free variables (1174-1175). -/
def fvarSame : Expr → Expr → Bool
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
  | a :: as, b :: bs, S =>
    match isDefEqOf F Γ a b S with
    | none => none
    | some (false, S1) => some (false, S1)
    | some (true, S1) => argsLoop F Γ as bs S1
  | _, _, S => some (true, S)

/-- `is_def_eq_app(t, s)` (878-895). -/
def defEqApp (F : Core) (Γ : LCtx) (t s : Expr) (S : St) : Option (Bool × St) :=
  match isApp t && isApp s with
  | false => some (false, S)
  | true =>
    match isDefEqOf F Γ (getAppFn t) (getAppFn s) S with
    | none => none
    | some (false, S1) => some (false, S1)
    | some (true, S1) =>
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
  match etaCore D F Γ t s S with
  | none => none
  | some (true, S1) => some (true, S1)
  | some (false, S1) => etaCore D F Γ s t S1

/-- The field loop of `try_eta_struct_core`: `proj I j t` against the `j`-th field. -/
def fieldsLoop (F : Core) (Γ : LCtx) (I : Name) (t : Expr) : Nat → List Expr → St →
    Option (Bool × St)
  | _, [], S => some (true, S)
  | j, a :: as, S =>
    match isDefEqOf F Γ (.proj I j t) a S with
    | none => none
    | some (false, S1) => some (false, S1)
    | some (true, S1) => fieldsLoop F Γ I t (j + 1) as S1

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
        match decide ((getAppArgs s).length = np + D.W.E.ctorNFields c) && D.W.E.nonRecStruct I with
        | false => some (false, S)
        | true =>
          match D.infer Γ t, D.infer Γ s with
          | some T, some U =>
            match isDefEqOf F Γ T U S with
            | none => none
            | some (false, S1) => some (false, S1)
            | some (true, S1) => fieldsLoop F Γ I t 0 ((getAppArgs s).drop np) S1
          | _, _ => none
      | _ => some (false, S)
  | _ => some (false, S)

/-- `try_eta_struct(t, s)` (type_checker.h 98-100): both orders. -/
def etaStruct (D : Cfg) (F : Core) (Γ : LCtx) (t s : Expr) (S : St) : Option (Bool × St) :=
  match etaStructCore D F Γ t s S with
  | none => none
  | some (true, S1) => some (true, S1)
  | some (false, S1) => etaStructCore D F Γ s t S1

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
  match defEqApp F Γ t s S with
  | none => none
  | some (true, S1) => some (true, S1)
  | some (false, S1) =>
  match eta D F Γ t s S1 with
  | none => none
  | some (true, S2) => some (true, S2)
  | some (false, S2) =>
  match etaStruct D F Γ t s S2 with
  | none => none
  | some (true, S3) => some (true, S3)
  | some (false, S3) =>
  match strExp D F Γ t s S3 with
  | none => none
  | some (some b, S4) => some (b, S4)
  | some (none, S4) => unitLike D F Γ t s S4

/-- `is_def_eq_core` after lazy delta (1170-1206). -/
def afterLazy (D : Cfg) (F : Core) (n : Nat) (Γ : LCtx) (t s : Expr) (S : St) :
    Option (Bool × St) :=
  match constSame t s || fvarSame t s with
  | true => some (true, S)
  | false =>
  match projCase D F n Γ t s S with
  | none => none
  | some (true, S1) => some (true, S1)
  | some (false, S1) =>
  match D.whnfCore Γ false false t, D.whnfCore Γ false false s with
  | some t', some s' =>
    match eqE t' t && eqE s' s with
    | true => tail D F Γ t s S1
    | false => F Γ t' s' S1
  | _, _ => none

/-- `is_def_eq_core` after `whnf_core(·, false, true)` gave `tn` and `sn` (1158-1206). -/
def afterCore (D : Cfg) (F : Core) (n : Nat) (Γ : LCtx) (t s tn sn : Expr) (S : St) :
    Option (Bool × St) :=
  match (match eqE tn t && eqE sn s with
    | true => some (none, S)
    | false => quick F Γ tn sn S) with
  | none => none
  | some (some b, S1) => some (b, S1)
  | some (none, S1) =>
  match proofIrrel D F Γ tn sn S1 with
  | none => none
  | some (some b, S2) => some (b, S2)
  | some (none, S2) =>
  match lazyLoop D F Γ n tn sn S2 with
  | none => none
  | some (some b, _, _, S3) => some (b, S3)
  | some (none, tn', sn', S3) => afterLazy D F n Γ tn' sn' S3

/-- `is_def_eq_core(t, s)` (1132-1207) at one fuel level, with the recursive calls in `F`. -/
def coreStep (D : Cfg) (F : Core) (n : Nat) : Core := fun Γ t s S =>
  match quick F Γ t s S with
  | none => none
  | some (some b, S1) => some (b, S1)
  | some (none, S1) =>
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

end Formalization.Kernel.DefEq
