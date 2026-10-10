/-
The declaration checks of `environment.cpp` (src/kernel/environment.cpp at 470d5ce, lines 87-282)
and `add_quot` (src/kernel/quot.cpp, lines 19-104), on the term mirror of
Formalization/Kernel/Expr.lean.

What is mirrored. The dispatch `environment::add(declaration, check)` over the seven declaration
kinds; `check_name`, `check_duplicated_univ_params`, `check_no_metavar_no_fvar` (on the cached
data word of Formalization/Kernel/ExprData.lean), `check_constant_val`; `add_axiom`,
`add_definition` (the unsafe branch, which adds the constant before checking its value in the
extended environment, and the safe branch, which partial definitions also take), `add_theorem`
(with `is_prop` of the type), `add_opaque`, `add_mutual` (empty block, safe block, same safety,
same universe parameters, no duplicate name in the block, headers in the old environment, values
in the extended one); `add_quot` with `check_eq_type`; `environment::add` and `add_core`, which
insert into the constant map and overwrite. `add_inductive` (inductive.cpp) is dispatched to and
not mirrored: it is an oracle field (`Oracle.addInductive`).

The checker. Each path builds a `type_checker` over an environment with a safety mode and calls
`check(e, lps)` (checking-mode `infer_type_core` with `m_lparams := lps`), `ensure_sort`,
`is_prop` and `is_def_eq`. These are oracles (`Oracle`), functions of the environment and the mode:
one checker's caches do not change its answers (TB-K-FVARCACHE), inference is TB-K-INFER's and
`is_def_eq` is the parallel work's. `ensure_sort` and `is_prop` are TB-K-ISPROP's
(`IsProp.ensureSort`, `IsProp.isProp`) on those oracles, and `Oracle.ofInfer` instantiates the
inference oracle with TB-K-INFER's executable mirror.

What is proved.
(a) `addDecl_iff`: with the checks on, `add` returns an environment iff the declaration is
    `Admissible` (defined declaratively per kind: a fresh name, no repeated universe parameter,
    closed type and value, the type's type a sort, the value's type `is_def_eq` to the type, in
    the right environment and mode; for a theorem, a Prop type; for a mutual block, the block
    conditions; for `Quot`, `Eq` as documented and four fresh names), and the result is exactly
    the old environment with the declaration's constants added (`installed`). For an inductive
    declaration, under the oracle hypothesis that `add_inductive` only extends (`addDecl_iff'`).
    The closure check is exact through TB-K-EXPRDATA (`closedOK_iff`, from
    `checkNoMVarNoFVar_iff`).
(b) `addDecl_extends`: an accepted declaration extends the constant list by constants whose names
    are pairwise distinct and absent before; so no constant changes (`addDecl_preserves`) and every
    new constant is found under its name (`addDecl_finds`). With checks off
    (`add_decl_without_checking`, `debug.skipKernelTC`) nothing is checked and a redeclaration
    overwrites (`unchecked_overwrites`).
(c) `addQuot_iff`, `quot_installs`: `add_quot` is a no-op once `Quot` is initialized; otherwise it
    succeeds iff `Eq` is an inductive with one universe parameter, one constructor and the
    documented types and the four names are free, and then adds exactly `Quot`, `Quot.mk`,
    `Quot.lift`, `Quot.ind` with the documented types and marks the flag (`quot_needs_eq`). It
    ignores the check flag.
(d) `thm_prop`: an admitted theorem's type is a Prop, by TB-K-ISPROP (`isProp_eq_some_iff`) and
    TB-K-LEVEL (`normalizesToZero_iff`): the inferred type of the type reduces to a sort whose
    level is zero under every assignment.

Non-degeneracy, on a concrete oracle (`exO`): a mirror without the theorem's Prop check admits
`theorem t : Nat := Nat.zero` (`noProp_refuted`); a mirror without `check_name` admits a
redeclaration and overwrites (`noName_refuted`); a mirror without the block duplicate check of
`add_mutual` loses a member (`mutualDup_refuted`); `Quot` without `Eq` and over a taken name is
refused and accepted once `Eq` is present (`quot_examples`).

Modelling. The environment is a list of constants, newest first, and a `Quot` flag; `find`
returns the newest entry, so adding is `HashMap.insert` up to `find`. Names are lists of strings,
universe parameters `Nat` (`Quot`'s `u` and `v` are 0 and 1). Binder names and binder
information are dropped: the C++ compares `Eq`'s types with `expr ==`, which ignores both, and the
installed `Quot` types are stated up to them. Metavariables are not in the term mirror; the
closure check reads the cached word, whose level-metavariable flag is false on the mirror's
levels (`LevelFlags`; TB-K-LEVELDATA). Exceptions, heartbeats and diagnostics are `none` or
dropped. `sharecommon` in `add_theorem` is the identity on terms. `head` of an empty
universe-parameter list in `check_eq_type` (undefined in C++, unreachable for a checked `Eq.refl`)
is a failure.

No theorem here reaches `omega`, `Nat.gcd`, `Lean.Syntax` or `LawfulGetElem`
(tests/KernelExposure.lean).

Crux record (CONTRACT.md). Hard step: that no accepted path overwrites, which turns on every
`add_core` being preceded by a `check_name` against the environment it extends, including the
block-internal duplicate check of `add_mutual` (its `check_name` sees only the old environment)
and the four `check_name` calls of `add_quot`. Disposition: proved (`addDecl_extends`), from the
exact characterization (a) and a lemma that `find` on a list extended by fresh, distinct names
answers old names as before and new names with the new constant. Second: what a theorem's type
being a Prop means. Disposition: cited, TB-K-ISPROP and TB-K-LEVEL. Third: the meaning of the
closure check. Disposition: cited, TB-K-EXPRDATA.
-/
import Formalization.Kernel.ExprData
import Formalization.Kernel.IsProp
import Formalization.Kernel.Whnf
import Formalization.Kernel.Infer

namespace Formalization.Kernel.Env

open Formalization.Kernel.Level (Level eval normalizesToZero normalizesToZero_iff)
open Formalization.Kernel.Expr (Expr Name)
open Formalization.Kernel.Expr.Expr (anyFVar)
open Formalization.Kernel.Whnf (eqE eqE_iff)
open Formalization.Kernel.Infer (Safety)

/-! ## Declarations and the environment -/

/-- `definition_safety` of a definition. -/
inductive DSafety where
  | unsafeS
  | safeS
  | partialS

/-- Equality of safety annotations, written out. -/
def DSafety.eqb : DSafety → DSafety → Bool
  | .unsafeS, .unsafeS | .safeS, .safeS | .partialS, .partialS => true
  | _, _ => false

/-- The checker mode a definition's safety selects (`type_checker(env, diag, safety)`). -/
def DSafety.mode : DSafety → Safety
  | .unsafeS => .unsafeOk
  | .safeS => .safe
  | .partialS => .partialOk

/-- `constant_val`: name, universe parameters, type. -/
structure ConstVal where
  name : Name
  lparams : List Nat
  type : Expr

/-- `definition_val`. -/
structure DefnVal where
  c : ConstVal
  value : Expr
  safety : DSafety

/-- What `add_inductive` receives, abstracted: it is not mirrored here. -/
structure IndDecl where
  lparams : List Nat
  names : List Name
  isUnsafe : Bool

/-- `declaration`, one constructor per `declaration_kind`. -/
inductive Decl where
  | axiomD (c : ConstVal) (isUnsafe : Bool)
  | defnD (d : DefnVal)
  | thmD (c : ConstVal) (value : Expr)
  | opaqueD (c : ConstVal) (value : Expr) (isUnsafe : Bool)
  | quotD
  | mutualD (ds : List DefnVal)
  | inductD (d : IndDecl)

/-- `quot_kind`. -/
inductive QuotKind where
  | type
  | mk
  | lift
  | ind

/-- What kind of constant a `constant_info` holds; an inductive type lists its constructors. -/
inductive Kind where
  | axiomK
  | defnK (s : DSafety)
  | thmK
  | opaqueK
  | quotK (k : QuotKind)
  | inductK (ctors : List Name)
  | otherK

/-- `constant_info`. -/
structure CInfo where
  name : Name
  lparams : List Nat
  type : Expr
  value : Option Expr
  kind : Kind
  isUnsafe : Bool

/-- The kernel environment: its constants, newest first, and the `Quot` flag. -/
structure Env where
  consts : List CInfo
  quotInit : Bool

/-- `environment::find`: the newest constant of that name. -/
def find : List CInfo → Name → Option CInfo
  | [], _ => none
  | c :: cs, n => if c.name = n then some c else find cs n

def Env.find (E : Env) (n : Name) : Option CInfo := Formalization.Kernel.Env.find E.consts n

/-- `environment::add(constant_info)` and `add_core`: `lean_environment_add`, a map insert, which
overwrites an existing entry of the same name. -/
def Env.add (E : Env) (c : CInfo) : Env := ⟨c :: E.consts, E.quotInit⟩

/-- `add_core` of each constant in order. -/
def addAll (E : Env) : List CInfo → Env
  | [] => E
  | c :: cs => addAll (E.add c) cs

/-! ## The checker, as oracles -/

/-- The `type_checker` an add path builds, as functions of the environment it is built over and
its safety mode. `none` is a thrown exception. -/
structure Oracle where
  /-- `check(e, lps)`: `infer_type_core(e, false)` with `m_lparams := lps`. -/
  check : Env → Safety → List Nat → Expr → Option Expr
  /-- `infer_type(e)`, infer-only, as `is_prop` calls it. -/
  infer : Env → Safety → Expr → Option Expr
  /-- `whnf`. -/
  whnf : Env → Safety → Expr → Option Expr
  /-- `is_def_eq`. -/
  isDefEq : Env → Safety → Expr → Expr → Bool
  /-- `add_inductive` (inductive.cpp), not mirrored here. -/
  addInductive : Env → IndDecl → Option Env
  /-- What the cached data word of a term reads (TB-K-EXPRDATA). -/
  data : Formalization.Kernel.ExprData.Ctx Level

/-- `is_sort(e)`, then `sort_level(e)`. -/
def sortOf : Expr → Option Level
  | .sort l => some l
  | _ => none

/-- The checker's oracles in the form TB-K-ISPROP's `ensure_sort` and `is_prop` take. -/
def propOracle (O : Oracle) (E : Env) (m : Safety) : Formalization.Kernel.IsProp.Oracle Expr :=
  ⟨O.infer E m, O.whnf E m, sortOf⟩

/-! ## The checks -/

/-- `check_no_metavar_no_fvar(env, n, e)`: the cached flags of `e` (environment.cpp 87-100). -/
def closedOK (O : Oracle) (e : Expr) : Bool :=
  Formalization.Kernel.ExprData.checkNoMVarNoFVar
    (Formalization.Kernel.ExprData.data O.data (Formalization.Kernel.ExprData.ofExpr e))

/-- Membership in a list of universe parameters, written out. -/
def natIn (p : Nat) : List Nat → Bool
  | [] => false
  | q :: qs => q == p || natIn p qs

/-- Membership in a list of names, written out. -/
def nameIn (n : Name) : List Name → Bool
  | [] => false
  | m :: ms => m == n || nameIn n ms

/-- `check_duplicated_univ_params`: no parameter occurs again in the rest of the list. -/
def noDupParams : List Nat → Bool
  | [] => true
  | p :: ps => !natIn p ps && noDupParams ps

/-- `check_constant_val(env, v, checker)`: `check_name`, `check_duplicated_univ_params`,
`check_no_metavar_no_fvar` of the type, `check` of the type, `ensure_sort` of its type. -/
def checkConstVal (O : Oracle) (E : Env) (m : Safety) (c : ConstVal) : Bool :=
  (E.find c.name).isNone && noDupParams c.lparams && closedOK O c.type &&
    match O.check E m c.lparams c.type with
    | some s => (Formalization.Kernel.IsProp.ensureSort (propOracle O E m) s).isSome
    | none => false

/-- The value checks of `add_definition`, `add_theorem`, `add_opaque` and `add_mutual`:
`check_no_metavar_no_fvar` of the value, `check` of the value, `is_def_eq` of its type and the
declared type. -/
def checkValue (O : Oracle) (E : Env) (m : Safety) (lps : List Nat) (type value : Expr) : Bool :=
  closedOK O value &&
    match O.check E m lps value with
    | some t => O.isDefEq E m t type
    | none => false

/-- `is_prop(type)` returns true (it may also throw). -/
def isPropOK (O : Oracle) (E : Env) (m : Safety) (t : Expr) : Bool :=
  match Formalization.Kernel.IsProp.isProp (propOracle O E m) t with
  | some true => true
  | _ => false

/-! ## The constants each declaration installs -/

def axiomInfo (c : ConstVal) (u : Bool) : CInfo := ⟨c.name, c.lparams, c.type, none, .axiomK, u⟩

def DSafety.isUnsafe : DSafety → Bool
  | .unsafeS => true
  | _ => false

def defnInfo (d : DefnVal) : CInfo :=
  ⟨d.c.name, d.c.lparams, d.c.type, some d.value, .defnK d.safety, d.safety.isUnsafe⟩

def thmInfo (c : ConstVal) (v : Expr) : CInfo := ⟨c.name, c.lparams, c.type, some v, .thmK, false⟩

def opaqueInfo (c : ConstVal) (v : Expr) (u : Bool) : CInfo :=
  ⟨c.name, c.lparams, c.type, some v, .opaqueK, u⟩

/-! ## Quotients (quot.cpp) -/

def eqN : Name := ["Eq"]
def quotN : Name := ["Quot"]
def quotMkN : Name := ["Quot", "mk"]
def quotLiftN : Name := ["Quot", "lift"]
def quotIndN : Name := ["Quot", "ind"]

def prop : Expr := .sort .zero

/-- `Sort u`, `Sort v`: `Quot`'s universe parameters `u` and `v` are 0 and 1. -/
def sortU : Expr := .sort (.param 0)
def sortV : Expr := .sort (.param 1)

/-- `α → α → Prop` under the binder `α`. -/
def relT : Expr := .pi (.bvar 0) (.pi (.bvar 1) prop)

/-- The type `check_eq_type` expects of `Eq.{u}`: `{α : Sort u} → α → α → Prop`. -/
def eqType (u : Nat) : Expr := .pi (.sort (.param u)) (.pi (.bvar 0) (.pi (.bvar 1) prop))

/-- The type it expects of `Eq`'s constructor, at the constructor's first universe parameter `u`:
`{α : Sort u} → (a : α) → @Eq.{u} α a a`. -/
def eqReflType (u : Nat) : Expr :=
  .pi (.sort (.param u)) (.pi (.bvar 0)
    (.app (.app (.app (.const eqN [.param u]) (.bvar 1)) (.bvar 0)) (.bvar 0)))

/-- `Quot.{u} : {α : Sort u} → (r : α → α → Prop) → Sort u`. -/
def quotType : Expr := .pi sortU (.pi relT sortU)

/-- `Quot.mk.{u} : {α : Sort u} → (r : α → α → Prop) → (a : α) → @Quot.{u} α r`. -/
def quotMkType : Expr :=
  .pi sortU (.pi relT (.pi (.bvar 1) (.app (.app (.const quotN [.param 0]) (.bvar 2)) (.bvar 1))))

/-- `∀ a b : α, r a b → f a = f b`, under `α r β f`. -/
def sanity : Expr :=
  .pi (.bvar 3) (.pi (.bvar 4) (.pi (.app (.app (.bvar 4) (.bvar 1)) (.bvar 0))
    (.app (.app (.app (.const eqN [.param 1]) (.bvar 4)) (.app (.bvar 3) (.bvar 2)))
      (.app (.bvar 3) (.bvar 1)))))

/-- `Quot.lift.{u, v} : {α : Sort u} → {r : α → α → Prop} → {β : Sort v} → (f : α → β) →
(∀ a b : α, r a b → f a = f b) → @Quot.{u} α r → β`. -/
def quotLiftType : Expr :=
  .pi sortU (.pi relT (.pi sortV (.pi (.pi (.bvar 2) (.bvar 1))
    (.pi sanity (.pi (.app (.app (.const quotN [.param 0]) (.bvar 4)) (.bvar 3)) (.bvar 3))))))

/-- `Quot.ind.{u} : {α : Sort u} → {r : α → α → Prop} → {β : @Quot.{u} α r → Prop} →
(mk : ∀ a : α, β (@Quot.mk.{u} α r a)) → ∀ q : @Quot.{u} α r, β q`. -/
def quotIndType : Expr :=
  .pi sortU (.pi relT (.pi (.pi (.app (.app (.const quotN [.param 0]) (.bvar 1)) (.bvar 0)) prop)
    (.pi (.pi (.bvar 2) (.app (.bvar 1)
        (.app (.app (.app (.const quotMkN [.param 0]) (.bvar 3)) (.bvar 2)) (.bvar 0))))
      (.pi (.app (.app (.const quotN [.param 0]) (.bvar 3)) (.bvar 2)) (.app (.bvar 2) (.bvar 0))))))

/-- The four constants `add_quot` installs, in its order. -/
def quotInfos : List CInfo :=
  [⟨quotN, [0], quotType, none, .quotK .type, false⟩,
   ⟨quotMkN, [0], quotMkType, none, .quotK .mk, false⟩,
   ⟨quotLiftN, [0, 1], quotLiftType, none, .quotK .lift, false⟩,
   ⟨quotIndN, [0], quotIndType, none, .quotK .ind, false⟩]

/-- `check_eq_type` (quot.cpp 19-45) passes. -/
def eqTypeOK (E : Env) : Bool :=
  match E.find eqN with
  | some ei =>
    match ei.kind, ei.lparams with
    | .inductK [k], [u] =>
      eqE ei.type (eqType u) &&
        match E.find k with
        | some ki =>
          match ki.lparams with
          | u' :: _ => eqE ki.type (eqReflType u')
          | [] => false
        | none => false
    | _, _ => false
  | none => false

/-- `environment::add_quot` (quot.cpp 47-104). -/
def addQuot (E : Env) : Option Env :=
  if E.quotInit then some E
  else if eqTypeOK E && quotInfos.all (fun c => (E.find c.name).isNone) then
    some ⟨(addAll E quotInfos).consts, true⟩
  else none

/-! ## The add paths -/

/-- The header loop of `add_mutual`: same safety, same universe parameters, a name not already in
the block (`found`), `check_constant_val` against the old environment. -/
def mutualHeaders (O : Oracle) (E : Env) (m : Safety) (s : DSafety) (lps : List Nat) :
    List Name → List DefnVal → Bool
  | _, [] => true
  | found, d :: ds =>
    DSafety.eqb d.safety s && d.c.lparams == lps && !nameIn d.c.name found &&
      checkConstVal O E m d.c && mutualHeaders O E m s lps (d.c.name :: found) ds

/-- `environment::add_mutual` (environment.cpp 225-269). The empty and safe checks run whatever
`check` is. -/
def addMutual (O : Oracle) (check : Bool) (E : Env) : List DefnVal → Option Env
  | [] => none
  | d0 :: ds =>
    if DSafety.eqb d0.safety .safeS then none
    else
      let E' := addAll E ((d0 :: ds).map defnInfo)
      if check then
        if mutualHeaders O E d0.safety.mode d0.safety d0.c.lparams [] (d0 :: ds) &&
            (d0 :: ds).all (fun d => checkValue O E' d0.safety.mode d.c.lparams d.c.type d.value)
        then some E' else none
      else some E'

/-- `environment::add(declaration, check)` (environment.cpp 271-282) and the paths it dispatches
to. `lean_add_decl` passes `check = true`, `lean_add_decl_without_checking` `false`. -/
def addDecl (O : Oracle) (check : Bool) (E : Env) : Decl → Option Env
  | .axiomD c u =>
    if check then
      if checkConstVal O E (if u then .unsafeOk else .safe) c then some (E.add (axiomInfo c u))
      else none
    else some (E.add (axiomInfo c u))
  | .defnD d =>
    match d.safety with
    | .unsafeS =>
      if check then
        if checkConstVal O E .unsafeOk d.c then
          if checkValue O (E.add (defnInfo d)) .unsafeOk d.c.lparams d.c.type d.value then
            some (E.add (defnInfo d))
          else none
        else none
      else some (E.add (defnInfo d))
    | _ =>
      if check then
        if checkConstVal O E .safe d.c && checkValue O E .safe d.c.lparams d.c.type d.value then
          some (E.add (defnInfo d))
        else none
      else some (E.add (defnInfo d))
  | .thmD c v =>
    if check then
      if checkConstVal O E .safe c && isPropOK O E .safe c.type &&
          checkValue O E .safe c.lparams c.type v then
        some (E.add (thmInfo c v))
      else none
    else some (E.add (thmInfo c v))
  | .opaqueD c v u =>
    if check then
      if checkConstVal O E .safe c && checkValue O E .safe c.lparams c.type v then
        some (E.add (opaqueInfo c v u))
      else none
    else some (E.add (opaqueInfo c v u))
  | .quotD => addQuot E
  | .mutualD ds => addMutual O check E ds
  | .inductD i => O.addInductive E i

/-! ## The specification, declaratively -/

/-- No free variable occurs. -/
def Closed (e : Expr) : Prop := anyFVar (fun _ => true) e = false

/-- What `check_constant_val` requires, in an environment and mode. -/
structure Header (O : Oracle) (E : Env) (m : Safety) (c : ConstVal) : Prop where
  fresh : E.find c.name = none
  nodup : c.lparams.Nodup
  closed : Closed c.type
  sort : ∃ S l, O.check E m c.lparams c.type = some S ∧
    Formalization.Kernel.IsProp.ensureSort (propOracle O E m) S = some l

/-- What the value checks require. -/
structure Value (O : Oracle) (E : Env) (m : Safety) (lps : List Nat) (type value : Expr) : Prop where
  closed : Closed value
  typed : ∃ T, O.check E m lps value = some T ∧ O.isDefEq E m T type = true

/-- `Eq` as `check_eq_type` documents it. -/
def EqOK (E : Env) : Prop :=
  ∃ ei k u ki u' us, E.find eqN = some ei ∧ ei.kind = .inductK [k] ∧ ei.lparams = [u] ∧
    ei.type = eqType u ∧ E.find k = some ki ∧ ki.lparams = u' :: us ∧ ki.type = eqReflType u'

/-- What each declaration kind must satisfy to be admitted. -/
def Admissible (O : Oracle) (E : Env) : Decl → Prop
  | .axiomD c u => Header O E (if u then .unsafeOk else .safe) c
  | .defnD d =>
    match d.safety with
    | .unsafeS => Header O E .unsafeOk d.c ∧
        Value O (E.add (defnInfo d)) .unsafeOk d.c.lparams d.c.type d.value
    | _ => Header O E .safe d.c ∧ Value O E .safe d.c.lparams d.c.type d.value
  | .thmD c v => Header O E .safe c ∧
      Formalization.Kernel.IsProp.isProp (propOracle O E .safe) c.type = some true ∧
      Value O E .safe c.lparams c.type v
  | .opaqueD c v _ => Header O E .safe c ∧ Value O E .safe c.lparams c.type v
  | .quotD => E.quotInit = true ∨ (EqOK E ∧ ∀ c ∈ quotInfos, E.find c.name = none)
  | .mutualD ds => ∃ d0 rest, ds = d0 :: rest ∧ d0.safety ≠ .safeS ∧
      (∀ d ∈ ds, d.safety = d0.safety ∧ d.c.lparams = d0.c.lparams) ∧
      (ds.map (fun d => d.c.name)).Nodup ∧
      (∀ d ∈ ds, Header O E d0.safety.mode d.c) ∧
      ∀ d ∈ ds, Value O (addAll E (ds.map defnInfo)) d0.safety.mode d.c.lparams d.c.type d.value
  | .inductD i => (O.addInductive E i).isSome = true

/-- The environment an admitted declaration produces. -/
def installed (E : Env) : Decl → Env
  | .axiomD c u => E.add (axiomInfo c u)
  | .defnD d => E.add (defnInfo d)
  | .thmD c v => E.add (thmInfo c v)
  | .opaqueD c v u => E.add (opaqueInfo c v u)
  | .quotD => if E.quotInit then E else ⟨(addAll E quotInfos).consts, true⟩
  | .mutualD ds => addAll E (ds.map defnInfo)
  | .inductD _ => E

/-- The cached level-metavariable flag is false on the mirror's levels, which have no
metavariables (TB-K-LEVELDATA, `hasMVar_data`). -/
def LevelFlags (O : Oracle) : Prop := ∀ l, O.data.lvlMVar l = false

/-! ## Basic lemmas -/

theorem ite_some {α : Type} {b : Bool} {x y : α} :
    (if b = true then some x else none) = some y ↔ b = true ∧ x = y := by
  cases b <;> simp

theorem DSafety.eqb_iff : ∀ {a b : DSafety}, DSafety.eqb a b = true ↔ a = b := by
  intro a b; cases a <;> cases b <;> simp [DSafety.eqb]

theorem natIn_iff (p : Nat) : ∀ ps : List Nat, natIn p ps = true ↔ p ∈ ps
  | [] => by simp [natIn]
  | q :: qs => by
      simp only [natIn, Bool.or_eq_true, beq_iff_eq, natIn_iff p qs, List.mem_cons]
      exact ⟨fun h => h.elim (fun h => Or.inl h.symm) Or.inr, fun h => h.elim (fun h => Or.inl h.symm) Or.inr⟩

theorem nameIn_iff (n : Name) : ∀ ns : List Name, nameIn n ns = true ↔ n ∈ ns
  | [] => by simp [nameIn]
  | m :: ms => by
      simp only [nameIn, Bool.or_eq_true, beq_iff_eq, nameIn_iff n ms, List.mem_cons]
      exact ⟨fun h => h.elim (fun h => Or.inl h.symm) Or.inr, fun h => h.elim (fun h => Or.inl h.symm) Or.inr⟩

theorem noDupParams_iff : ∀ ps : List Nat, noDupParams ps = true ↔ ps.Nodup
  | [] => by simp [noDupParams]
  | p :: ps => by
      simp only [noDupParams, Bool.and_eq_true, Bool.not_eq_true', List.Nodup, List.pairwise_cons,
        noDupParams_iff ps]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨fun a ha hpa => ?_, h2⟩
        subst hpa
        have := (natIn_iff p ps).2 ha
        rw [h1] at this; exact nomatch this
      · rintro ⟨h1, h2⟩
        refine ⟨?_, h2⟩
        cases h : natIn p ps
        · rfl
        · exact absurd rfl (h1 p ((natIn_iff p ps).1 h))

theorem occMVar_ofExpr : ∀ e : Expr,
    Formalization.Kernel.ExprData.occMVar (Formalization.Kernel.ExprData.ofExpr e) = false := by
  intro e
  induction e with
  | app f a ihf iha | lam f a ihf iha | pi f a ihf iha =>
      simp only [Formalization.Kernel.ExprData.ofExpr, Formalization.Kernel.ExprData.occMVar, ihf, iha,
        Bool.or_false]
  | letE t v b iht ihv ihb =>
      simp only [Formalization.Kernel.ExprData.ofExpr, Formalization.Kernel.ExprData.occMVar, iht, ihv,
        ihb, Bool.or_false]
  | mdata e ih | proj _ _ e ih =>
      simp only [Formalization.Kernel.ExprData.ofExpr, Formalization.Kernel.ExprData.occMVar, ih]
  | bvar | fvar | sort | const | lit => rfl

theorem any_false {α : Type} {p : α → Bool} (hp : ∀ a, p a = false) : ∀ l : List α, l.any p = false
  | [] => rfl
  | a :: as => by simp only [List.any, hp a, any_false hp as, Bool.false_or]

theorem anyLevel_ofExpr {p : Level → Bool} (hp : ∀ l, p l = false) : ∀ e : Expr,
    Formalization.Kernel.ExprData.anyLevel p (Formalization.Kernel.ExprData.ofExpr e) = false := by
  intro e
  induction e with
  | app f a ihf iha | lam f a ihf iha | pi f a ihf iha =>
      simp only [Formalization.Kernel.ExprData.ofExpr, Formalization.Kernel.ExprData.anyLevel, ihf, iha,
        Bool.or_false]
  | letE t v b iht ihv ihb =>
      simp only [Formalization.Kernel.ExprData.ofExpr, Formalization.Kernel.ExprData.anyLevel, iht, ihv,
        ihb, Bool.or_false]
  | mdata e ih | proj _ _ e ih =>
      simp only [Formalization.Kernel.ExprData.ofExpr, Formalization.Kernel.ExprData.anyLevel, ih]
  | sort l => exact hp l
  | const n ls => exact any_false hp ls
  | bvar | fvar | lit => rfl

/-- The closure check passes exactly on terms with no free variable (TB-K-EXPRDATA,
`checkNoMVarNoFVar_iff`; the term mirror has no metavariables). -/
theorem closedOK_iff {O : Oracle} (hL : LevelFlags O) (e : Expr) : closedOK O e = true ↔ Closed e := by
  unfold closedOK Closed
  rw [Formalization.Kernel.ExprData.checkNoMVarNoFVar_iff, Formalization.Kernel.ExprData.occFVar_ofExpr,
    occMVar_ofExpr, anyLevel_ofExpr hL]
  simp

theorem checkConstVal_iff {O : Oracle} (hL : LevelFlags O) (E : Env) (m : Safety) (c : ConstVal) :
    checkConstVal O E m c = true ↔ Header O E m c := by
  unfold checkConstVal
  simp only [Bool.and_eq_true, Option.isNone_iff_eq_none, noDupParams_iff, closedOK_iff hL]
  constructor
  · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
    refine ⟨h1, h2, h3, ?_⟩
    revert h4
    cases hc : O.check E m c.lparams c.type with
    | none => intro h; exact nomatch h
    | some s =>
        intro h
        simp only [Option.isSome_iff_exists] at h
        obtain ⟨l, hl⟩ := h
        exact ⟨s, l, rfl, hl⟩
  · rintro ⟨h1, h2, h3, S, l, hS, hl⟩
    refine ⟨⟨⟨h1, h2⟩, h3⟩, ?_⟩
    rw [hS]; simp [hl]

theorem checkValue_iff {O : Oracle} (hL : LevelFlags O) (E : Env) (m : Safety) (lps : List Nat)
    (t v : Expr) : checkValue O E m lps t v = true ↔ Value O E m lps t v := by
  unfold checkValue
  simp only [Bool.and_eq_true, closedOK_iff hL]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    revert h2
    cases hc : O.check E m lps v with
    | none => intro h; exact nomatch h
    | some T => intro h; exact ⟨T, rfl, h⟩
  · rintro ⟨h1, T, hT, hd⟩
    exact ⟨h1, by rw [hT]; exact hd⟩

theorem isPropOK_iff (O : Oracle) (E : Env) (m : Safety) (t : Expr) :
    isPropOK O E m t = true ↔ Formalization.Kernel.IsProp.isProp (propOracle O E m) t = some true := by
  unfold isPropOK
  cases Formalization.Kernel.IsProp.isProp (propOracle O E m) t with
  | none => simp
  | some b => cases b <;> simp

/-! ## The mutual block -/

theorem mutualHeaders_iff {O : Oracle} (hL : LevelFlags O) (E : Env) (m : Safety) (s : DSafety)
    (lps : List Nat) : ∀ (ds : List DefnVal) (found : List Name),
    mutualHeaders O E m s lps found ds = true ↔
      (∀ d ∈ ds, d.safety = s ∧ d.c.lparams = lps) ∧ (∀ d ∈ ds, d.c.name ∉ found) ∧
      (ds.map (fun d => d.c.name)).Nodup ∧ ∀ d ∈ ds, Header O E m d.c
  | [], found => by simp [mutualHeaders]
  | d :: ds, found => by
      simp only [mutualHeaders, Bool.and_eq_true, DSafety.eqb_iff, beq_iff_eq, Bool.not_eq_true',
        checkConstVal_iff hL, mutualHeaders_iff hL E m s lps ds (d.c.name :: found), List.mem_cons,
        forall_eq_or_imp, List.map_cons, List.Nodup, List.pairwise_cons, List.mem_map]
      constructor
      · rintro ⟨⟨⟨⟨hs, hl⟩, hf⟩, hh⟩, hall, hnf, hnd, hhs⟩
        refine ⟨⟨⟨hs, hl⟩, hall⟩, ⟨fun hm => ?_, fun d' hd' hm => hnf d' hd' (Or.inr hm)⟩,
          ⟨?_, hnd⟩, hh, hhs⟩
        · have := (nameIn_iff _ _).2 hm; rw [hf] at this; exact nomatch this
        · rintro a ⟨d', hd', rfl⟩ heq
          exact hnf d' hd' (Or.inl heq.symm)
      · rintro ⟨⟨⟨hs, hl⟩, hall⟩, ⟨hf, hnf⟩, ⟨hne, hnd⟩, hh, hhs⟩
        refine ⟨⟨⟨⟨hs, hl⟩, ?_⟩, hh⟩, hall, ?_, hnd, hhs⟩
        · cases h : nameIn d.c.name found
          · rfl
          · exact absurd ((nameIn_iff _ _).1 h) hf
        · intro d' hd' hm
          rcases hm with h | h
          · exact hne _ ⟨d', hd', rfl⟩ h.symm
          · exact hnf d' hd' h

/-! ## The constant list after adding -/

theorem addAll_consts : ∀ (E : Env) (cs : List CInfo), (addAll E cs).consts = cs.reverse ++ E.consts
  | E, [] => by simp [addAll]
  | E, c :: cs => by
      rw [addAll, addAll_consts (E.add c) cs]
      simp [Env.add]

theorem addAll_quotInit : ∀ (E : Env) (cs : List CInfo), (addAll E cs).quotInit = E.quotInit
  | E, [] => rfl
  | E, c :: cs => by rw [addAll, addAll_quotInit (E.add c) cs]; rfl

theorem find_append_old : ∀ (new old : List CInfo) (n : Name),
    (∀ c ∈ new, c.name ≠ n) → find (new ++ old) n = find old n
  | [], _, _, _ => rfl
  | c :: cs, old, n, h => by
      show (if c.name = n then some c else find (cs ++ old) n) = find old n
      rw [if_neg (h c (List.mem_cons_self ..))]
      exact find_append_old cs old n (fun c' hc' => h c' (List.mem_cons_of_mem _ hc'))

theorem find_append_new : ∀ (new old : List CInfo), (new.map CInfo.name).Nodup →
    ∀ c ∈ new, find (new ++ old) c.name = some c
  | [], _, _, c, hc => absurd hc List.not_mem_nil
  | d :: ds, old, hnd, c, hc => by
      have hnd' : (∀ x ∈ ds.map CInfo.name, d.name ≠ x) ∧ (ds.map CInfo.name).Nodup :=
        List.pairwise_cons.1 hnd
      show (if d.name = c.name then some d else find (ds ++ old) c.name) = some c
      rcases List.mem_cons.1 hc with h | hc'
      · subst h
        exact if_pos rfl
      · rw [if_neg (hnd'.1 _ (List.mem_map_of_mem hc'))]
        exact find_append_new ds old hnd'.2 c hc'

theorem find_some_name : ∀ {cs : List CInfo} {n : Name} {c : CInfo}, find cs n = some c → c.name = n
  | [], _, _, h => nomatch h
  | d :: ds, n, c, h => by
      change (if d.name = n then some d else find ds n) = some c at h
      by_cases hb : d.name = n
      · rw [if_pos hb] at h; cases h; exact hb
      · rw [if_neg hb] at h; exact find_some_name h

/-- An extension of `E` by fresh, distinct constants. -/
def Extends (E E' : Env) : Prop :=
  ∃ new : List CInfo, E'.consts = new ++ E.consts ∧ (new.map CInfo.name).Nodup ∧
    ∀ c ∈ new, E.find c.name = none

theorem Extends.preserves {E E' : Env} (h : Extends E E') {n : Name} {c : CInfo}
    (hn : E.find n = some c) : E'.find n = some c := by
  obtain ⟨new, hE, _, hf⟩ := h
  unfold Env.find at hn ⊢
  rw [hE, find_append_old new E.consts n]
  · exact hn
  · intro c' hc' heq
    have := hf c' hc'
    unfold Env.find at this
    rw [heq, hn] at this
    exact nomatch this

theorem Extends.finds {E E' : Env} (h : Extends E E') :
    ∃ new : List CInfo, E'.consts = new ++ E.consts ∧ ∀ c ∈ new, E.find c.name = none ∧ E'.find c.name = some c := by
  obtain ⟨new, hE, hnd, hf⟩ := h
  refine ⟨new, hE, fun c hc => ⟨hf c hc, ?_⟩⟩
  unfold Env.find
  rw [hE]
  exact find_append_new new E.consts hnd c hc

theorem extends_add {E : Env} {c : CInfo} (h : E.find c.name = none) : Extends E (E.add c) :=
  ⟨[c], rfl, List.pairwise_singleton _ _, fun c' hc' => by
    rcases List.mem_singleton.1 hc' with rfl; exact h⟩

theorem nodup_reverse_map {cs : List CInfo} (h : (cs.map CInfo.name).Nodup) :
    (cs.reverse.map CInfo.name).Nodup := by
  rw [List.map_reverse, List.Nodup, List.pairwise_reverse]
  exact h.imp (fun h e => h e.symm)

theorem extends_addAll {E : Env} {cs : List CInfo} (hnd : (cs.map CInfo.name).Nodup)
    (hf : ∀ c ∈ cs, E.find c.name = none) : Extends E (addAll E cs) :=
  ⟨cs.reverse, addAll_consts E cs, nodup_reverse_map hnd, fun c hc => hf c (List.mem_reverse.1 hc)⟩

/-! ## (a) Every path performs exactly its documented checks -/

theorem addDecl_axiom_iff {O : Oracle} (hL : LevelFlags O) {E E' : Env} {c : ConstVal} {u : Bool} :
    addDecl O true E (.axiomD c u) = some E' ↔
      Admissible O E (.axiomD c u) ∧ E' = installed E (.axiomD c u) := by
  simp only [addDecl, ite_true, Admissible, installed]
  rw [ite_some, checkConstVal_iff hL]
  exact ⟨fun ⟨h, h'⟩ => ⟨h, h'.symm⟩, fun ⟨h, h'⟩ => ⟨h, h'.symm⟩⟩

theorem addDecl_defn_iff {O : Oracle} (hL : LevelFlags O) {E E' : Env} {d : DefnVal} :
    addDecl O true E (.defnD d) = some E' ↔
      Admissible O E (.defnD d) ∧ E' = installed E (.defnD d) := by
  simp only [addDecl, ite_true, Admissible, installed]
  cases hs : d.safety with
  | unsafeS =>
      constructor
      · intro h
        cases h1 : checkConstVal O E .unsafeOk d.c <;> simp only [h1] at h
        · exact nomatch h
        · cases h2 : checkValue O (E.add (defnInfo d)) .unsafeOk d.c.lparams d.c.type d.value <;>
            simp only [h2] at h
          · exact nomatch h
          · simp only [ite_true, Option.some.injEq] at h
            exact ⟨⟨(checkConstVal_iff hL _ _ _).1 h1, (checkValue_iff hL _ _ _ _ _).1 h2⟩, h.symm⟩
      · rintro ⟨⟨h1, h2⟩, rfl⟩
        rw [(checkConstVal_iff hL _ _ _).2 h1, (checkValue_iff hL _ _ _ _ _).2 h2]
        rfl
  | safeS | partialS =>
      simp only
      rw [ite_some, Bool.and_eq_true, checkConstVal_iff hL, checkValue_iff hL]
      exact ⟨fun ⟨h, h'⟩ => ⟨h, h'.symm⟩, fun ⟨h, h'⟩ => ⟨h, h'.symm⟩⟩

theorem addDecl_thm_iff {O : Oracle} (hL : LevelFlags O) {E E' : Env} {c : ConstVal} {v : Expr} :
    addDecl O true E (.thmD c v) = some E' ↔
      Admissible O E (.thmD c v) ∧ E' = installed E (.thmD c v) := by
  simp only [addDecl, ite_true, Admissible, installed]
  rw [ite_some, Bool.and_eq_true, Bool.and_eq_true, checkConstVal_iff hL, checkValue_iff hL,
    isPropOK_iff]
  exact ⟨fun ⟨⟨⟨h1, h2⟩, h3⟩, h'⟩ => ⟨⟨h1, h2, h3⟩, h'.symm⟩,
    fun ⟨⟨h1, h2, h3⟩, h'⟩ => ⟨⟨⟨h1, h2⟩, h3⟩, h'.symm⟩⟩

theorem addDecl_opaque_iff {O : Oracle} (hL : LevelFlags O) {E E' : Env} {c : ConstVal} {v : Expr}
    {u : Bool} : addDecl O true E (.opaqueD c v u) = some E' ↔
      Admissible O E (.opaqueD c v u) ∧ E' = installed E (.opaqueD c v u) := by
  simp only [addDecl, ite_true, Admissible, installed]
  rw [ite_some, Bool.and_eq_true, checkConstVal_iff hL, checkValue_iff hL]
  exact ⟨fun ⟨h, h'⟩ => ⟨h, h'.symm⟩, fun ⟨h, h'⟩ => ⟨h, h'.symm⟩⟩

theorem quot_all_iff (E : Env) :
    quotInfos.all (fun c => (E.find c.name).isNone) = true ↔ ∀ c ∈ quotInfos, E.find c.name = none := by
  simp only [List.all_eq_true, Option.isNone_iff_eq_none]

theorem eqTypeOK_iff (E : Env) : eqTypeOK E = true ↔ EqOK E := by
  unfold eqTypeOK EqOK
  constructor
  · intro h
    cases he : E.find eqN with
    | none => rw [he] at h; exact nomatch h
    | some ei =>
      rw [he] at h
      simp only at h
      cases hk : ei.kind with
      | inductK ctors =>
        rw [hk] at h
        cases ctors with
        | nil => exact nomatch h
        | cons k ks =>
          cases ks with
          | cons _ _ => exact nomatch h
          | nil =>
            cases hl : ei.lparams with
            | nil => rw [hl] at h; exact nomatch h
            | cons u us =>
              cases us with
              | cons _ _ => rw [hl] at h; exact nomatch h
              | nil =>
                rw [hl] at h
                simp only [Bool.and_eq_true, eqE_iff] at h
                obtain ⟨h1, h2⟩ := h
                cases hki : E.find k with
                | none => rw [hki] at h2; exact nomatch h2
                | some ki =>
                  rw [hki] at h2
                  simp only at h2
                  cases hkl : ki.lparams with
                  | nil => rw [hkl] at h2; exact nomatch h2
                  | cons u' us' =>
                    rw [hkl] at h2
                    exact ⟨ei, k, u, ki, u', us', rfl, hk, hl, h1, hki, hkl, eqE_iff.1 h2⟩
      | axiomK | defnK _ | thmK | opaqueK | quotK _ | otherK => rw [hk] at h; exact nomatch h
  · rintro ⟨ei, k, u, ki, u', us, he, hk, hl, ht, hki, hkl, hkt⟩
    rw [he]
    simp only
    rw [hk, hl]
    simp only [Bool.and_eq_true, eqE_iff]
    refine ⟨ht, ?_⟩
    rw [hki]
    simp only
    rw [hkl]
    exact eqE_iff.2 hkt

theorem addQuot_iff (E E' : Env) :
    addQuot E = some E' ↔
      (E.quotInit = true ∧ E' = E) ∨
      (E.quotInit = false ∧ EqOK E ∧ (∀ c ∈ quotInfos, E.find c.name = none) ∧
        E' = ⟨(addAll E quotInfos).consts, true⟩) := by
  unfold addQuot
  cases hq : E.quotInit
  · simp only [Bool.false_eq_true, ite_false, false_and, true_and, false_or]
    rw [ite_some, Bool.and_eq_true, eqTypeOK_iff, quot_all_iff]
    exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3.symm⟩, fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, h3.symm⟩⟩
  · simp only [ite_true, Option.some.injEq, true_and, Bool.true_eq_false, false_and, or_false]
    exact ⟨fun h => h.symm, fun h => h.symm⟩

theorem addDecl_quot_iff {O : Oracle} {E E' : Env} (check : Bool) :
    addDecl O check E .quotD = some E' ↔ Admissible O E .quotD ∧ E' = installed E .quotD := by
  simp only [addDecl, Admissible, installed]
  rw [addQuot_iff]
  cases hq : E.quotInit
  · simp [and_assoc]
  · simp

theorem addDecl_mutual_iff {O : Oracle} (hL : LevelFlags O) {E E' : Env} {ds : List DefnVal} :
    addDecl O true E (.mutualD ds) = some E' ↔
      Admissible O E (.mutualD ds) ∧ E' = installed E (.mutualD ds) := by
  simp only [addDecl, Admissible, installed]
  cases ds with
  | nil => simp [addMutual]
  | cons d0 rest =>
    simp only [addMutual, ite_true]
    cases hs : DSafety.eqb d0.safety .safeS
    · have hs' : d0.safety ≠ .safeS := fun h => by rw [DSafety.eqb_iff.2 h] at hs; exact nomatch hs
      simp only [Bool.false_eq_true, ite_false]
      rw [ite_some, Bool.and_eq_true, mutualHeaders_iff hL, List.all_eq_true]
      constructor
      · rintro ⟨⟨⟨hsl, _, hnd, hh⟩, hv⟩, rfl⟩
        refine ⟨⟨d0, rest, rfl, hs', hsl, hnd, hh, fun d hd => (checkValue_iff hL _ _ _ _ _).1 (hv d hd)⟩, rfl⟩
      · rintro ⟨⟨d0', rest', heq, _, hsl, hnd, hh, hv⟩, rfl⟩
        cases heq
        refine ⟨⟨⟨hsl, fun _ _ h => List.not_mem_nil h, hnd, hh⟩,
          fun d hd => (checkValue_iff hL _ _ _ _ _).2 (hv d hd)⟩, rfl⟩
    · have hs' : d0.safety = .safeS := DSafety.eqb_iff.1 hs
      simp only [ite_true]
      constructor
      · intro h; exact nomatch h
      · rintro ⟨⟨d0', rest', heq, hne, _⟩, _⟩
        cases heq
        exact absurd hs' hne

/-- (a) With the checks on, a non-inductive declaration is admitted iff it is `Admissible`, and
then the environment becomes exactly `installed`. -/
theorem addDecl_iff {O : Oracle} (hL : LevelFlags O) {E E' : Env} {d : Decl}
    (hd : ∀ i, d ≠ .inductD i) :
    addDecl O true E d = some E' ↔ Admissible O E d ∧ E' = installed E d := by
  cases d with
  | axiomD c u => exact addDecl_axiom_iff hL
  | defnD d => exact addDecl_defn_iff hL
  | thmD c v => exact addDecl_thm_iff hL
  | opaqueD c v u => exact addDecl_opaque_iff hL
  | quotD => exact addDecl_quot_iff true
  | mutualD ds => exact addDecl_mutual_iff hL
  | inductD i => exact absurd rfl (hd i)

/-- (a) for inductive declarations: dispatched to `add_inductive`, whose answer is taken. -/
theorem addDecl_induct {O : Oracle} {E : Env} {check : Bool} {i : IndDecl} :
    addDecl O check E (.inductD i) = O.addInductive E i := rfl

/-- `Admissible` is all `add` checks: every admissible declaration is admitted. -/
theorem admissible_addDecl {O : Oracle} (hL : LevelFlags O) {E : Env} {d : Decl}
    (h : Admissible O E d) : ∃ E', addDecl O true E d = some E' := by
  cases d with
  | inductD i =>
      simp only [Admissible, Option.isSome_iff_exists] at h
      exact h
  | axiomD c u => exact ⟨_, (addDecl_iff hL (fun _ h => by cases h)).2 ⟨h, rfl⟩⟩
  | defnD d => exact ⟨_, (addDecl_iff hL (fun _ h => by cases h)).2 ⟨h, rfl⟩⟩
  | thmD c v => exact ⟨_, (addDecl_iff hL (fun _ h => by cases h)).2 ⟨h, rfl⟩⟩
  | opaqueD c v u => exact ⟨_, (addDecl_iff hL (fun _ h => by cases h)).2 ⟨h, rfl⟩⟩
  | quotD => exact ⟨_, (addDecl_iff hL (fun _ h => by cases h)).2 ⟨h, rfl⟩⟩
  | mutualD ds => exact ⟨_, (addDecl_iff hL (fun _ h => by cases h)).2 ⟨h, rfl⟩⟩

/-- Every accepted declaration was admissible, the inductive case included. -/
theorem addDecl_admissible {O : Oracle} (hL : LevelFlags O) {E E' : Env} {d : Decl}
    (h : addDecl O true E d = some E') : Admissible O E d := by
  cases d with
  | inductD i => simp only [Admissible, addDecl] at h ⊢; rw [h]; rfl
  | axiomD c u => exact ((addDecl_iff hL (fun _ h => by cases h)).1 h).1
  | defnD d => exact ((addDecl_iff hL (fun _ h => by cases h)).1 h).1
  | thmD c v => exact ((addDecl_iff hL (fun _ h => by cases h)).1 h).1
  | opaqueD c v u => exact ((addDecl_iff hL (fun _ h => by cases h)).1 h).1
  | quotD => exact ((addDecl_iff hL (fun _ h => by cases h)).1 h).1
  | mutualD ds => exact ((addDecl_iff hL (fun _ h => by cases h)).1 h).1

/-! ## (b) No path overwrites -/

/-- `add_inductive` only extends; an assumption about inductive.cpp, not proved here. -/
def InductiveExtends (O : Oracle) : Prop := ∀ E i E', O.addInductive E i = some E' → Extends E E'

theorem quotInfos_nodup : (quotInfos.map CInfo.name).Nodup := by
  decide

/-- (b) An accepted declaration extends the environment by constants with fresh, pairwise
distinct names (for inductive declarations, given that `add_inductive` does). -/
theorem addDecl_extends {O : Oracle} (hL : LevelFlags O) (hI : InductiveExtends O) {E E' : Env}
    {d : Decl} (h : addDecl O true E d = some E') : Extends E E' := by
  cases d with
  | inductD i => exact hI E i E' h
  | axiomD c u =>
      obtain ⟨hA, rfl⟩ := (addDecl_iff hL (fun _ h => by cases h)).1 h
      exact extends_add hA.fresh
  | defnD d =>
      obtain ⟨hA, rfl⟩ := (addDecl_iff hL (fun _ h => by cases h)).1 h
      simp only [Admissible] at hA
      cases hs : d.safety <;> rw [hs] at hA <;> exact extends_add hA.1.fresh
  | thmD c v =>
      obtain ⟨hA, rfl⟩ := (addDecl_iff hL (fun _ h => by cases h)).1 h
      exact extends_add hA.1.fresh
  | opaqueD c v u =>
      obtain ⟨hA, rfl⟩ := (addDecl_iff hL (fun _ h => by cases h)).1 h
      exact extends_add hA.1.fresh
  | quotD =>
      obtain ⟨hA, rfl⟩ := (addDecl_iff hL (fun _ h => by cases h)).1 h
      simp only [installed]
      cases hq : E.quotInit
      · simp only [Admissible, hq, Bool.false_eq_true, false_or] at hA
        simp only [Bool.false_eq_true, ite_false]
        obtain ⟨new, hc, hnd, hf⟩ := extends_addAll (E := E) quotInfos_nodup hA.2
        exact ⟨new, hc, hnd, hf⟩
      · exact ⟨[], rfl, List.Pairwise.nil, fun _ h => absurd h List.not_mem_nil⟩
  | mutualD ds =>
      obtain ⟨hA, rfl⟩ := (addDecl_iff hL (fun _ h => by cases h)).1 h
      obtain ⟨d0, rest, rfl, _, _, hnd, hh, _⟩ := hA
      apply extends_addAll
      · rw [List.map_map]; exact hnd
      · intro c hc
        obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hc
        exact (hh d hd).fresh

/-- (b) No constant of the old environment changes. -/
theorem addDecl_preserves {O : Oracle} (hL : LevelFlags O) (hI : InductiveExtends O) {E E' : Env}
    {d : Decl} (h : addDecl O true E d = some E') {n : Name} {c : CInfo} (hn : E.find n = some c) :
    E'.find n = some c :=
  (addDecl_extends hL hI h).preserves hn

/-- (b) Every new constant was absent and is found under its name afterwards. -/
theorem addDecl_finds {O : Oracle} (hL : LevelFlags O) (hI : InductiveExtends O) {E E' : Env}
    {d : Decl} (h : addDecl O true E d = some E') :
    ∃ new : List CInfo, E'.consts = new ++ E.consts ∧
      ∀ c ∈ new, E.find c.name = none ∧ E'.find c.name = some c :=
  (addDecl_extends hL hI h).finds

/-- With the checks off nothing is checked: a non-quotient, non-mutual, non-inductive
declaration is always added. -/
theorem addDecl_unchecked {O : Oracle} {E : Env} {d : Decl}
    (h1 : d ≠ .quotD) (h2 : ∀ ds, d ≠ .mutualD ds) (h3 : ∀ i, d ≠ .inductD i) :
    addDecl O false E d = some (installed E d) := by
  cases d with
  | axiomD c u => rfl
  | defnD d => cases hs : d.safety <;> simp [addDecl, installed, hs]
  | thmD c v => rfl
  | opaqueD c v u => rfl
  | quotD => exact absurd rfl h1
  | mutualD ds => exact absurd rfl (h2 ds)
  | inductD i => exact absurd rfl (h3 i)

/-! ## (c) Quotients -/

/-- (c) Once initialized, `add_quot` changes nothing; otherwise it needs `Eq` as documented and
four free names, and adds exactly the four constants, whatever the check flag. -/
theorem quot_installs {O : Oracle} {E E' : Env} (check : Bool)
    (h : addDecl O check E .quotD = some E') (hq : E.quotInit = false) :
    EqOK E ∧ (∀ c ∈ quotInfos, E.find c.name = none) ∧ E'.quotInit = true ∧
      E'.consts = quotInfos.reverse ++ E.consts ∧
      E'.find quotN = some ⟨quotN, [0], quotType, none, .quotK .type, false⟩ ∧
      E'.find quotMkN = some ⟨quotMkN, [0], quotMkType, none, .quotK .mk, false⟩ ∧
      E'.find quotLiftN = some ⟨quotLiftN, [0, 1], quotLiftType, none, .quotK .lift, false⟩ ∧
      E'.find quotIndN = some ⟨quotIndN, [0], quotIndType, none, .quotK .ind, false⟩ := by
  simp only [addDecl] at h
  rcases (addQuot_iff E E').1 h with ⟨h1, _⟩ | ⟨_, hEq, hf, rfl⟩
  · rw [hq] at h1; exact nomatch h1
  · have hc : (⟨(addAll E quotInfos).consts, true⟩ : Env).consts = quotInfos.reverse ++ E.consts :=
      addAll_consts E quotInfos
    have hfind : ∀ c ∈ quotInfos, (⟨(addAll E quotInfos).consts, true⟩ : Env).find c.name = some c := by
      intro c hc'
      unfold Env.find
      rw [hc]
      exact find_append_new _ _ (nodup_reverse_map quotInfos_nodup) c (List.mem_reverse.2 hc')
    refine ⟨hEq, hf, rfl, hc, ?_, ?_, ?_, ?_⟩
    · exact hfind ⟨quotN, [0], quotType, none, .quotK .type, false⟩ (by simp [quotInfos])
    · exact hfind ⟨quotMkN, [0], quotMkType, none, .quotK .mk, false⟩ (by simp [quotInfos])
    · exact hfind ⟨quotLiftN, [0, 1], quotLiftType, none, .quotK .lift, false⟩ (by simp [quotInfos])
    · exact hfind ⟨quotIndN, [0], quotIndType, none, .quotK .ind, false⟩ (by simp [quotInfos])

/-- (c) `add_quot` on an initialized environment is the identity. -/
theorem quot_idem {O : Oracle} {E : Env} (check : Bool) (hq : E.quotInit = true) :
    addDecl O check E .quotD = some E := by
  simp [addDecl, addQuot, hq]

/-- (c) Before `Quot` is initialized, `add_quot` fails without `Eq`. -/
theorem quot_needs_eq {O : Oracle} {E : Env} (check : Bool) (hq : E.quotInit = false)
    (he : E.find eqN = none) : addDecl O check E .quotD = none := by
  cases h : addDecl O check E .quotD with
  | none => rfl
  | some E' =>
      obtain ⟨⟨ei, _, _, _, _, _, hei, _⟩, _⟩ := quot_installs check h hq
      rw [he] at hei; exact nomatch hei

/-! ## (d) A theorem's type is a Prop -/

/-- (d) An admitted theorem's type is a Prop: the inferred type of its type reduces to a sort
whose level is zero under every assignment (TB-K-ISPROP, TB-K-LEVEL). -/
theorem thm_prop {O : Oracle} (hL : LevelFlags O) {E E' : Env} {c : ConstVal} {v : Expr}
    (h : addDecl O true E (.thmD c v) = some E') :
    ∃ S l, O.infer E .safe c.type = some S ∧
      Formalization.Kernel.IsProp.ensureSort (propOracle O E .safe) S = some l ∧ ∀ σ, eval σ l = 0 := by
  obtain ⟨⟨_, hp, _⟩, _⟩ := (addDecl_thm_iff hL).1 h
  obtain ⟨S, l, hS, hl, hz⟩ := (Formalization.Kernel.IsProp.isProp_eq_some_iff _ _ _).1 hp
  exact ⟨S, l, hS, hl, (normalizesToZero_iff l).1 hz⟩

/-- (d) The value of an admitted theorem has a type `is_def_eq` to the declared type, checked in
the old environment in safe mode, and neither type nor value has a free variable. -/
theorem thm_value {O : Oracle} (hL : LevelFlags O) {E E' : Env} {c : ConstVal} {v : Expr}
    (h : addDecl O true E (.thmD c v) = some E') :
    Closed c.type ∧ Closed v ∧ ∃ T, O.check E .safe c.lparams v = some T ∧ O.isDefEq E .safe T c.type = true :=
  let ⟨⟨hh, _, hv⟩, _⟩ := (addDecl_thm_iff hL).1 h
  ⟨hh.closed, hv.closed, hv.typed⟩

/-! ## Bridge: the inference oracle from TB-K-INFER's mirror -/

/-- The oracle with TB-K-INFER's executable mirror `inferF` at fuel `n` for `check` and
`infer_type`, over a checker `mk E m lps` that the caller builds from the environment, the mode
and the level parameters (`none`: `infer_type`, which does not check levels). -/
def Oracle.ofInfer (mk : Env → Safety → Option (List Nat) → Formalization.Kernel.Infer.Checker)
    (n : Nat) (addInd : Env → IndDecl → Option Env) (D : Formalization.Kernel.ExprData.Ctx Level) :
    Oracle where
  check E m lps e := Formalization.Kernel.Infer.inferF (mk E m (some lps)) n [] false e
  infer E m e := Formalization.Kernel.Infer.inferF (mk E m none) n [] true e
  whnf E m e := some ((mk E m none).whnf [] e)
  isDefEq E m a b := (mk E m none).isDefEq [] false a b
  addInductive := addInd
  data := D

/-- Through the bridge, an admitted theorem's value has a checking-mode derivation in TB-K-INFER's
relation, in safe mode with the theorem's universe parameters. -/
theorem thm_derive {mk : Env → Safety → Option (List Nat) → Formalization.Kernel.Infer.Checker}
    {n : Nat} {addInd : Env → IndDecl → Option Env} {D : Formalization.Kernel.ExprData.Ctx Level}
    (hL : LevelFlags (Oracle.ofInfer mk n addInd D)) {E E' : Env} {c : ConstVal} {v : Expr}
    (h : addDecl (Oracle.ofInfer mk n addInd D) true E (.thmD c v) = some E') :
    ∃ T, Formalization.Kernel.Infer.Derive (mk E .safe (some c.lparams)) (.infer [] false v T) ∧
      (mk E .safe none).isDefEq [] false T c.type = true := by
  obtain ⟨_, _, T, hT, hd⟩ := thm_value hL h
  exact ⟨T, Formalization.Kernel.Infer.inferF_sound hT, hd⟩

/-- Through the bridge, the type of every admitted constant has a checking-mode derivation whose
result `ensure_sort` turns into a sort. -/
theorem header_derive {mk : Env → Safety → Option (List Nat) → Formalization.Kernel.Infer.Checker}
    {n : Nat} {addInd : Env → IndDecl → Option Env} {D : Formalization.Kernel.ExprData.Ctx Level}
    {E : Env} {m : Safety} {c : ConstVal} (h : Header (Oracle.ofInfer mk n addInd D) E m c) :
    ∃ S l, Formalization.Kernel.Infer.Derive (mk E m (some c.lparams)) (.infer [] false c.type S) ∧
      Formalization.Kernel.IsProp.ensureSort (propOracle (Oracle.ofInfer mk n addInd D) E m) S = some l := by
  obtain ⟨S, l, hS, hl⟩ := h.sort
  exact ⟨S, l, Formalization.Kernel.Infer.inferF_sound hS, hl⟩

/-! ## Non-degeneracy: wrong mirrors refuted on a concrete oracle -/

/-- The type of a constant or a sort, read off the environment (no level instantiation). -/
def exType (E : Env) : Expr → Option Expr
  | .sort l => some (.sort (.succ l))
  | .const n _ => (E.find n).map CInfo.type
  | _ => none

/-- A data context with zero hashes and no level flags. -/
def exData : Formalization.Kernel.ExprData.Ctx Level :=
  ⟨fun a b => a + b, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0,
    fun _ => false, fun _ => false⟩

/-- A concrete oracle: inference of constants and sorts, `whnf` the identity, `is_def_eq`
syntactic equality, no inductive declarations. -/
def exO : Oracle where
  check E _ _ e := exType E e
  infer E _ e := exType E e
  whnf _ _ e := some e
  isDefEq _ _ a b := eqE a b
  addInductive _ _ := none
  data := exData

theorem exO_levelFlags : LevelFlags exO := fun _ => rfl

def natE : Expr := .const ["Nat"] []
def zeroE : Expr := .const ["Nat", "zero"] []
def trueE : Expr := .const ["True"] []
def introE : Expr := .const ["True", "intro"] []

/-- `Nat : Type`, `Nat.zero : Nat`, `True : Prop`, `True.intro : True`, as axioms. -/
def exE : Env :=
  ⟨[⟨["True", "intro"], [], trueE, none, .axiomK, false⟩, ⟨["True"], [], prop, none, .axiomK, false⟩,
    ⟨["Nat", "zero"], [], natE, none, .axiomK, false⟩, ⟨["Nat"], [], .sort (.succ .zero), none, .axiomK, false⟩],
   false⟩

/-- `add_theorem` without the `is_prop` check. -/
def addTheoremNoProp (O : Oracle) (E : Env) (c : ConstVal) (v : Expr) : Option Env :=
  if checkConstVal O E .safe c && checkValue O E .safe c.lparams c.type v then some (E.add (thmInfo c v))
  else none

/-- `add_axiom` without `check_name`. -/
def addAxiomNoName (O : Oracle) (E : Env) (c : ConstVal) : Option Env :=
  if noDupParams c.lparams && closedOK O c.type &&
      (match O.check E .safe c.lparams c.type with
       | some s => (Formalization.Kernel.IsProp.ensureSort (propOracle O E .safe) s).isSome
       | none => false)
  then some (E.add (axiomInfo c false)) else none

/-- `add_mutual` without the block duplicate check (the `found` set). -/
def mutualHeadersNoDup (O : Oracle) (E : Env) (m : Safety) (s : DSafety) (lps : List Nat) :
    List DefnVal → Bool
  | [] => true
  | d :: ds => DSafety.eqb d.safety s && d.c.lparams == lps && checkConstVal O E m d.c &&
      mutualHeadersNoDup O E m s lps ds

def addMutualNoDup (O : Oracle) (E : Env) : List DefnVal → Option Env
  | [] => none
  | d0 :: ds =>
    if DSafety.eqb d0.safety .safeS then none
    else
      let E' := addAll E ((d0 :: ds).map defnInfo)
      if mutualHeadersNoDup O E d0.safety.mode d0.safety d0.c.lparams (d0 :: ds) &&
          (d0 :: ds).all (fun d => checkValue O E' d0.safety.mode d.c.lparams d.c.type d.value)
      then some E' else none

/-- The type the environment answers for a name, as a Boolean comparison. -/
def typeIs (E : Option Env) (n : Name) (t : Expr) : Bool :=
  match E with
  | some E => match E.find n with
    | some c => eqE c.type t
    | none => false
  | none => false

/-- `theorem t : Nat := Nat.zero` is refused, and admitted by a mirror without the Prop check;
`theorem t : True := True.intro` is admitted by both. -/
theorem noProp_refuted :
    (addDecl exO true exE (.thmD ⟨["t"], [], natE⟩ zeroE)).isSome = false ∧
    (addTheoremNoProp exO exE ⟨["t"], [], natE⟩ zeroE).isSome = true ∧
    (addDecl exO true exE (.thmD ⟨["t"], [], trueE⟩ introE)).isSome = true := by
  decide

/-- Redeclaring `Nat.zero : Prop` is refused; without `check_name` it is admitted and the old
constant is overwritten. Unchecked, the kernel itself overwrites. -/
theorem noName_refuted :
    (addDecl exO true exE (.axiomD ⟨["Nat", "zero"], [], prop⟩ false)).isSome = false ∧
    typeIs (addAxiomNoName exO exE ⟨["Nat", "zero"], [], prop⟩) ["Nat", "zero"] prop = true ∧
    typeIs (some exE) ["Nat", "zero"] natE = true := by
  decide

theorem unchecked_overwrites :
    typeIs (addDecl exO false exE (.axiomD ⟨["Nat", "zero"], [], prop⟩ false)) ["Nat", "zero"] prop = true := by
  decide

/-- A block with two members named `f` is refused; without the block duplicate check it is
admitted, and the first member's type (`Nat`) is lost behind the second's (`True`). -/
theorem mutualDup_refuted :
    (addDecl exO true exE (.mutualD [⟨⟨["f"], [], natE⟩, zeroE, .partialS⟩,
      ⟨⟨["f"], [], trueE⟩, introE, .partialS⟩])).isSome = false ∧
    typeIs (addMutualNoDup exO exE [⟨⟨["f"], [], natE⟩, zeroE, .partialS⟩,
      ⟨⟨["f"], [], trueE⟩, introE, .partialS⟩]) ["f"] trueE = true ∧
    (addDecl exO true exE (.mutualD [⟨⟨["f"], [], natE⟩, zeroE, .partialS⟩,
      ⟨⟨["g"], [], trueE⟩, introE, .partialS⟩])).isSome = true := by
  decide

/-- `Eq` and `Eq.refl` as `check_eq_type` expects them, over `exE`. -/
def exEq : Env :=
  ⟨⟨["Eq", "refl"], [7], eqReflType 7, none, .otherK, false⟩ ::
    ⟨eqN, [7], eqType 7, none, .inductK [["Eq", "refl"]], false⟩ :: exE.consts, false⟩

/-- `Quot` is refused without `Eq`, admitted with it (and again, as a no-op), and refused when one
of its names is taken. -/
theorem quot_examples :
    (addDecl exO true exE .quotD).isSome = false ∧
    typeIs (addDecl exO true exEq .quotD) quotLiftN quotLiftType = true ∧
    ((addDecl exO true exEq .quotD).bind (fun E => addDecl exO true E .quotD)).isSome = true ∧
    (addDecl exO true (exEq.add ⟨quotIndN, [], prop, none, .axiomK, false⟩) .quotD).isSome = false := by
  decide

end Formalization.Kernel.Env
