/-
Challenge for Formalization/Kernel/Env.lean (draft node for TB-K-ENV: the declaration paths of
environment.cpp and add_quot of quot.cpp at 470d5ce).

Drafted from the solution's source by reports/env/make-challenge.py and read by hand. Every
definition is the solution's, copied in full and compared by comparator: the declarations and the
environment (`DSafety`, `ConstVal`, `DefnVal`, `IndDecl`, `Decl`, `QuotKind`, `Kind`, `CInfo`,
`Env`, `find`, `Env.add`, `addAll`), the checker as oracles (`Oracle`, `sortOf`, `propOracle`), the
checks (`closedOK`, `natIn`, `nameIn`, `noDupParams`, `checkConstVal`, `checkValue`, `isPropOK`),
the installed constants and the quotient types, `eqTypeOK`, `addQuot`, `mutualHeaders`,
`addMutual`, `addDecl`, the declarative specification (`Closed`, `Header`, `Value`, `EqOK`,
`Admissible`, `installed`, `LevelFlags`, `Extends`, `InductiveExtends`), the bridge
`Oracle.ofInfer`, and the concrete oracle, environments and wrong mirrors of the non-degeneracy
theorems. None is a hole, none derives an instance; term equality is TB-K-WHNF's written-out
`eqE`. The statements are the solution's, with `sorry` proofs; auxiliary lemmas are not restated.

The claims: each check decides its declarative condition; with the checks on, `add` admits a
declaration iff it is admissible and then installs exactly its constants; accepted declarations
only extend the environment by fresh, distinct names; `add_quot` needs `Eq` and installs the four
documented constants once; a theorem's type is a Prop; a mirror without the Prop check, without
`check_name` or without the block duplicate check is refuted on a concrete oracle.
-/
import Challenges.Kernel.ExprData
import Challenges.Kernel.IsProp
import Challenges.Kernel.Whnf
import Challenges.Kernel.Infer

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

/-- The closure check passes exactly on terms with no free variable (TB-K-EXPRDATA,
`checkNoMVarNoFVar_iff`; the term mirror has no metavariables). -/
theorem closedOK_iff {O : Oracle} (hL : LevelFlags O) (e : Expr) : closedOK O e = true ↔ Closed e := by
  sorry

theorem checkConstVal_iff {O : Oracle} (hL : LevelFlags O) (E : Env) (m : Safety) (c : ConstVal) :
    checkConstVal O E m c = true ↔ Header O E m c := by
  sorry

theorem checkValue_iff {O : Oracle} (hL : LevelFlags O) (E : Env) (m : Safety) (lps : List Nat)
    (t v : Expr) : checkValue O E m lps t v = true ↔ Value O E m lps t v := by
  sorry

theorem isPropOK_iff (O : Oracle) (E : Env) (m : Safety) (t : Expr) :
    isPropOK O E m t = true ↔ Formalization.Kernel.IsProp.isProp (propOracle O E m) t = some true := by
  sorry

/-! ## The mutual block -/

theorem mutualHeaders_iff {O : Oracle} (hL : LevelFlags O) (E : Env) (m : Safety) (s : DSafety)
    (lps : List Nat) : ∀ (ds : List DefnVal) (found : List Name),
    mutualHeaders O E m s lps found ds = true ↔
      (∀ d ∈ ds, d.safety = s ∧ d.c.lparams = lps) ∧ (∀ d ∈ ds, d.c.name ∉ found) ∧
      (ds.map (fun d => d.c.name)).Nodup ∧ ∀ d ∈ ds, Header O E m d.c := by
  sorry

/-! ## The constant list after adding -/

/-- An extension of `E` by fresh, distinct constants. -/
def Extends (E E' : Env) : Prop :=
  ∃ new : List CInfo, E'.consts = new ++ E.consts ∧ (new.map CInfo.name).Nodup ∧
    ∀ c ∈ new, E.find c.name = none

theorem Extends.preserves {E E' : Env} (h : Extends E E') {n : Name} {c : CInfo}
    (hn : E.find n = some c) : E'.find n = some c := by
  sorry

theorem Extends.finds {E E' : Env} (h : Extends E E') :
    ∃ new : List CInfo, E'.consts = new ++ E.consts ∧ ∀ c ∈ new, E.find c.name = none ∧ E'.find c.name = some c := by
  sorry

/-! ## (a) Every path performs exactly its documented checks -/

theorem addDecl_axiom_iff {O : Oracle} (hL : LevelFlags O) {E E' : Env} {c : ConstVal} {u : Bool} :
    addDecl O true E (.axiomD c u) = some E' ↔
      Admissible O E (.axiomD c u) ∧ E' = installed E (.axiomD c u) := by
  sorry

theorem addDecl_defn_iff {O : Oracle} (hL : LevelFlags O) {E E' : Env} {d : DefnVal} :
    addDecl O true E (.defnD d) = some E' ↔
      Admissible O E (.defnD d) ∧ E' = installed E (.defnD d) := by
  sorry

theorem addDecl_thm_iff {O : Oracle} (hL : LevelFlags O) {E E' : Env} {c : ConstVal} {v : Expr} :
    addDecl O true E (.thmD c v) = some E' ↔
      Admissible O E (.thmD c v) ∧ E' = installed E (.thmD c v) := by
  sorry

theorem addDecl_opaque_iff {O : Oracle} (hL : LevelFlags O) {E E' : Env} {c : ConstVal} {v : Expr}
    {u : Bool} : addDecl O true E (.opaqueD c v u) = some E' ↔
      Admissible O E (.opaqueD c v u) ∧ E' = installed E (.opaqueD c v u) := by
  sorry

theorem eqTypeOK_iff (E : Env) : eqTypeOK E = true ↔ EqOK E := by
  sorry

theorem addQuot_iff (E E' : Env) :
    addQuot E = some E' ↔
      (E.quotInit = true ∧ E' = E) ∨
      (E.quotInit = false ∧ EqOK E ∧ (∀ c ∈ quotInfos, E.find c.name = none) ∧
        E' = ⟨(addAll E quotInfos).consts, true⟩) := by
  sorry

theorem addDecl_quot_iff {O : Oracle} {E E' : Env} (check : Bool) :
    addDecl O check E .quotD = some E' ↔ Admissible O E .quotD ∧ E' = installed E .quotD := by
  sorry

theorem addDecl_mutual_iff {O : Oracle} (hL : LevelFlags O) {E E' : Env} {ds : List DefnVal} :
    addDecl O true E (.mutualD ds) = some E' ↔
      Admissible O E (.mutualD ds) ∧ E' = installed E (.mutualD ds) := by
  sorry

/-- (a) With the checks on, a non-inductive declaration is admitted iff it is `Admissible`, and
then the environment becomes exactly `installed`. -/
theorem addDecl_iff {O : Oracle} (hL : LevelFlags O) {E E' : Env} {d : Decl}
    (hd : ∀ i, d ≠ .inductD i) :
    addDecl O true E d = some E' ↔ Admissible O E d ∧ E' = installed E d := by
  sorry

/-- (a) for inductive declarations: dispatched to `add_inductive`, whose answer is taken. -/
theorem addDecl_induct {O : Oracle} {E : Env} {check : Bool} {i : IndDecl} :
    addDecl O check E (.inductD i) = O.addInductive E i := by
  sorry

/-- `Admissible` is all `add` checks: every admissible declaration is admitted. -/
theorem admissible_addDecl {O : Oracle} (hL : LevelFlags O) {E : Env} {d : Decl}
    (h : Admissible O E d) : ∃ E', addDecl O true E d = some E' := by
  sorry

/-- Every accepted declaration was admissible, the inductive case included. -/
theorem addDecl_admissible {O : Oracle} (hL : LevelFlags O) {E E' : Env} {d : Decl}
    (h : addDecl O true E d = some E') : Admissible O E d := by
  sorry

/-! ## (b) No path overwrites -/

/-- `add_inductive` only extends; an assumption about inductive.cpp, not proved here. -/
def InductiveExtends (O : Oracle) : Prop := ∀ E i E', O.addInductive E i = some E' → Extends E E'

/-- (b) An accepted declaration extends the environment by constants with fresh, pairwise
distinct names (for inductive declarations, given that `add_inductive` does). -/
theorem addDecl_extends {O : Oracle} (hL : LevelFlags O) (hI : InductiveExtends O) {E E' : Env}
    {d : Decl} (h : addDecl O true E d = some E') : Extends E E' := by
  sorry

/-- (b) No constant of the old environment changes. -/
theorem addDecl_preserves {O : Oracle} (hL : LevelFlags O) (hI : InductiveExtends O) {E E' : Env}
    {d : Decl} (h : addDecl O true E d = some E') {n : Name} {c : CInfo} (hn : E.find n = some c) :
    E'.find n = some c := by
  sorry

/-- (b) Every new constant was absent and is found under its name afterwards. -/
theorem addDecl_finds {O : Oracle} (hL : LevelFlags O) (hI : InductiveExtends O) {E E' : Env}
    {d : Decl} (h : addDecl O true E d = some E') :
    ∃ new : List CInfo, E'.consts = new ++ E.consts ∧
      ∀ c ∈ new, E.find c.name = none ∧ E'.find c.name = some c := by
  sorry

/-- With the checks off nothing is checked: a non-quotient, non-mutual, non-inductive
declaration is always added. -/
theorem addDecl_unchecked {O : Oracle} {E : Env} {d : Decl}
    (h1 : d ≠ .quotD) (h2 : ∀ ds, d ≠ .mutualD ds) (h3 : ∀ i, d ≠ .inductD i) :
    addDecl O false E d = some (installed E d) := by
  sorry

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
  sorry

/-- (c) `add_quot` on an initialized environment is the identity. -/
theorem quot_idem {O : Oracle} {E : Env} (check : Bool) (hq : E.quotInit = true) :
    addDecl O check E .quotD = some E := by
  sorry

/-- (c) Before `Quot` is initialized, `add_quot` fails without `Eq`. -/
theorem quot_needs_eq {O : Oracle} {E : Env} (check : Bool) (hq : E.quotInit = false)
    (he : E.find eqN = none) : addDecl O check E .quotD = none := by
  sorry

/-! ## (d) A theorem's type is a Prop -/

/-- (d) An admitted theorem's type is a Prop: the inferred type of its type reduces to a sort
whose level is zero under every assignment (TB-K-ISPROP, TB-K-LEVEL). -/
theorem thm_prop {O : Oracle} (hL : LevelFlags O) {E E' : Env} {c : ConstVal} {v : Expr}
    (h : addDecl O true E (.thmD c v) = some E') :
    ∃ S l, O.infer E .safe c.type = some S ∧
      Formalization.Kernel.IsProp.ensureSort (propOracle O E .safe) S = some l ∧ ∀ σ, eval σ l = 0 := by
  sorry

/-- (d) The value of an admitted theorem has a type `is_def_eq` to the declared type, checked in
the old environment in safe mode, and neither type nor value has a free variable. -/
theorem thm_value {O : Oracle} (hL : LevelFlags O) {E E' : Env} {c : ConstVal} {v : Expr}
    (h : addDecl O true E (.thmD c v) = some E') :
    Closed c.type ∧ Closed v ∧ ∃ T, O.check E .safe c.lparams v = some T ∧ O.isDefEq E .safe T c.type = true := by
  sorry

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
  sorry

/-- Through the bridge, the type of every admitted constant has a checking-mode derivation whose
result `ensure_sort` turns into a sort. -/
theorem header_derive {mk : Env → Safety → Option (List Nat) → Formalization.Kernel.Infer.Checker}
    {n : Nat} {addInd : Env → IndDecl → Option Env} {D : Formalization.Kernel.ExprData.Ctx Level}
    {E : Env} {m : Safety} {c : ConstVal} (h : Header (Oracle.ofInfer mk n addInd D) E m c) :
    ∃ S l, Formalization.Kernel.Infer.Derive (mk E m (some c.lparams)) (.infer [] false c.type S) ∧
      Formalization.Kernel.IsProp.ensureSort (propOracle (Oracle.ofInfer mk n addInd D) E m) S = some l := by
  sorry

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

theorem exO_levelFlags : LevelFlags exO := by
  sorry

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
  sorry

/-- Redeclaring `Nat.zero : Prop` is refused; without `check_name` it is admitted and the old
constant is overwritten. Unchecked, the kernel itself overwrites. -/
theorem noName_refuted :
    (addDecl exO true exE (.axiomD ⟨["Nat", "zero"], [], prop⟩ false)).isSome = false ∧
    typeIs (addAxiomNoName exO exE ⟨["Nat", "zero"], [], prop⟩) ["Nat", "zero"] prop = true ∧
    typeIs (some exE) ["Nat", "zero"] natE = true := by
  sorry

theorem unchecked_overwrites :
    typeIs (addDecl exO false exE (.axiomD ⟨["Nat", "zero"], [], prop⟩ false)) ["Nat", "zero"] prop = true := by
  sorry

/-- A block with two members named `f` is refused; without the block duplicate check it is
admitted, and the first member's type (`Nat`) is lost behind the second's (`True`). -/
theorem mutualDup_refuted :
    (addDecl exO true exE (.mutualD [⟨⟨["f"], [], natE⟩, zeroE, .partialS⟩,
      ⟨⟨["f"], [], trueE⟩, introE, .partialS⟩])).isSome = false ∧
    typeIs (addMutualNoDup exO exE [⟨⟨["f"], [], natE⟩, zeroE, .partialS⟩,
      ⟨⟨["f"], [], trueE⟩, introE, .partialS⟩]) ["f"] trueE = true ∧
    (addDecl exO true exE (.mutualD [⟨⟨["f"], [], natE⟩, zeroE, .partialS⟩,
      ⟨⟨["g"], [], trueE⟩, introE, .partialS⟩])).isSome = true := by
  sorry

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
  sorry

end Formalization.Kernel.Env
