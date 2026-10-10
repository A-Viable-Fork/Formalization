/-
Challenge for Formalization/Kernel/RecBuild.lean and Formalization/Kernel/RecBuildProof.lean
(draft node TB-K-RECBUILD: the recursor construction of inductive.cpp at 470d5ce).

Drafted from the solution's sources by reports/recbuild/make-challenge.py and read by hand. Every
definition is the solution's, copied in full and compared by comparator: the mirror (`IndType`,
`IndDecl`, `Variant`, `Cfg`, `St`, `RecInfo`, `cta`, `recName`, `mkLocal`, `mkPi`, `mkLam`,
`open1`, `eqList`, `Fixed`, `isIndName`, `hasIndOcc`, `validAt`, `findValid`, `getIIndices`, the
walks, `inferFVar`, `ihHead`, `Info`, `elimNameLoop`, `elimName`, `elimLevel`, `recLParams`,
`recLevels`, `mkInfo`, `mkInfos`, `mkIHs`, `mkMinor`, `mkMinors`, `mkMinorsAll`, `mkRecArg`,
`mkRecArgs`, `mkRule`, `mkRules`, `declRecs`, `build`), the specification (`CtorD`, `TypeD`,
`DeclD`, `pis`, `bvars`, `sh`, `mapFrom`, `stripPis`, `allCtors`, the `DeclD` functions,
`specElim`, `spec`), the proof vocabulary the statements use (`sig`, `op`, `VarSubst`, `Good`,
`bnd`, `binds`, `Has`, `Tel`, `GoodTel`, `Rel`, `annotNames`, `WF`, `NotPi`) and the concrete
configuration, declaration, hand-written type and rule of the non-degeneracy theorems. None is a
hole, none derives an instance; term equality is TB-K-WHNF's written-out `eqE`. The statements are
the solution's, with `sorry` proofs; auxiliary lemmas are not restated.

The claims: on a well-formed declaration in telescope form, with `whnf` returning its argument,
the recursor construction produces exactly the specified recursors (`build_encode`), through the
closing of opened telescopes (`close`, `op_sh`, `cta_op`) and `is_valid_ind_app` and
`is_rec_argument` deciding the syntactic conditions (`findValid_op`, `getIIndices_op`,
`isRecArg_spec`); the recursor and its rules have the arity recursor reduction relies on; the
motive universe and K follow TB-K-INDELIM's gates; on `N` the specification is the textbook
eliminator and the three wrong constructions are refuted.
-/
import Challenges.Kernel.Infer
import Challenges.Kernel.InductiveElim
import Challenges.Kernel.RecReduce
import Challenges.Kernel.Whnf

namespace Formalization.Kernel.RecBuild

open Formalization.Kernel.Level (Level)

open Formalization.Kernel.Expr (Expr Name)

open Formalization.Kernel.Expr.Expr (getAppFn getAppArgs mkAppN anyConst)

open Formalization.Kernel.DeBruijn (instantiate instantiateRev abstract fvars nth rename liftRen lams)

open Formalization.Kernel.Infer (Decl LCtx find mkBinding)

open Formalization.Kernel.Whnf (eqE)

open Formalization.Kernel.RecReduce (RecRule)

/-! ## The input: an `inductive_decl` -/

/-- `inductive_type`: name, type, and constructors as (name, type). -/
structure IndType where
  name : Name
  type : Expr
  ctors : List (Name × Expr)

/-- `inductive_decl`: universe parameters, number of parameters, the types, the unsafe flag. -/
structure IndDecl where
  lparams : List Nat
  nparams : Nat
  types : List IndType
  isUnsafe : Bool

/-- Which construction runs: the kernel's, or one of three wrong variants used only for
non-degeneracy (no inductive hypotheses; the motive's universe ignores the elimination gate;
the minor premises of each type in reverse order). -/
inductive Variant where
  | faithful
  | noIH
  | motiveIgnoresGate
  | reverseMinors

/-- What the earlier phases of `add_inductive_fn` computed, and the oracle. `whnf` is
`tc().whnf` in the current local context; `elimZero` is `elim_only_at_universe_zero()` and
`kTarget` is `m_K_target` (both TB-K-INDELIM's mirrors over the declaration's `Shape`); `cand i`
is the universe parameter named `u` (`i = 0`) or `u_i`; `fuel` bounds every telescope walk. -/
structure Cfg where
  whnf : LCtx → Expr → Expr
  elimZero : Bool
  kTarget : Bool
  cand : Nat → Nat
  fuel : Nat
  variant : Variant := .faithful

/-- The local context `m_lctx` and the name generator `m_ngen` (free variables are numbered). -/
structure St where
  lctx : LCtx
  next : Nat

/-- The recursor `declare_recursors` installs (`recursor_val`). -/
structure RecInfo where
  name : Name
  lparams : List Nat
  type : Expr
  all : List Name
  nparams : Nat
  nindices : Nat
  nmotives : Nat
  nminors : Nat
  rules : List RecRule
  k : Bool
  isUnsafe : Bool

/-! ## Helpers -/

def optParamN : Name := ["optParam"]

def autoParamN : Name := ["autoParam"]

def outParamN : Name := ["outParam"]

def semiOutParamN : Name := ["semiOutParam"]

/-- `consume_type_annotations` (Lean/Expr.lean, exported to the kernel): strip `optParam _ _`,
`autoParam _ _`, `outParam _` and `semiOutParam _` at the head. -/
def cta : Expr → Expr
  | .app (.app (.const n ls) a) b =>
    if n == optParamN || n == autoParamN then cta a else .app (.app (.const n ls) a) b
  | .app (.const n ls) a =>
    if n == outParamN || n == semiOutParamN then cta a else .app (.const n ls) a
  | e => e

/-- `mk_rec_name`: `I.rec`. -/
def recName (I : Name) : Name := I ++ ["rec"]

/-- `mk_local_decl` / `mk_local_decl_for`: a fresh free variable whose type is the given one
with its annotations consumed. -/
def mkLocal (s : St) (t : Expr) : Nat × St :=
  (s.next, ⟨⟨s.next, cta t, none⟩ :: s.lctx, s.next + 1⟩)

/-- `mk_pi(fvars, e)` and `mk_lambda(fvars, e)` in the current local context. -/
def mkPi (s : St) (xs : List Nat) (e : Expr) : Expr := mkBinding false false s.lctx xs e

def mkLam (s : St) (xs : List Nat) (e : Expr) : Expr := mkBinding true false s.lctx xs e

/-- `instantiate(binding_body(t), x)` for a free variable `x`. -/
def open1 (b : Expr) (x : Nat) : Expr := instantiate b 0 [.fvar x]

/-- Pointwise `expr ==` on two argument lists of equal length. -/
def eqList : List Expr → List Expr → Bool
  | [], [] => true
  | a :: as, b :: bs => eqE a b && eqList as bs
  | _, _ => false

/-! ## The fixed fields of `add_inductive_fn` -/

/-- `m_levels`, `m_nparams`, `m_params`, and the names and `m_nindices` of the types. -/
structure Fixed where
  lvls : List Level
  np : Nat
  params : List Nat
  inds : List (Name × Nat)

/-- `is_ind_occ` on a constant name. -/
def isIndName (K : Fixed) (n : Name) : Bool := K.inds.any (fun p => p.1 == n)

/-- `has_ind_occ`. -/
def hasIndOcc (K : Fixed) (e : Expr) : Bool := anyConst (isIndName K) e

/-- `is_valid_ind_app(t, i)` for the type named `I` with `ni` indices. -/
def validAt (K : Fixed) (t : Expr) (I : Name) (ni : Nat) : Bool :=
  eqE (getAppFn t) (.const I K.lvls) && (getAppArgs t).length == K.np + ni &&
    eqList ((getAppArgs t).take K.np) (fvars K.params) &&
    ((getAppArgs t).drop K.np).all (fun a => !hasIndOcc K a)

/-- The loop of `is_valid_ind_app(t)`: the first type `t` is a valid application of. -/
def findValid (K : Fixed) (t : Expr) : List (Name × Nat) → Nat → Option Nat
  | [], _ => none
  | (I, ni) :: rest, i => if validAt K t I ni then some i else findValid K t rest (i + 1)

/-- `get_I_indices`: the type's position and the arguments after the parameters. -/
def getIIndices (K : Fixed) (t : Expr) : Option (Nat × List Expr) :=
  match findValid K t K.inds 0 with
  | some i => some (i, (getAppArgs t).drop K.np)
  | none => none

/-! ## The telescope walks -/

/-- The loop of `is_rec_argument`, on a term already in `whnf`. -/
def recArgLoop (C : Cfg) (K : Fixed) : Nat → St → Expr → Option (Option Nat × St)
  | f, s, .pi d b =>
    match f with
    | 0 => none
    | f + 1 =>
      let (x, s1) := mkLocal s d
      recArgLoop C K f s1 (C.whnf s1.lctx (open1 b x))
  | _, s, t => some (findValid K t K.inds 0, s)

/-- `is_rec_argument(t)`. -/
def isRecArg (C : Cfg) (K : Fixed) (s : St) (t : Expr) : Option (Option Nat × St) :=
  recArgLoop C K C.fuel s (C.whnf s.lctx t)

/-- The parameter loop of `check_inductive_types` on the first type: it creates `m_params`. -/
def paramWalk (C : Cfg) (np : Nat) : Nat → Nat → St → Expr → List Nat → Option (List Nat × St)
  | f, i, s, .pi d b, ps =>
    if i < np then
      match f with
      | 0 => none
      | f + 1 =>
        let (p, s1) := mkLocal s d
        paramWalk C np f (i + 1) s1 (C.whnf s1.lctx (open1 b p)) (ps ++ [p])
    else some (ps, s)
  | _, i, s, _, ps => if i < np then none else some (ps, s)

/-- The first loop of `mk_rec_infos` on one type (whnf at every step): the index variables and
what is left. -/
def typeWalk (C : Cfg) (K : Fixed) : Nat → Nat → St → Expr → List Nat → Option ((List Nat × Expr) × St)
  | f, i, s, .pi d b, is =>
    match f with
    | 0 => none
    | f + 1 =>
      if i < K.np then typeWalk C K f (i + 1) s (C.whnf s.lctx (open1 b (nth 0 K.params i))) is
      else
        let (x, s1) := mkLocal s d
        typeWalk C K f (i + 1) s1 (C.whnf s1.lctx (open1 b x)) (is ++ [x])
  | _, _, s, t, is => some ((is, t), s)

/-- The constructor loop of `mk_rec_infos` and `mk_rec_rules` (no whnf): `b_u`, `u` and the
constructor's result. -/
def ctorWalk (C : Cfg) (K : Fixed) :
    Nat → Nat → St → Expr → List Nat → List Nat → Option ((List Nat × List Nat × Expr) × St)
  | f, i, s, .pi d b, bu, u =>
    match f with
    | 0 => none
    | f + 1 =>
      if i < K.np then ctorWalk C K f (i + 1) s (open1 b (nth 0 K.params i)) bu u
      else
        let (l, s1) := mkLocal s d
        match isRecArg C K s1 d with
        | none => none
        | some (r, s2) =>
          ctorWalk C K f (i + 1) s2 (open1 b l) (bu ++ [l]) (match r with | some _ => u ++ [l] | none => u)
  | _, _, s, t, bu, u => some ((bu, u, t), s)

/-- The loop over `u_i_ty` (whnf at every step): the variables `xs` and what is left. -/
def ihWalk (C : Cfg) : Nat → St → Expr → List Nat → Option ((List Nat × Expr) × St)
  | f, s, .pi d b, xs =>
    match f with
    | 0 => none
    | f + 1 =>
      let (x, s1) := mkLocal s d
      ihWalk C f s1 (C.whnf s1.lctx (open1 b x)) (xs ++ [x])
  | _, s, t, xs => some ((xs, t), s)

/-- `infer_type(u_i)` on a free variable: `infer_fvar`, its type in the local context. -/
def inferFVar (Γ : LCtx) (x : Nat) : Option Expr :=
  match find Γ x with
  | some d => some d.type
  | none => none

/-- The common head of the inductive-hypothesis loops: `u_i_ty := whnf(infer_type(u_i))`, its
telescope `xs`, and `get_I_indices` of what is left. -/
def ihHead (C : Cfg) (K : Fixed) (s : St) (ui : Nat) : Option ((List Nat × Nat × List Expr) × St) :=
  match inferFVar s.lctx ui with
  | none => none
  | some ty =>
    match ihWalk C C.fuel s (C.whnf s.lctx ty) [] with
    | none => none
    | some ((xs, t), s1) =>
      match getIIndices K t with
      | none => none
      | some (k, idx) => some ((xs, k, idx), s1)

/-! ## `mk_rec_infos` -/

/-- The variables of `rec_info` other than the minor premises: the motive, the indices, the major premise. -/
structure Info where
  C : Nat
  indices : List Nat
  major : Nat

/-- The universe parameter `init_elim_level` picks: the first of `u`, `u_1`, `u_2`, … not among
the declaration's. -/
def elimNameLoop (cand : Nat → Nat) (lps : List Nat) : Nat → Nat → Nat
  | 0, i => cand i
  | f + 1, i => if lps.contains (cand i) then elimNameLoop cand lps f (i + 1) else cand i

def elimName (cand : Nat → Nat) (lps : List Nat) : Nat := elimNameLoop cand lps (lps.length + 1) 0

/-- `m_elim_level`. -/
def elimLevel (C : Cfg) (lps : List Nat) : Level :=
  match C.variant with
  | .motiveIgnoresGate => .param (elimName C.cand lps)
  | _ => if C.elimZero then .zero else .param (elimName C.cand lps)

/-- `get_rec_lparams()`: the elimination parameter first, when there is one. -/
def recLParams (elim : Level) (lps : List Nat) : List Nat :=
  match elim with
  | .param u => u :: lps
  | _ => lps

/-- `get_rec_levels()`. -/
def recLevels (elim : Level) (lps : List Nat) : List Level := (recLParams elim lps).map Level.param

/-- The first loop of `mk_rec_infos`, on one type: indices, major premise `t`, motive `C`. -/
def mkInfo (C : Cfg) (K : Fixed) (elim : Level) (it : IndType) (s : St) : Option (Info × St) :=
  match typeWalk C K C.fuel 0 s (C.whnf s.lctx it.type) [] with
  | none => none
  | some ((is, _), s1) =>
    let (t, s2) := mkLocal s1 (mkAppN (mkAppN (.const it.name K.lvls) (fvars K.params)) (fvars is))
    let cty := mkPi s2 is (mkPi s2 [t] (.sort elim))
    let (c, s3) := mkLocal s2 cty
    some (⟨c, is, t⟩, s3)

def mkInfos (C : Cfg) (K : Fixed) (elim : Level) : List IndType → St → Option (List Info × St)
  | [], s => some ([], s)
  | it :: its, s =>
    match mkInfo C K elim it s with
    | none => none
    | some (i, s1) =>
      match mkInfos C K elim its s1 with
      | none => none
      | some (is, s2) => some (i :: is, s2)

/-- The `v` loop of `mk_rec_infos`: one inductive hypothesis variable per recursive field. -/
def mkIHs (C : Cfg) (K : Fixed) (Cs : List Nat) : St → List Nat → Option (List Nat × St)
  | s, [] => some ([], s)
  | s, ui :: us =>
    match ihHead C K s ui with
    | none => none
    | some ((xs, k, idx), s1) =>
      let capp := Expr.app (mkAppN (.fvar (nth 0 Cs k)) idx) (mkAppN (.fvar ui) (fvars xs))
      let (v, s2) := mkLocal s1 (mkPi s1 xs capp)
      match mkIHs C K Cs s2 us with
      | none => none
      | some (vs, s3) => some (v :: vs, s3)

/-- The minor premise of one constructor (the second loop of `mk_rec_infos`). -/
def mkMinor (C : Cfg) (K : Fixed) (Cs : List Nat) (s : St) (c : Name × Expr) : Option (Nat × St) :=
  match ctorWalk C K C.fuel 0 s c.2 [] [] with
  | none => none
  | some ((bu, u, t), s1) =>
    match getIIndices K t with
    | none => none
    | some (k, idx) =>
      let capp := Expr.app (mkAppN (.fvar (nth 0 Cs k)) idx)
        (mkAppN (mkAppN (.const c.1 K.lvls) (fvars K.params)) (fvars bu))
      match (match C.variant with | .noIH => some ([], s1) | _ => mkIHs C K Cs s1 u) with
      | none => none
      | some (v, s2) => some (mkLocal s2 (mkPi s2 bu (mkPi s2 v capp)))

def mkMinors (C : Cfg) (K : Fixed) (Cs : List Nat) : St → List (Name × Expr) → Option (List Nat × St)
  | s, [] => some ([], s)
  | s, c :: cs =>
    match mkMinor C K Cs s c with
    | none => none
    | some (m, s1) =>
      match mkMinors C K Cs s1 cs with
      | none => none
      | some (ms, s2) => some (m :: ms, s2)

/-- The minor premises of every type, in order (`m_minors` of each `rec_info`). -/
def mkMinorsAll (C : Cfg) (K : Fixed) (Cs : List Nat) : St → List IndType → Option (List (List Nat) × St)
  | s, [] => some ([], s)
  | s, it :: its =>
    match mkMinors C K Cs s it.ctors with
    | none => none
    | some (ms, s1) =>
      match mkMinorsAll C K Cs s1 its with
      | none => none
      | some (mss, s2) =>
        some ((match C.variant with | .reverseMinors => ms.reverse | _ => ms) :: mss, s2)

/-! ## `mk_rec_rules` and `declare_recursors` -/

/-- One `v` of `mk_rec_rules`: `fun xs => I_k.rec params Cs minors indices (u_i xs)`. -/
def mkRecArg (C : Cfg) (K : Fixed) (names : List Name) (rlvls : List Level) (Cs ms : List Nat)
    (s : St) (ui : Nat) : Option (Expr × St) :=
  match ihHead C K s ui with
  | none => none
  | some ((xs, k, idx), s1) =>
    let app := mkAppN (.const (recName (nth [] names k)) rlvls)
      (fvars K.params ++ fvars Cs ++ fvars ms ++ idx ++ [mkAppN (.fvar ui) (fvars xs)])
    some (mkLam s1 xs app, s1)

def mkRecArgs (C : Cfg) (K : Fixed) (names : List Name) (rlvls : List Level) (Cs ms : List Nat) :
    St → List Nat → Option (List Expr × St)
  | s, [] => some ([], s)
  | s, ui :: us =>
    match mkRecArg C K names rlvls Cs ms s ui with
    | none => none
    | some (v, s1) =>
      match mkRecArgs C K names rlvls Cs ms s1 us with
      | none => none
      | some (vs, s2) => some (v :: vs, s2)

/-- The rule of one constructor: `fun params Cs minors b_u => minor b_u v`. -/
def mkRule (C : Cfg) (K : Fixed) (names : List Name) (rlvls : List Level) (Cs ms : List Nat)
    (mi : Nat) (s : St) (c : Name × Expr) : Option (RecRule × St) :=
  match ctorWalk C K C.fuel 0 s c.2 [] [] with
  | none => none
  | some ((bu, u, _), s1) =>
    match (match C.variant with | .noIH => some ([], s1) | _ => mkRecArgs C K names rlvls Cs ms s1 u) with
    | none => none
    | some (v, s2) =>
      let e := mkAppN (.fvar (nth 0 ms mi)) (fvars bu ++ v)
      some (⟨c.1, bu.length, mkLam s2 K.params (mkLam s2 Cs (mkLam s2 ms (mkLam s2 bu e)))⟩, s2)

/-- `mk_rec_rules(d_idx, Cs, minors, minor_idx)`: `minor_idx` advances by one per constructor. -/
def mkRules (C : Cfg) (K : Fixed) (names : List Name) (rlvls : List Level) (Cs ms : List Nat) :
    Nat → St → List (Name × Expr) → Option (List RecRule × St)
  | _, s, [] => some ([], s)
  | mi, s, c :: cs =>
    match mkRule C K names rlvls Cs ms mi s c with
    | none => none
    | some (r, s1) =>
      match mkRules C K names rlvls Cs ms (mi + 1) s1 cs with
      | none => none
      | some (rs, s2) => some (r :: rs, s2)

/-- The loop of `declare_recursors` (inductive.cpp 795-819). -/
def declRecs (C : Cfg) (K : Fixed) (D : IndDecl) (rlps : List Nat) (rlvls : List Level)
    (Cs ms : List Nat) : Nat → St → List (IndType × Info) → Option (List RecInfo × St)
  | _, s, [] => some ([], s)
  | mi, s, (it, info) :: rest =>
    let capp := Expr.app (mkAppN (.fvar info.C) (fvars info.indices)) (.fvar info.major)
    let ty := mkPi s K.params (mkPi s Cs (mkPi s ms (mkPi s info.indices (mkPi s [info.major] capp))))
    match mkRules C K (D.types.map (·.name)) rlvls Cs ms mi s it.ctors with
    | none => none
    | some (rules, s1) =>
      let r : RecInfo := ⟨recName it.name, rlps, ty, D.types.map (·.name), D.nparams,
        info.indices.length, Cs.length, ms.length, rules, C.kTarget, D.isUnsafe⟩
      match declRecs C K D rlps rlvls Cs ms (mi + it.ctors.length) s1 rest with
      | none => none
      | some (rs, s2) => some (r :: rs, s2)

/-- The recursor construction of `add_inductive_fn`: `m_params` from the first type
(`check_inductive_types`), `init_elim_level`, `mk_rec_infos`, `declare_recursors` (with
`mk_rec_rules`), from a local context and name generator `s`. -/
def build (C : Cfg) (D : IndDecl) (s : St) : Option (List RecInfo) :=
  let lvls := D.lparams.map Level.param
  let elim := elimLevel C D.lparams
  let rlps := recLParams elim D.lparams
  let rlvls := recLevels elim D.lparams
  let first := match D.types with | it :: _ => it.type | [] => .sort .zero
  match paramWalk C D.nparams C.fuel 0 s (C.whnf s.lctx first) [] with
  | none => none
  | some (ps, s1) =>
    let K0 : Fixed := ⟨lvls, D.nparams, ps, []⟩
    match mkInfos C K0 elim D.types s1 with
    | none => none
    | some (infos, s2) =>
      let K : Fixed := ⟨lvls, D.nparams, ps, D.types.zip infos |>.map (fun p => (p.1.name, p.2.indices.length))⟩
      let Cs := infos.map (·.C)
      match mkMinorsAll C K Cs s2 D.types with
      | none => none
      | some (mss, s3) =>
        let ms := mss.flatten
        match declRecs C K D rlps rlvls Cs ms 0 s3 (D.types.zip infos) with
        | none => none
        | some (rs, _) => some rs

/-! ## The declarative specification

A declaration in telescope form: parameter types `A₀ … A_{np-1}` (each over the earlier ones), and
for each type its index telescope (over the parameters and earlier indices), its sort, and its
constructors, each with a field telescope (over the parameters and earlier fields) and the index
arguments of its result (over the parameters and all fields). `encode` writes it as the kernel's
`inductive_decl`. The recursor is then the textbook dependent eliminator, written out in de Bruijn
form with explicit shifts (`sh s d`: bound variables at or above `s` move up by `d`). -/

structure CtorD where
  name : Name
  fields : List Expr
  res : List Expr

structure TypeD where
  name : Name
  idx : List Expr
  level : Level
  ctors : List CtorD

structure DeclD where
  lparams : List Nat
  params : List Expr
  types : List TypeD
  isUnsafe : Bool

/-- Pis with the given binder types around a body. -/
def pis : List Expr → Expr → Expr
  | [], b => b
  | t :: ts, b => .pi t (pis ts b)

/-- References to a block of `a` binders with `k` binders inside it: `#(k+a-1), …, #k`, the
outermost first. -/
def bvars (k : Nat) : Nat → List Expr
  | 0 => []
  | a + 1 => .bvar (k + a) :: bvars k a

/-- Shift: bound variables at or above `s` move up by `d` (`d` binders inserted at depth `s`). -/
def sh (s d : Nat) (e : Expr) : Expr := rename (liftRen s d) e

/-- A telescope transformed elementwise, the element at position `q` by `g q`. -/
def mapFrom (g : Nat → Expr → Expr) : Nat → List Expr → List Expr
  | _, [] => []
  | q, e :: es => g q e :: mapFrom g (q + 1) es

/-- Skip the pis at the head. -/
def stripPis : Expr → List Expr × Expr
  | .pi d b => ((d :: (stripPis b).1), (stripPis b).2)
  | e => ([], e)

/-- The constructors of all types, in order, with the position of their type. -/
def allCtors : Nat → List TypeD → List (Nat × CtorD)
  | _, [] => []
  | j, T :: Ts => T.ctors.map (fun c => (j, c)) ++ allCtors (j + 1) Ts

namespace DeclD

def lvls (D : DeclD) : List Level := D.lparams.map Level.param

def np (D : DeclD) : Nat := D.params.length

def names (D : DeclD) : List Name := D.types.map (·.name)

def inds (D : DeclD) : List (Name × Nat) := D.types.map (fun T => (T.name, T.idx.length))

def ctors (D : DeclD) : List (Nat × CtorD) := allCtors 0 D.types

/-- The type's type: `Π params indices, Sort level`. -/
def indType (D : DeclD) (T : TypeD) : Expr := pis (D.params ++ T.idx) (.sort T.level)

/-- A constructor's type: `Π params fields, I params res`. -/
def ctorType (D : DeclD) (T : TypeD) (c : CtorD) : Expr :=
  pis (D.params ++ c.fields) (mkAppN (.const T.name D.lvls) (bvars c.fields.length D.np ++ c.res))

/-- The kernel's `inductive_decl`. -/
def encode (D : DeclD) : IndDecl :=
  ⟨D.lparams, D.np, D.types.map (fun T => ⟨T.name, D.indType T,
    T.ctors.map (fun c => (c.name, D.ctorType T c))⟩), D.isUnsafe⟩

/-- `t`, under `k` binders after the parameters, is `I_i params is` with `is` free of the
block's types: the first such `i` and `is`. -/
def validD (D : DeclD) (k : Nat) (t : Expr) : List (Name × Nat) → Nat → Option (Nat × List Expr)
  | [], _ => none
  | (I, ni) :: rest, i =>
    if eqE (getAppFn t) (.const I D.lvls) && (getAppArgs t).length == D.np + ni &&
        eqList ((getAppArgs t).take D.np) (bvars k D.np) &&
        ((getAppArgs t).drop D.np).all (fun a => !anyConst (fun n => D.names.any (· == n)) a)
    then some (i, (getAppArgs t).drop D.np) else validD D k t rest (i + 1)

/-- A recursive field at position `f`: its type is `Π ys, I_k params is`. -/
def recShape (D : DeclD) (f : Nat) (B : Expr) : Option (List Expr × Nat × List Expr) :=
  match validD D (f + (stripPis B).1.length) (stripPis B).2 D.inds 0 with
  | some (k, is) => some ((stripPis B).1, k, is)
  | none => none

/-- The recursive fields: position, telescope, type, index arguments. -/
def recFields (D : DeclD) : Nat → List Expr → List (Nat × List Expr × Nat × List Expr)
  | _, [] => []
  | f, B :: Bs =>
    match recShape D f B with
    | some (ys, k, is) => (f, ys, k, is) :: recFields D (f + 1) Bs
    | none => recFields D (f + 1) Bs

/-- The motive of a type, over the parameters: `Π (is : indices) (t : I params is), Sort elim`. -/
def motiveTy (D : DeclD) (elim : Level) (T : TypeD) : Expr :=
  pis (T.idx.map cta)
    (.pi (mkAppN (.const T.name D.lvls) (bvars T.idx.length D.np ++ bvars 0 T.idx.length)) (.sort elim))

/-- The motives, each moved past the earlier ones (a motive does not depend on them). -/
def motives (D : DeclD) (elim : Level) : Nat → List TypeD → List Expr
  | _, [] => []
  | j, T :: Ts => sh 0 j (D.motiveTy elim T) :: motives D elim (j + 1) Ts

/-- The inductive hypothesis of a recursive field `(f, ys, k, is)` of a constructor with `nf`
fields, over the parameters, `n` motives and the fields: `Π ys, motive_k is (u ys)`, where `ys`
and `is` are moved past the motives and past the fields after `u`. -/
def ihTy (n nf : Nat) (h : Nat × List Expr × Nat × List Expr) : Expr :=
  let tr (q : Nat) (e : Expr) : Expr := sh q (nf - h.1) (sh (h.1 + q) n e)
  pis (mapFrom tr 0 (h.2.1.map cta))
    (.app (mkAppN (.bvar (nf + h.2.1.length + (n - 1 - h.2.2.1))) (h.2.2.2.map (tr h.2.1.length)))
      (mkAppN (.bvar (h.2.1.length + (nf - 1 - h.1))) (bvars 0 h.2.1.length)))

/-- The hypotheses, each moved past the earlier ones. -/
def ihTys (n nf : Nat) : Nat → List (Nat × List Expr × Nat × List Expr) → List Expr
  | _, [] => []
  | r, h :: hs => sh 0 r (ihTy n nf h) :: ihTys n nf (r + 1) hs

/-- The minor premise of constructor `c` of type `j`, over the parameters and `n` motives:
`Π fields ihs, motive_j res (c params fields)`. -/
def minorTy (D : DeclD) (n j : Nat) (c : CtorD) : Expr :=
  let nf := c.fields.length
  let R := D.recFields 0 c.fields
  pis (mapFrom (fun q e => sh q n e) 0 (c.fields.map cta) ++ ihTys n nf 0 R)
    (.app (mkAppN (.bvar (nf + R.length + (n - 1 - j)))
        (c.res.map (fun e => sh 0 R.length (sh nf n e))))
      (mkAppN (.const c.name D.lvls) (bvars (n + nf + R.length) D.np ++ bvars R.length nf)))

/-- The minor premises of all constructors, in order, each moved past the earlier ones. -/
def minors (D : DeclD) (n : Nat) : Nat → List (Nat × CtorD) → List Expr
  | _, [] => []
  | m, (j, c) :: rest => sh 0 m (D.minorTy n j c) :: minors D n (m + 1) rest

/-- The binders every recursor and every rule starts with: parameters, motives, minor premises. -/
def header (D : DeclD) (elim : Level) : List Expr :=
  D.params.map cta ++ D.motives elim 0 D.types ++ D.minors D.types.length 0 D.ctors

/-- The recursor of type `d`: `Π params motives minors (is : indices) (t : I_d params is),
motive_d is t`. -/
def recTy (D : DeclD) (elim : Level) (d : Nat) (T : TypeD) : Expr :=
  pis (D.header elim ++ mapFrom (fun q e => sh q (D.types.length + D.ctors.length) e) 0 (T.idx.map cta) ++
      [mkAppN (.const T.name D.lvls)
        (bvars (D.types.length + D.ctors.length + T.idx.length) D.np ++ bvars 0 T.idx.length)])
    (.app (mkAppN (.bvar (D.ctors.length + T.idx.length + 1 + (D.types.length - 1 - d)))
      (bvars 1 T.idx.length)) (.bvar 0))

/-- The recursive call for a recursive field `(f, ys, k, is)`, over the header (`n` motives, `M`
minor premises) and `nf` fields: `fun ys => I_k.rec params motives minors is (u ys)`. -/
def ihVal (D : DeclD) (rlvls : List Level) (n M nf : Nat) (h : Nat × List Expr × Nat × List Expr) : Expr :=
  let tr (q : Nat) (e : Expr) : Expr := sh q (nf - h.1) (sh (h.1 + q) (n + M) e)
  lams (mapFrom tr 0 (h.2.1.map cta))
    (mkAppN (.const (recName (nth [] D.names h.2.2.1)) rlvls)
      (bvars (n + M + nf + h.2.1.length) D.np ++ bvars (M + nf + h.2.1.length) n ++
        bvars (nf + h.2.1.length) M ++ h.2.2.2.map (tr h.2.1.length) ++
        [mkAppN (.bvar (h.2.1.length + (nf - 1 - h.1))) (bvars 0 h.2.1.length)]))

/-- The rule of constructor `c`, the `m`-th overall:
`fun params motives minors fields => minor_m fields ihs`. -/
def ruleRhs (D : DeclD) (elim : Level) (rlvls : List Level) (m : Nat) (c : CtorD) : Expr :=
  lams (D.header elim ++
      mapFrom (fun q e => sh q (D.types.length + D.ctors.length) e) 0 (c.fields.map cta))
    (mkAppN (.bvar (c.fields.length + (D.ctors.length - 1 - m)))
      (bvars 0 c.fields.length ++
        (D.recFields 0 c.fields).map (D.ihVal rlvls D.types.length D.ctors.length c.fields.length)))

def rules (D : DeclD) (elim : Level) (rlvls : List Level) : Nat → List CtorD → List RecRule
  | _, [] => []
  | m, c :: cs => ⟨c.name, c.fields.length, D.ruleRhs elim rlvls m c⟩ :: rules D elim rlvls (m + 1) cs

def recs (D : DeclD) (elim : Level) (rlps : List Nat) (k : Bool) : Nat → Nat → List TypeD → List RecInfo
  | _, _, [] => []
  | d, o, T :: Ts =>
    ⟨recName T.name, rlps, D.recTy elim d T, D.names, D.np, T.idx.length, D.types.length,
      D.ctors.length, D.rules elim (rlps.map Level.param) o T.ctors, k, D.isUnsafe⟩ ::
      recs D elim rlps k (d + 1) (o + T.ctors.length) Ts

end DeclD

/-- The elimination level the specification uses: zero when the gate says Prop only, else the
fresh parameter. -/
def specElim (C : Cfg) (lps : List Nat) : Level :=
  if C.elimZero then .zero else .param (elimName C.cand lps)

/-- The recursors the specification prescribes. -/
def spec (C : Cfg) (D : DeclD) : List RecInfo :=
  D.recs (specElim C D.lparams) (recLParams (specElim C D.lparams) D.lparams) C.kTarget 0 0 D.types

end Formalization.Kernel.RecBuild

namespace Formalization.Kernel.RecBuild

open Formalization.Kernel.Level (Level)
open Formalization.Kernel.Expr (Expr Name)
open Formalization.Kernel.Expr.Expr (getAppFn getAppArgs mkAppN anyConst anyFVar)
open Formalization.Kernel.DeBruijn (instantiate instantiateRev abstract fvars nth rename liftRen lams subst up
  upN scons instSubst range hasFVar)
open Formalization.Kernel.Infer (Decl LCtx find mkBinding mkBindingLoop)
open Formalization.Kernel.Whnf (eqE)

/-! ## Opening with free variables -/

/-- `σ ctx`: the substitution `instantiate_rev(·, ctx)` performs: bound variable `j` becomes the
`j`-th free variable of `ctx` from the end, the ones beyond drop by `|ctx|`. -/
def sig (ctx : List Nat) : Nat → Expr := scons (fvars ctx).reverse .bvar

/-- A term opened over the free variables `ctx` (`instantiate_rev(e, ctx)`). -/
def op (ctx : List Nat) (e : Expr) : Expr := instantiateRev e (fvars ctx)

/-! ### References -/

/-! ### Shifts -/

/-- Opening a term shifted past a block `B` over a context that has `B` there is opening the
term over the context without `B`. -/
theorem op_sh (A B Cc : List Nat) (e : Expr) {s d : Nat} (hs : s = Cc.length) (hd : d = B.length) :
    op (A ++ B ++ Cc) (sh s d e) = op (A ++ Cc) e := by
  sorry

/-! ### Annotations -/

/-- A substitution whose values are variables. -/
def VarSubst (σ : Nat → Expr) : Prop := ∀ i, (∃ j, σ i = .bvar j) ∨ ∃ x, σ i = .fvar x

theorem cta_op (ctx : List Nat) (e : Expr) : cta (op ctx e) = op ctx (cta e) := by
  sorry

/-! ### Free variables and ranges -/

/-- A well-scoped term without free variables: at most `R` loose bound variables. -/
def Good (R : Nat) (e : Expr) : Prop := range e ≤ R ∧ hasFVar e = false

/-! ### Closing a telescope (`local_ctx::mk_binding`) -/

/-- A Pi or a lambda. -/
def bnd (isLam : Bool) (t r : Expr) : Expr := if isLam then .lam t r else .pi t r

def binds (isLam : Bool) : List Expr → Expr → Expr
  | [], b => b
  | t :: ts, b => bnd isLam t (binds isLam ts b)

/-- `x` is declared, below the name generator, with type `T` and no value. -/
def Has (s : St) (x : Nat) (T : Expr) : Prop := x < s.next ∧ find s.lctx x = some ⟨x, T, none⟩

/-- Nested telescope declarations: `x` has type `U` opened over `ctx`, the next over `ctx ++ [x]`. -/
def Tel (s : St) : List Nat → List Nat → List Expr → Prop
  | _, [], [] => True
  | ctx, x :: xs, U :: Us => Has s x (op ctx U) ∧ Tel s (ctx ++ [x]) xs Us
  | _, _, _ => False

def GoodTel : Nat → List Expr → Prop
  | _, [] => True
  | R, U :: Us => Good R U ∧ GoodTel (R + 1) Us

/-- `mk_binding` over a telescope of declarations opened over `ctx ++ xs` gives the telescope
opened over `ctx`. -/
theorem close (isLam : Bool) (s : St) (ctx xs : List Nat) (Us : List Expr) (b : Expr)
    (ht : Tel s ctx xs Us) (hnd : xs.Nodup) (hdis : ∀ x ∈ xs, x ∉ ctx)
    (hU : GoodTel ctx.length Us) (hb : Good (ctx.length + xs.length) b) :
    mkBinding isLam false s.lctx xs (op (ctx ++ xs) b) = op ctx (binds isLam Us b) := by
  sorry

/-! ## The state: the local context only grows, the name generator only advances -/

/-- `s'` extends `s`: the generator has not gone back and the old names answer as before. -/
def Ext (s s' : St) : Prop := s.next ≤ s'.next ∧ ∀ x, x < s.next → find s'.lctx x = find s.lctx x

/-- Fresh names: increasing, between `lo` and `hi`. -/
def Fr (lo hi : Nat) (xs : List Nat) : Prop := xs.Pairwise (· < ·) ∧ ∀ x ∈ xs, lo ≤ x ∧ x < hi

/-! ## The telescope walks, when `whnf` returns its argument -/

/-- Not a Pi at the top. -/
def NotPi (e : Expr) : Prop := ∀ t b, e ≠ .pi t b

/-! ## `is_valid_ind_app` on an opened term -/

/-- What the recursor construction's fixed fields say about a declaration in telescope form. -/
structure Rel (K : Fixed) (D : DeclD) : Prop where
  lvls : K.lvls = D.lvls
  np : K.np = D.np
  plen : K.params.length = D.np
  inds : K.inds = D.inds

theorem findValid_op {K : Fixed} {D : DeclD} (hK : Rel K D) (rest : List Nat)
    (hnd : (K.params ++ rest).Nodup) (t : Expr) (ht : hasFVar t = false) :
    ∀ (inds : List (Name × Nat)) (i : Nat),
      findValid K (op (K.params ++ rest) t) inds i = (D.validD rest.length t inds i).map Prod.fst := by
  sorry

theorem getIIndices_op {K : Fixed} {D : DeclD} (hK : Rel K D) (rest : List Nat)
    (hnd : (K.params ++ rest).Nodup) (t : Expr) (ht : hasFVar t = false) :
    getIIndices K (op (K.params ++ rest) t) =
      (D.validD rest.length t D.inds 0).map (fun r => (r.1, r.2.map (op (K.params ++ rest)))) := by
  sorry

/-! ## The walks over the declaration's telescopes -/

/-- `is_rec_argument` on an opened field type: its answer is the specification's `recShape`. -/
theorem isRecArg_spec (C : Cfg) (hW : ∀ Γ e, C.whnf Γ e = e) {K : Fixed} {D : DeclD} (hK : Rel K D)
    (bu : List Nat) (B : Expr) (hB : hasFVar B = false) (hfuel : (stripPis B).1.length ≤ C.fuel)
    (s : St) (hnd : (K.params ++ bu).Nodup) (hlt : ∀ y ∈ K.params ++ bu, y < s.next) :
    ∃ s', isRecArg C K s (op (K.params ++ bu) B) =
      some ((D.recShape bu.length B).map (fun h => h.2.1), s') ∧ Ext s s' := by
  sorry

/-! ## Scoping of the specification's pieces -/

/-- The annotation names. -/
def annotNames : List Name := [optParamN, autoParamN, outParamN, semiOutParamN]

/-! ## Moving telescope declarations to another context -/

/-! ## Well-formed declarations -/

/-- What the main theorem assumes of a declaration in telescope form: at least one type, distinct
type names that are not annotation names, every piece well scoped and without free variables, each
constructor's result indices as many as its type's indices and free of the block's types, and fuel
for every telescope. -/
structure WF (C : Cfg) (D : DeclD) : Prop where
  ne : D.types ≠ []
  names : D.names.Nodup
  annot : ∀ T ∈ D.types, T.name ∉ annotNames
  params : GoodTel 0 D.params
  idx : ∀ T ∈ D.types, GoodTel D.np T.idx
  fields : ∀ T ∈ D.types, ∀ c ∈ T.ctors, GoodTel D.np c.fields
  resLen : ∀ T ∈ D.types, ∀ c ∈ T.ctors, c.res.length = T.idx.length
  res : ∀ T ∈ D.types, ∀ c ∈ T.ctors, ∀ e ∈ c.res,
    Good (D.np + c.fields.length) e ∧ anyConst (fun n => D.names.any (· == n)) e = false
  fuelT : ∀ T ∈ D.types, D.np + T.idx.length ≤ C.fuel
  fuelC : ∀ T ∈ D.types, ∀ c ∈ T.ctors, D.np + c.fields.length ≤ C.fuel
  fuelF : ∀ T ∈ D.types, ∀ c ∈ T.ctors, ∀ B ∈ c.fields, (stripPis B).1.length ≤ C.fuel

/-! ## `mk_rec_infos`, first loop: motives -/

/-- A type of the declaration, as `encode` hands it to the kernel. -/
def encT (D : DeclD) (T : TypeD) : IndType :=
  ⟨T.name, D.indType T, T.ctors.map (fun c => (c.name, D.ctorType T c))⟩

/-- The major premise's type over the parameters and indices: `I params is`. -/
def majorD (D : DeclD) (T : TypeD) : Expr :=
  mkAppN (.const T.name D.lvls) (bvars T.idx.length D.np ++ bvars 0 T.idx.length)

/-- What `mk_rec_infos`' first loop leaves, type by type: the indices, major premise and motive of
each type, allocated in order from `lo`, below `hi`, declared with their documented types. -/
def InfosOK (D : DeclD) (elim : Level) (P : List Nat) (s : St) (hi : Nat) : Nat → List TypeD → List Info → Prop
  | lo, [], [] => lo ≤ hi
  | lo, T :: Ts, i :: is =>
    i.C = lo + T.idx.length + 1 ∧ i.major = lo + T.idx.length ∧ Fr lo (lo + T.idx.length) i.indices ∧
    i.indices.length = T.idx.length ∧ Tel s P i.indices (T.idx.map cta) ∧
    Has s i.major (op (P ++ i.indices) (majorD D T)) ∧ Has s i.C (op P (D.motiveTy elim T)) ∧
    InfosOK D elim P s hi (lo + T.idx.length + 2) Ts is
  | _, _, _ => False

/-! ## `mk_rec_infos`, second loop: inductive hypotheses and minor premises -/

/-! ## `mk_rec_rules` -/

/-! ### Scoping of the header -/

/-- The header: parameters, motives and minor premises, declared as the specification says. -/
structure HeaderOK (D : DeclD) (elim : Level) (s : St) (P Cs ms : List Nat) : Prop where
  params : Tel s [] P (D.params.map cta)
  motives : Tel s P Cs (D.motives elim 0 D.types)
  minors : Tel s (P ++ Cs) ms (D.minors D.types.length 0 D.ctors)
  plen : P.length = D.np
  clen : Cs.length = D.types.length
  mlen : ms.length = D.ctors.length
  nodup : (P ++ Cs ++ ms).Nodup

/-! ## `declare_recursors` -/

/-! ## The construction is the specification -/

/-- **Main theorem.** On a well-formed declaration in telescope form, with `whnf` returning its
argument (the declaration's telescopes are already in weak head normal form), the kernel's
recursor construction produces exactly the specification's recursors: names, universe
parameters, types, counts, rules, K and unsafe flags. -/
theorem build_encode (C : Cfg) (hW : ∀ Γ e, C.whnf Γ e = e) (hv : C.variant = .faithful) (D : DeclD) (hD : WF C D)
    (s : St) : build C D.encode s = some (spec C D) := by
  sorry

/-! ## The shape the iota rule relies on, and the gates -/

/-- The recursor's type has `nparams + nmotives + nminors + nindices + 1` binders, the last the
major premise `I_d params indices`: the major premise sits at `get_major_idx()`, as
`inductive_reduce_rec` (TB-K-RECREDUCE) reads it. -/
theorem recTy_binders (D : DeclD) (elim : Level) (d : Nat) (T : TypeD) :
    ∃ L m, (stripPis (D.recTy elim d T)).1 = L ++ [m] ∧
      L.length = D.np + D.types.length + D.ctors.length + T.idx.length ∧ getAppFn m = .const T.name D.lvls := by
  sorry

/-- Each rule's right-hand side is a lambda over exactly the header and the constructor's fields,
and records that number of fields: `inductive_reduce_rec` applies it to `nparams + nmotives +
nminors` arguments of the recursor and the last `nfields` arguments of the major premise
(TB-K-RECREDUCE, `reduceRec_eq_some_iff`), so the beta reduct is the minor premise applied to the
fields and the recursive calls. -/
theorem ruleRhs_binders (D : DeclD) (elim : Level) (rlvls : List Level) (m : Nat) (c : CtorD) :
    ∃ L b, D.ruleRhs elim rlvls m c = lams L b ∧
      L.length = D.np + D.types.length + D.ctors.length + c.fields.length ∧ ∀ t b', b ≠ .lam t b' := by
  sorry

theorem rules_shape (D : DeclD) (elim : Level) (rlvls : List Level) :
    ∀ (m : Nat) (cs : List CtorD), (D.rules elim rlvls m cs).map (fun r => (r.cnstr, r.nfields)) =
      cs.map (fun c => (c.name, c.fields.length)) := by
  sorry

/-- The motive's universe follows TB-K-INDELIM's gate: zero exactly when the gate refuses large
elimination, a fresh parameter (added first to the recursor's) otherwise. -/
theorem specElim_gate (C : Cfg) (s : Formalization.Kernel.InductiveElim.Shape)
    (hs : C.elimZero = Formalization.Kernel.InductiveElim.elimOnlyAtZero s) (lps : List Nat) :
    (specElim C lps = .zero ↔ ¬ Formalization.Kernel.InductiveElim.LargeElim s) ∧
      (Formalization.Kernel.InductiveElim.LargeElim s →
        specElim C lps = .param (elimName C.cand lps) ∧
        recLParams (specElim C lps) lps = elimName C.cand lps :: lps) := by
  sorry

/-- The K flag of every recursor is TB-K-INDELIM's `init_K_target`. -/
theorem spec_k (C : Cfg) (D : DeclD) (s : Formalization.Kernel.InductiveElim.Shape)
    (hk : C.kTarget = Formalization.Kernel.InductiveElim.kTarget s) :
    ∀ r ∈ spec C D, (r.k = true ↔ Formalization.Kernel.InductiveElim.KTarget s) := by
  sorry

/-! ## Non-degeneracy, on a concrete declaration -/

section Examples

/-- An oracle that leaves terms alone, no elimination gate, the candidates `u`, `u_1`, … as `10`,
`11`, …, enough fuel. -/
def exC : Cfg := ⟨fun _ e => e, false, false, fun i => i + 10, 20, .faithful⟩

/-- `inductive N | zero | succ (n : N)`. -/
def natD : DeclD :=
  ⟨[], [], [⟨["N"], [], .succ .zero, [⟨["N", "zero"], [], []⟩, ⟨["N", "succ"], [.const ["N"] []], []⟩]⟩], false⟩

/-- The textbook `N.rec.{u} : (motive : N → Sort u) → motive N.zero →
((n : N) → motive n → motive (N.succ n)) → (t : N) → motive t`, written by hand. -/
def natRecTy : Expr :=
  .pi (.pi (.const ["N"] []) (.sort (.param 10)))
    (.pi (.app (.bvar 0) (.const ["N", "zero"] []))
      (.pi (.pi (.const ["N"] []) (.pi (.app (.bvar 2) (.bvar 0)) (.app (.bvar 3) (.app (.const ["N", "succ"] []) (.bvar 1)))))
        (.pi (.const ["N"] []) (.app (.bvar 3) (.bvar 0)))))

/-- The textbook rule for `succ`: `fun motive zero succ n => succ n (N.rec motive zero succ n)`. -/
def natSuccRule : Expr :=
  .lam (.pi (.const ["N"] []) (.sort (.param 10)))
    (.lam (.app (.bvar 0) (.const ["N", "zero"] []))
      (.lam (.pi (.const ["N"] []) (.pi (.app (.bvar 2) (.bvar 0)) (.app (.bvar 3) (.app (.const ["N", "succ"] []) (.bvar 1)))))
        (.lam (.const ["N"] [])
          (.app (.app (.bvar 1) (.bvar 0))
            (mkAppN (.const ["N", "rec"] [.param 10]) [.bvar 3, .bvar 2, .bvar 1, .bvar 0])))))

/-- The declaration is well formed: the main theorem's hypotheses are met. -/
theorem natD_wf : WF exC natD := by
  sorry

/-- The specification gives the textbook type and rule, and so does the mirror (`build_encode`). -/
theorem natD_spec : eqList ((spec exC natD).map (·.type)) [natRecTy] = true ∧
    eqList ((spec exC natD).flatMap (fun r => r.rules.map (·.rhs))).tail [natSuccRule] = true := by
  sorry

theorem natD_build : build exC natD.encode ⟨[], 0⟩ = some (spec exC natD) := by
  sorry

/-- The three wrong constructions are refuted on `N`: without inductive hypotheses, with the motive
universe ignoring the gate (when the gate says Prop only), with the minor premises reversed. -/
theorem noIH_refuted :
    eqList (((build { exC with variant := .noIH } natD.encode ⟨[], 0⟩).getD []).map (·.type))
      (((build exC natD.encode ⟨[], 0⟩).getD []).map (·.type)) = false := by
  sorry

theorem motiveIgnoresGate_refuted :
    eqList (((build { exC with elimZero := true, variant := .motiveIgnoresGate } natD.encode ⟨[], 0⟩).getD []).map (·.type))
      (((build { exC with elimZero := true } natD.encode ⟨[], 0⟩).getD []).map (·.type)) = false := by
  sorry

theorem reverseMinors_refuted :
    eqList (((build { exC with variant := .reverseMinors } natD.encode ⟨[], 0⟩).getD []).map (·.type))
      (((build exC natD.encode ⟨[], 0⟩).getD []).map (·.type)) = false := by
  sorry

end Examples

end Formalization.Kernel.RecBuild
