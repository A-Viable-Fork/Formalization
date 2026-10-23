/-
Differential test: the recursor-construction mirror (Formalization/Kernel/RecBuild.lean) against the
recursors the compiled kernel installs.

Declarations: generated inductive declarations sent to the kernel through `addDecl`, from a seeded
generator over universe parameters (none, `u`, `v`, both, so the elimination parameter is `u` or
`u_1`), parameters (`α : Type`, `α : Sort u`, `n : Nat`, `β : α → Type`), one to three types in a
mutual block, indices (`Nat`, `Bool`, `α`, and `i = i` on the previous `Nat` index, a dependent
index), result sorts (`Prop`, `Type`, `Sort u`, `Sort (max 1 u)`), zero to three constructors with
zero to four fields (`Nat`, `Bool`, `α`, `True`, `List Nat`, `Nat → Nat`, `optParam Nat 0`,
`Fin x` on an earlier `Nat` field, `β a`, `Type`, recursive occurrences of any type of the block
with index arguments drawn from earlier fields, reflexive ones `Nat → I`, `(y : Nat) → I (succ y)`
and `Bool → Nat → I`), and some unsafe declarations with negative occurrences. Declarations the
kernel rejects are counted and skipped.

For every accepted declaration the mirror runs on the raw declaration with the kernel's own
`whnf` as its oracle (`Kernel.whnf` in a local context rebuilt from the mirror's), with the
elimination gate and the K flag computed by TB-K-INDELIM's mirrors (`elimOnlyAtZero`, `kTarget`)
on the `Shape` read off the declaration. Each recursor it builds is compared with the kernel's
`RecursorVal`: name, universe parameters, type (up to binder names and binder information, which
the term mirror drops), `all`, the four counts, the rules (constructor, number of fields,
right-hand side), K and unsafe. The declarative specification (`spec`) is compared too, on every
declaration whose types are syntactic telescopes (all generated ones), after decoding it.

The three wrong constructions of RecBuild.lean (no inductive hypotheses, a motive universe that
ignores the elimination gate, each type's minor premises in reverse order) run on the same
declarations and must be caught.

Run: `lake env lean tests/RecBuildDiff.lean`.
-/
import Lean
import Formalization
open Lean Meta
open Formalization.Kernel.RecBuild
abbrev ME := Formalization.Kernel.Expr.Expr
abbrev ML := Formalization.Kernel.Level.Level

set_option maxHeartbeats 0
set_option Elab.async false

/-! ## Conversions -/

/-- Universe parameter names, then the candidates `u`, `u_1`, … not among them. -/
structure Tab where
  lps : Array Name

def candName (i : Nat) : Name := if i = 0 then `u else Name.mkSimple s!"u_{i}"

def mkTab (lps : List Name) : Tab :=
  ⟨(lps ++ ((List.range 12).map candName).filter (fun n => !lps.contains n)).toArray⟩

def Tab.code (t : Tab) (n : Name) : Nat := (t.lps.findIdx? (· == n)).getD 999

def lvlToM (t : Tab) : Level → ML
  | .zero => .zero
  | .succ l => .succ (lvlToM t l)
  | .max a b => .max (lvlToM t a) (lvlToM t b)
  | .imax a b => .imax (lvlToM t a) (lvlToM t b)
  | .param n => .param (t.code n)
  | .mvar _ => .param 1000

def lvlOfM (t : Tab) : ML → Level
  | .zero => .zero
  | .succ l => .succ (lvlOfM t l)
  | .max a b => .max (lvlOfM t a) (lvlOfM t b)
  | .imax a b => .imax (lvlOfM t a) (lvlOfM t b)
  | .param i => .param (t.lps[i]?.getD `unknownLevel)

def nameToM : Name → List String
  | .anonymous => []
  | .str p s => nameToM p ++ [s]
  | .num p k => nameToM p ++ ["#" ++ toString k]

def nameOfM (l : List String) : Name :=
  l.foldl (fun n s => if s.startsWith "#" then .num n ((s.drop 1).toNat!) else .str n s) .anonymous

def fvName (k : Nat) : FVarId := ⟨Name.mkNum `_rbfv k⟩

def toM (t : Tab) : Expr → ME
  | .bvar i => .bvar i
  | .fvar id => match id.name with
    | .num `_rbfv k => .fvar k
    | _ => .fvar 1000000
  | .mvar _ => .fvar 2000000
  | .sort l => .sort (lvlToM t l)
  | .const n ls => .const (nameToM n) (ls.map (lvlToM t))
  | .app f a => .app (toM t f) (toM t a)
  | .lam _ ty b _ => .lam (toM t ty) (toM t b)
  | .forallE _ ty b _ => .pi (toM t ty) (toM t b)
  | .letE _ ty v b _ => .letE (toM t ty) (toM t v) (toM t b)
  | .lit (.natVal n) => .lit n
  | .lit (.strVal s) => .const ["__strlit", s] []
  | .mdata _ e => .mdata (toM t e)
  | .proj s i e => .proj (nameToM s) i (toM t e)

def ofM (t : Tab) : ME → Expr
  | .bvar i => .bvar i
  | .fvar i => .fvar (fvName i)
  | .sort l => .sort (lvlOfM t l)
  | .const n ls => .const (nameOfM n) (ls.map (lvlOfM t))
  | .app f a => .app (ofM t f) (ofM t a)
  | .lam ty b => .lam `x (ofM t ty) (ofM t b) .default
  | .pi ty b => .forallE `x (ofM t ty) (ofM t b) .default
  | .letE ty v b => .letE `x (ofM t ty) (ofM t v) (ofM t b) false
  | .lit n => .lit (.natVal n)
  | .mdata e => .mdata {} (ofM t e)
  | .proj s i e => .proj (nameOfM s) i (ofM t e)

/-- The mirror's local context as a `LocalContext` (oldest declaration first). -/
def lctxOf (t : Tab) (Γ : Formalization.Kernel.Infer.LCtx) : LocalContext :=
  Γ.reverse.foldl (fun l d => l.mkLocalDecl (fvName d.id) (Name.mkNum `x d.id) (ofM t d.type)) {}

/-- The kernel's `whnf` as the mirror's oracle; an error leaves the term (counted separately). -/
def kernelWhnf (env : Environment) (t : Tab) (Γ : Formalization.Kernel.Infer.LCtx) (e : ME) : ME :=
  match Kernel.whnf env (lctxOf t Γ) (ofM t e) with
  | .ok r => toM t r
  | .error _ => .bvar 77777

/-! ## The generator -/

/-- Parameter kinds. -/
inductive PK | typeA | sortU | nat | famB
  deriving BEq, Inhabited

/-- Index kinds. -/
inductive IK | nat | bool | alpha | eqPrev
  deriving BEq, Inhabited

/-- Field kinds; `recur k` and the reflexive ones point at type `k` of the block. -/
inductive FK | nat | bool | alpha | prf | listNat | funNat | optNat | fin | famB | sort
  | recur (k : Nat) | reflNat (k : Nat) | reflDep (k : Nat) | refl2 (k : Nat) | neg (k : Nat)
  deriving BEq, Inhabited

/-- Result sorts. -/
inductive RS | prop | type | sortU | max1U
  deriving BEq, Inhabited

structure GenDecl where
  lps : List Name
  params : List PK
  idx : List (List IK)
  res : RS
  ctors : List (List (List FK))
  isUnsafe : Bool

/-- A deterministic generator. -/
structure Rng where
  s : Nat

def Rng.next (r : Rng) (n : Nat) : Nat × Rng :=
  let s := (r.s * 6364136223846793005 + 1442695040888963407) % 18446744073709551616
  ((s / 65536) % (if n = 0 then 1 else n), ⟨s⟩)

def pick {α : Type} [Inhabited α] (r : Rng) (xs : List α) : α × Rng :=
  let (i, r) := r.next xs.length
  (xs[i]!, r)

def genOne (seed : Nat) : GenDecl := Id.run do
  let mut r : Rng := ⟨seed * 7919 + 17⟩
  let (lpi, r1) := r.next 4; r := r1
  let lps : List Name := match lpi with | 0 => [] | 1 => [`u] | 2 => [`v] | _ => [`u, `v]
  let (np, r2) := r.next 3; r := r2
  let mut params : List PK := []
  for _ in [0:np] do
    let opts : List PK := [.typeA, .nat] ++ (if lps.isEmpty then [] else [.sortU]) ++
      (if params.contains .typeA then [.famB] else [])
    let (k, r3) := pick r opts; r := r3
    params := params ++ [k]
  let hasAlpha := params.contains .typeA || params.contains .sortU
  let (ntm, r4) := r.next 10; r := r4
  let ntypes := if ntm < 6 then 1 else if ntm < 9 then 2 else 3
  let mut idx : List (List IK) := []
  for _ in [0:ntypes] do
    let (ni, r5) := r.next 3; r := r5
    let mut is : List IK := []
    for _ in [0:ni] do
      let opts : List IK := [.nat, .nat, .bool] ++ (if hasAlpha then [.alpha] else []) ++
        (if is.getLast? == some .nat then [.eqPrev, .eqPrev] else [])
      let (k, r6) := pick r opts; r := r6
      is := is ++ [k]
    idx := idx ++ [is]
  let rsOpts : List RS := [.prop, .prop, .type, .type] ++ (if lps.contains `u then [.sortU, .max1U] else [])
  let (res, r7) := pick r rsOpts; r := r7
  let (uns, r8) := r.next 25; r := r8
  let isUnsafe := uns = 0
  let mut ctors : List (List (List FK)) := []
  for _ in [0:ntypes] do
    let (nc, r9) := r.next 4; r := r9
    let mut cs : List (List FK) := []
    for _ in [0:nc] do
      let (nf, r10) := r.next 5; r := r10
      let mut fs : List FK := []
      for _ in [0:nf] do
        let (tk, r11) := r.next ntypes; r := r11
        let opts : List FK := [.nat, .bool, .prf, .listNat, .funNat, .optNat, .fin,
            .recur tk, .recur tk, .recur tk, .reflNat tk, .reflDep tk, .refl2 tk] ++
          (if hasAlpha then [.alpha, .alpha] else []) ++
          (if params.contains .famB then [.famB] else []) ++
          (if seed % 11 = 0 then [.sort] else []) ++
          (if isUnsafe then [.neg tk, .neg tk] else [])
        let (k, r12) := pick r opts; r := r12
        fs := fs ++ [k]
      cs := cs ++ [fs]
    ctors := ctors ++ [cs]
  return ⟨lps, params, idx, res, ctors, isUnsafe⟩

/-- The level of `Sort u` for the first universe parameter (`u` or `v`), or `Type`. -/
def firstLvl (lps : List Name) : Level := match lps with | n :: _ => .param n | [] => .succ .zero

def withParams {α : Type} (lps : List Name) : List PK → Array Expr → (Array Expr → MetaM α) → MetaM α
  | [], acc, k => k acc
  | p :: ps, acc, k => do
    let ty : Expr := match p with
      | .typeA => mkSort (.succ .zero)
      | .sortU => mkSort (firstLvl lps)
      | .nat => mkConst ``Nat
      | .famB => match acc.toList.find? (fun _ => true) with
        | some a => .forallE `x a (mkSort (.succ .zero)) .default
        | none => mkConst ``Nat
    withLocalDeclD `p ty fun x => withParams lps ps (acc.push x) k

/-- The parameter that serves as `α`, if any. -/
def alphaOf (ps : List PK) (xs : Array Expr) : Option Expr :=
  ((ps.zip xs.toList).find? (fun (p, _) => p == .typeA || p == .sortU)).map (·.2)

def famOf (ps : List PK) (xs : Array Expr) : Option Expr :=
  ((ps.zip xs.toList).find? (fun (p, _) => p == .famB)).map (·.2)

/-- Index types, as a telescope over the earlier indices. -/
def withIndices {α : Type} (alpha : Option Expr) : List IK → Array Expr → (Array Expr → MetaM α) → MetaM α
  | [], acc, k => k acc
  | i :: is, acc, k => do
    let ty : Expr := match i with
      | .nat => mkConst ``Nat
      | .bool => mkConst ``Bool
      | .alpha => alpha.getD (mkConst ``Nat)
      | .eqPrev => match acc.back? with
        | some v => mkApp3 (mkConst ``Eq [.succ .zero]) (mkConst ``Nat) v v
        | none => mkConst ``Nat
    withLocalDeclD `i ty fun x => withIndices alpha is (acc.push x) k

/-- Index values for a type's index kinds, from the fields so far (`env` holds the earlier fields
with their kinds; `extra` is a bound `Nat` for the dependent reflexive field). -/
def idxVals (alpha : Option Expr) (iks : List IK) (fields : List (FK × Expr)) (extra : Option Expr) : List Expr := Id.run do
  let natFs := fields.filterMap (fun (k, x) => if k == .nat || k == .optNat then some x else none)
  let boolFs := fields.filterMap (fun (k, x) => if k == .bool then some x else none)
  let alphaFs := fields.filterMap (fun (k, x) => if k == .alpha then some x else none)
  let mut out : List Expr := []
  for (ik, q) in iks.zipIdx do
    let v : Expr := match ik with
      | .nat => match extra with
        | some y => if q % 2 = 0 then mkApp (mkConst ``Nat.succ) y else y
        | none => match natFs[q % (natFs.length + 1)]? with
          | some x => if q % 2 = 0 then mkApp (mkConst ``Nat.succ) x else x
          | none => mkConst ``Nat.zero
      | .bool => (boolFs.head?).getD (mkConst ``Bool.true)
      | .alpha => (alphaFs.getLast?).getD ((alpha.map (fun _ => mkConst ``Nat.zero)).getD (mkConst ``Nat.zero))
      | .eqPrev => match out.getLast? with
        | some v => mkApp2 (mkConst ``Eq.refl [.succ .zero]) (mkConst ``Nat) v
        | none => mkConst ``Nat.zero
    out := out ++ [v]
  return out

def idxKindsOf (g : GenDecl) (k : Nat) : List IK := (g.idx[k]?).getD []

/-- The fields of one constructor; recursive fields point at the block's types. -/
def withFields {α : Type} (g : GenDecl) (Ts : Array Expr) (ps : Array Expr) (alpha fam : Option Expr) :
    List FK → List (FK × Expr) → (List (FK × Expr) → MetaM α) → MetaM α
  | [], acc, k => k acc
  | f :: fs, acc, k => do
    let app (tk : Nat) (vals : List Expr) : Expr := mkAppN Ts[tk]! (ps ++ vals.toArray)
    let natFs := acc.filterMap (fun (k, x) => if k == .nat then some x else none)
    let alphaFs := acc.filterMap (fun (k, x) => if k == .alpha then some x else none)
    let ty : Expr ← match f with
      | .nat => pure (mkConst ``Nat)
      | .bool => pure (mkConst ``Bool)
      | .alpha => pure (alpha.getD (mkConst ``Nat))
      | .prf => pure (mkConst ``True)
      | .listNat => pure (mkApp (mkConst ``List [.zero]) (mkConst ``Nat))
      | .funNat => pure (.forallE `x (mkConst ``Nat) (mkConst ``Nat) .default)
      | .optNat => pure (mkApp2 (mkConst ``optParam [.succ .zero]) (mkConst ``Nat) (mkConst ``Nat.zero))
      | .fin => pure (mkApp (mkConst ``Fin) (natFs.getLast?.getD (mkNatLit 1)))
      | .famB => pure (match fam, alphaFs.getLast? with
        | some b, some a => mkApp b a
        | _, _ => mkConst ``Nat)
      | .sort => pure (mkSort (.succ .zero))
      | .recur tk => pure (app tk (idxVals alpha (idxKindsOf g tk) acc none))
      | .reflNat tk => pure (.forallE `y (mkConst ``Nat) (app tk (idxVals alpha (idxKindsOf g tk) acc none)) .default)
      | .reflDep tk => withLocalDeclD `y (mkConst ``Nat) fun y => do
          mkForallFVars #[y] (app tk (idxVals alpha (idxKindsOf g tk) acc (some y)))
      | .refl2 tk => pure (.forallE `b (mkConst ``Bool) (.forallE `y (mkConst ``Nat)
          (app tk (idxVals alpha (idxKindsOf g tk) acc none)) .default) .default)
      | .neg tk => pure (.forallE `x (app tk (idxVals alpha (idxKindsOf g tk) acc none)) (mkConst ``Nat) .default)
    withLocalDeclD `f ty fun x => withFields g Ts ps alpha fam fs (acc ++ [(f, x)]) k

def resSort (g : GenDecl) : Level := match g.res with
  | .prop => .zero
  | .type => .succ .zero
  | .sortU => .param `u
  | .max1U => .max (.succ .zero) (.param `u)

def genDecl (i : Nat) (g : GenDecl) : MetaM Declaration := do
  let base := Name.mkSimple s!"RBG{i}"
  let names := (List.range g.idx.length).map (fun j => base ++ Name.mkSimple s!"T{j}")
  let lvls := g.lps.map Level.param
  let Ts : Array Expr := (names.map (fun n => mkConst n lvls)).toArray
  withParams g.lps g.params #[] fun ps => do
    let alpha := alphaOf g.params ps
    let fam := famOf g.params ps
    let types ← (names.zip (g.idx.zip g.ctors)).mapM fun (n, iks, cs) => do
      let ty ← withIndices alpha iks #[] fun is => mkForallFVars (ps ++ is) (mkSort (resSort g))
      let ctors ← cs.zipIdx.mapM fun (fs, j) => do
        -- a constructor of a type with an `α` index gets an `α` field first if it has none
        let fs := if iks.contains .alpha && !fs.contains .alpha then .alpha :: fs else fs
        withFields g Ts ps alpha fam fs [] fun acc => do
          let resT := mkAppN (mkConst n lvls) (ps ++ (idxVals alpha iks acc none).toArray)
          let t ← mkForallFVars (ps ++ (acc.map (·.2)).toArray) resT
          return ({ name := n ++ Name.mkSimple s!"c{j}", type := t } : Constructor)
      return ({ name := n, type := ty, ctors } : InductiveType)
    return .inductDecl g.lps g.params.length types g.isUnsafe

/-! ## The mirror's inputs -/

def indDeclOf (t : Tab) (d : Declaration) : IndDecl :=
  match d with
  | .inductDecl lps np types uns =>
    ⟨lps.map t.code, np, types.map (fun ty => ⟨nameToM ty.name, toM t ty.type,
      ty.ctors.map (fun c => (nameToM c.name, toM t c.type))⟩), uns⟩
  | _ => ⟨[], 0, [], false⟩

/-- The `Shape` TB-K-INDELIM's gates read: the result level, the number of types, and the first
type's constructors with each field's universe and whether it occurs in the result. -/
def shapeOf (t : Tab) (d : Declaration) : MetaM Formalization.Kernel.InductiveElim.Shape := do
  let .inductDecl _ np types _ := d | return ⟨.zero, 0, []⟩
  let some ty0 := types.head? | return ⟨.zero, 0, []⟩
  let resLvl ← forallTelescope ty0.type fun _ b => do
    match ← whnf b with
    | .sort l => pure l
    | _ => pure .zero
  let ctors ← ty0.ctors.mapM fun c => forallTelescope c.type fun xs b => do
    let args := b.getAppArgs
    let fs ← (xs.toList.drop np).mapM fun x => do
      let s ← whnf (← inferType (← inferType x))
      let l := match s with | .sort l => l | _ => .zero
      return (⟨lvlToM t l, args.contains x⟩ : Formalization.Kernel.InductiveElim.Field)
    return (⟨fs⟩ : Formalization.Kernel.InductiveElim.Ctor)
  return ⟨lvlToM t resLvl, types.length, ctors⟩

/-! ## Comparison -/

def eqL : List ME → List ME → Bool
  | [], [] => true
  | a :: as, b :: bs => Formalization.Kernel.Whnf.eqE a b && eqL as bs
  | _, _ => false

def eqRule (a : Formalization.Kernel.RecReduce.RecRule) (b : Formalization.Kernel.RecReduce.RecRule) : Bool :=
  a.cnstr == b.cnstr && a.nfields == b.nfields && Formalization.Kernel.Whnf.eqE a.rhs b.rhs

def eqRules : List Formalization.Kernel.RecReduce.RecRule → List Formalization.Kernel.RecReduce.RecRule → Bool
  | [], [] => true
  | a :: as, b :: bs => eqRule a b && eqRules as bs
  | _, _ => false

/-- The kernel's recursor in the mirror's terms. -/
def recOfKernel (t : Tab) (rv : RecursorVal) : RecInfo :=
  ⟨nameToM rv.name, rv.levelParams.map t.code, toM t rv.type, rv.all.map nameToM, rv.numParams,
    rv.numIndices, rv.numMotives, rv.numMinors,
    rv.rules.map (fun r => ⟨nameToM r.ctor, r.nfields, toM t r.rhs⟩), rv.k, rv.isUnsafe⟩

/-- Which parts differ. -/
def diffs (a b : RecInfo) : List String :=
  (if a.name == b.name then [] else ["name"]) ++
  (if a.lparams == b.lparams then [] else ["lparams"]) ++
  (if Formalization.Kernel.Whnf.eqE a.type b.type then [] else ["type"]) ++
  (if a.all == b.all then [] else ["all"]) ++
  (if a.nparams == b.nparams && a.nindices == b.nindices && a.nmotives == b.nmotives &&
      a.nminors == b.nminors then [] else ["counts"]) ++
  (if eqRules a.rules b.rules then [] else ["rules"]) ++
  (if a.k == b.k then [] else ["k"]) ++
  (if a.isUnsafe == b.isUnsafe then [] else ["unsafe"])

def sameRecs (as bs : List RecInfo) : Bool :=
  as.length == bs.length && (as.zip bs).all (fun (a, b) => (diffs a b).isEmpty)

/-! ## Decoding into the declarative form -/

def stripN : Nat → ME → Option (List ME × ME)
  | 0, e => some ([], e)
  | n + 1, .pi d b => (stripN n b).map (fun (ds, r) => (d :: ds, r))
  | _ + 1, _ => none

def stripAll : ME → List ME × ME
  | .pi d b => let (ds, r) := stripAll b; (d :: ds, r)
  | e => ([], e)

/-- A raw declaration as `DeclD`, when its types and constructors are syntactic telescopes over
the same parameters (every generated one is). -/
def decode (D : IndDecl) : Option DeclD := do
  let first ← D.types.head?
  let (ps, _) ← stripN D.nparams first.type
  let types ← D.types.mapM fun it => do
    let (pis, body) := stripAll it.type
    let .sort l := body | none
    let ctors ← it.ctors.mapM fun (cn, cty) => do
      let (fs, res) := stripAll cty
      let fs := fs.drop D.nparams
      some (⟨cn, fs, (Formalization.Kernel.Expr.Expr.getAppArgs res).drop D.nparams⟩ : CtorD)
    some (⟨it.name, pis.drop D.nparams, l, ctors⟩ : TypeD)
  some ⟨D.lparams, ps, types, D.isUnsafe⟩

/-! ## The run -/

structure Stats where
  decls : Nat := 0
  accepted : Nat := 0
  mutualDecls : Nat := 0
  indexed : Nat := 0
  reflexive : Nat := 0
  withRec : Nat := 0
  elimZero : Nat := 0
  uOne : Nat := 0
  recs : Nat := 0
  rules : Nat := 0
  disagreements : Nat := 0
  mirrorFailed : Nat := 0
  whnfErrors : Nat := 0
  partsDiffer : Std.HashMap String Nat := {}
  specCompared : Nat := 0
  specDisagreements : Nat := 0
  gateDisagreements : Nat := 0
  noIH : Nat := 0
  motiveGate : Nat := 0
  revMinors : Nat := 0

def hasErr : ME → Bool
  | .bvar 77777 => true
  | .app f a => hasErr f || hasErr a
  | .lam a b | .pi a b => hasErr a || hasErr b
  | _ => false

def recErr (r : RecInfo) : Bool := hasErr r.type || r.rules.any (fun x => hasErr x.rhs)

def testDecl (st0 : Stats) (i : Nat) (g : GenDecl) : MetaM Stats := do
  let mut st := st0
  st := { st with decls := st.decls + 1 }
  let d ← genDecl i g
  try addDecl d catch _ => return st
  st := { st with accepted := st.accepted + 1 }
  let .inductDecl lps _ types _ := d | return st
  if types.length > 1 then st := { st with mutualDecls := st.mutualDecls + 1 }
  if g.idx.any (fun l => !l.isEmpty) then st := { st with indexed := st.indexed + 1 }
  if g.ctors.any (·.any (·.any (fun f => match f with | .reflNat _ | .reflDep _ | .refl2 _ => true | _ => false)))
  then st := { st with reflexive := st.reflexive + 1 }
  if g.ctors.any (·.any (·.any (fun f => match f with | .recur _ | .reflNat _ | .reflDep _ | .refl2 _ => true | _ => false)))
  then st := { st with withRec := st.withRec + 1 }
  if lps.contains `u then st := { st with uOne := st.uOne + 1 }
  let t := mkTab lps
  let env ← getEnv
  let kernelRecs : List RecInfo := types.filterMap fun ty =>
    match env.find? (ty.name ++ `rec) with
    | some (.recInfo rv) => some (recOfKernel t rv)
    | _ => none
  let shape ← shapeOf t d
  let ez := Formalization.Kernel.InductiveElim.elimOnlyAtZero shape
  if ez then st := { st with elimZero := st.elimZero + 1 }
  -- the gate against the kernel's choice (a recursor with an extra universe parameter)
  let kLarge := kernelRecs.any (fun r => r.lparams.length > lps.length)
  if kLarge == ez then st := { st with gateDisagreements := st.gateDisagreements + 1 }
  let cand (j : Nat) : Nat := t.code (candName j)
  let C : Cfg := ⟨kernelWhnf env t, ez, Formalization.Kernel.InductiveElim.kTarget shape, cand, 64, .faithful⟩
  let D := indDeclOf t d
  st := { st with recs := st.recs + kernelRecs.length,
                  rules := st.rules + (kernelRecs.map (·.rules.length)).foldl (· + ·) 0 }
  match build C D ⟨[], 0⟩ with
  | none =>
    st := { st with mirrorFailed := st.mirrorFailed + 1, disagreements := st.disagreements + 1 }
    IO.println s!"mirror failed on {d.getNames}"
  | some rs =>
    if rs.any recErr then st := { st with whnfErrors := st.whnfErrors + 1 }
    if !sameRecs rs kernelRecs then
      st := { st with disagreements := st.disagreements + 1 }
      if st.disagreements ≤ 5 then
        IO.println s!"disagree on {d.getNames}"
      for (a, b) in rs.zip kernelRecs do
        for p in diffs a b do
          st := { st with partsDiffer := st.partsDiffer.insert p ((st.partsDiffer.getD p 0) + 1) }
          if st.disagreements ≤ 5 then
            IO.println s!"  {p}: mirror {repr (ofM t a.type)}"
            IO.println s!"  {p}: kernel {repr (ofM t b.type)}"
  -- the declarative specification
  match decode D with
  | some DD =>
    st := { st with specCompared := st.specCompared + 1 }
    if !sameRecs (spec C DD) kernelRecs then
      st := { st with specDisagreements := st.specDisagreements + 1 }
      if st.specDisagreements ≤ 3 then IO.println s!"spec disagrees on {d.getNames}"
  | none => pure ()
  -- the wrong constructions
  let caught (v : Variant) : Bool := match build { C with variant := v } D ⟨[], 0⟩ with
    | some rs => !sameRecs rs kernelRecs
    | none => true
  if caught .noIH then st := { st with noIH := st.noIH + 1 }
  if caught .motiveIgnoresGate then st := { st with motiveGate := st.motiveGate + 1 }
  if caught .reverseMinors then st := { st with revMinors := st.revMinors + 1 }
  return st

/-- Fixed declarations from the Prelude and the test, rebuilt from the environment. -/
def testExisting (st0 : Stats) (n : Name) : MetaM Stats := do
  let env ← getEnv
  let some (.inductInfo iv) := env.find? n | return st0
  let ctorOf (c : Name) : Option Constructor :=
    match env.find? c with
    | some ci => some { name := c, type := ci.type }
    | none => none
  let typeOf (m : Name) : Option InductiveType :=
    match env.find? m with
    | some (.inductInfo v) => some { name := m, type := v.type, ctors := v.ctors.filterMap ctorOf }
    | _ => none
  let types : List InductiveType := iv.all.filterMap typeOf
  let d := Declaration.inductDecl iv.levelParams iv.numParams types iv.isUnsafe
  let mut st := { st0 with decls := st0.decls + 1, accepted := st0.accepted + 1 }
  let t := mkTab iv.levelParams
  let kernelRecs : List RecInfo := types.filterMap fun ty =>
    match env.find? (ty.name ++ `rec) with
    | some (.recInfo rv) => some (recOfKernel t rv)
    | _ => none
  let shape ← shapeOf t d
  let ez := Formalization.Kernel.InductiveElim.elimOnlyAtZero shape
  let C : Cfg := ⟨kernelWhnf env t, ez, Formalization.Kernel.InductiveElim.kTarget shape,
    (fun j => t.code (candName j)), 64, .faithful⟩
  st := { st with recs := st.recs + kernelRecs.length }
  match build C (indDeclOf t d) ⟨[], 0⟩ with
  | some rs =>
    if !sameRecs rs kernelRecs then
      st := { st with disagreements := st.disagreements + 1 }
      IO.println s!"disagree on {n}"
  | none =>
    st := { st with disagreements := st.disagreements + 1, mirrorFailed := st.mirrorFailed + 1 }
    IO.println s!"mirror failed on {n}"
  return st

def run (n : Nat) : MetaM Unit := do
  let t0 ← IO.monoMsNow
  let mut st : Stats := {}
  for i in [0:n] do
    st ← testDecl st i (genOne i)
  for nm in [``Nat, ``Bool, ``List, ``Option, ``Prod, ``PProd, ``Sigma, ``PSigma, ``Subtype, ``Eq,
             ``HEq, ``And, ``Or, ``Iff, ``Exists, ``True, ``False, ``Empty, ``PUnit, ``Fin, ``Acc,
             ``Nat.le, ``Decidable, ``Sum, ``PSum, ``WellFounded] do
    st ← testExisting st nm
  IO.println s!"generated declarations {n}, kernel accepted {st.accepted - 26} (mutual {st.mutualDecls}, indexed {st.indexed}, with recursive fields {st.withRec}, reflexive {st.reflexive}, eliminating only into Prop {st.elimZero}, with a universe named u {st.uOne}); plus 26 Prelude types"
  IO.println s!"recursors {st.recs}, rules {st.rules}; mirror failures {st.mirrorFailed}, whnf errors {st.whnfErrors}; differing parts {st.partsDiffer.toList}"
  IO.println s!"recbuild disagreements {st.disagreements}"
  IO.println s!"spec compared {st.specCompared}, spec disagreements {st.specDisagreements}"
  IO.println s!"gate disagreements {st.gateDisagreements}"
  IO.println s!"wrong mirrors caught: no inductive hypotheses {st.noIH}, motive universe ignoring the gate {st.motiveGate}, minor premises reversed {st.revMinors}"
  IO.println s!"time {(← IO.monoMsNow) - t0} ms"

#eval run 3000
