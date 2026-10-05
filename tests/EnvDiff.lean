/-
Differential test: the declaration-path mirror (Formalization/Kernel/Env.lean) against the
compiled kernel's `add_decl` (`Lean.Kernel.Environment.addDecl`, which reaches
`lean_add_decl` and `environment::add(d, true)`).

Part A, every non-inductive kind on generated declarations, in an environment that starts from
this file's imports: axioms (safe, unsafe), definitions (safe, unsafe, partial), theorems,
opaques (safe, unsafe), mutual blocks (unsafe, partial, safe, mixed safety, mixed universe
parameters, repeated names) and `Quot` (already initialized). Names are fresh, repeated from
earlier cases, or taken from the base environment; universe parameters are none, one, two, or one
repeated; types and values are drawn from a pool that includes free variables, non-types,
undefined universe parameters, non-Prop theorem types, type mismatches, references to unsafe and
partial constants, self references, and types that are sorts or Props only after `whnf`. The
kernel's verdict is compared with the mirror's, the mirror run on the kernel's own `Kernel.check`,
`Kernel.whnf` and `Kernel.isDefEq`. `Kernel.check` is safe and ignores undefined universes, so the
two checks it cannot be configured for, the checker's safety mode against each constant and
`check_level` against the declaration's parameters, are supplied by TB-K-INFER's mirrors
(`safetyOK`, `checkLevel`) on every constant and level of the term; the oracle's environment holds
the test constants with their safety erased, the extended one for unsafe and mutual values.
After every accepted declaration, the kernel's types of the new names must equal the mirror's,
and at the end every earlier accepted name must still have its type (no overwrite).

Part B, `add_quot` from an empty environment: no `Eq`, `Eq` as an axiom, `Eq` with two universe
parameters, a wrong `Eq` type, a wrong constructor type, two constructors, a renamed universe
parameter and constructor, a taken `Quot` name, then the correct `Eq`, the four installed types
against the mirror's, a second `Quot` (no-op), and a redeclaration of `Quot`.

Wrong mirrors (no `is_prop` check, no `check_name`, no block duplicate check) must be caught.
Run: `lake env lean tests/EnvDiff.lean`.
-/
import Lean
import Formalization
open Lean
open Formalization.Kernel.Env
abbrev ME := Formalization.Kernel.Expr.Expr
abbrev ML := Formalization.Kernel.Level.Level

set_option maxHeartbeats 0

/-! ## Conversions -/

/-- Universe parameter names as `Nat`: `u` and `v` are 0 and 1 (the mirror's `Quot` parameters),
others injectively above. -/
def paramCode (n : Name) : Nat :=
  if n == `u then 0 else if n == `v then 1 else
    n.toString.foldl (fun acc c => acc * 1114112 + c.toNat + 1) 0 + 2

partial def paramDecode (k : Nat) : Name :=
  if k = 0 then `u else if k = 1 then `v else
  let rec go (k : Nat) (acc : List Char) : List Char :=
    if k = 0 then acc else go ((k - 1) / 1114112) (Char.ofNat ((k - 1) % 1114112) :: acc)
  (String.ofList (go (k - 2) [])).toName

def lvlToM? : Level → Option ML
  | .zero => some .zero
  | .succ l => (lvlToM? l).map .succ
  | .max a b => do return .max (← lvlToM? a) (← lvlToM? b)
  | .imax a b => do return .imax (← lvlToM? a) (← lvlToM? b)
  | .param n => some (.param (paramCode n))
  | .mvar _ => none

def lvlOfM : ML → Level
  | .zero => .zero
  | .succ l => .succ (lvlOfM l)
  | .max a b => .max (lvlOfM a) (lvlOfM b)
  | .imax a b => .imax (lvlOfM a) (lvlOfM b)
  | .param k => .param (paramDecode k)

def nameToM : Name → List String
  | .anonymous => []
  | .str p s => nameToM p ++ [s]
  | .num p k => nameToM p ++ ["#" ++ toString k]

def nameOfM (l : List String) : Name :=
  l.foldl (fun n s => if s.startsWith "#" then .num n ((s.drop 1).toNat!) else .str n s) .anonymous

def fvName (k : Nat) : FVarId := ⟨Name.mkNum `_efv k⟩

def toM? : Expr → Option ME
  | .bvar i => some (.bvar i)
  | .fvar id => match id.name with
    | .num `_efv k => some (.fvar k)
    | _ => none
  | .mvar _ => none
  | .sort l => (lvlToM? l).map .sort
  | .const n ls => do return .const (nameToM n) (← ls.mapM lvlToM?)
  | .app f a => do return .app (← toM? f) (← toM? a)
  | .lam _ ty b _ => do return .lam (← toM? ty) (← toM? b)
  | .forallE _ ty b _ => do return .pi (← toM? ty) (← toM? b)
  | .letE _ ty v b _ => do return .letE (← toM? ty) (← toM? v) (← toM? b)
  | .lit (.natVal n) => some (.lit n)
  | .lit (.strVal _) => none
  | .mdata _ e => (toM? e).map .mdata
  | .proj s i e => (toM? e).map (.proj (nameToM s) i)

def ofM : ME → Expr
  | .bvar i => .bvar i
  | .fvar i => .fvar (fvName i)
  | .sort l => .sort (lvlOfM l)
  | .const n ls => .const (nameOfM n) (ls.map lvlOfM)
  | .app f a => .app (ofM f) (ofM a)
  | .lam ty b => .lam `x (ofM ty) (ofM b) .default
  | .pi ty b => .forallE `x (ofM ty) (ofM b) .default
  | .letE ty v b => .letE `x (ofM ty) (ofM v) (ofM b) false
  | .lit n => .lit (.natVal n)
  | .mdata e => .mdata KVMap.empty (ofM e)
  | .proj s i e => .proj (nameOfM s) i (ofM e)

def safetyOfLean : DefinitionSafety → DSafety
  | .unsafe => .unsafeS
  | .safe => .safeS
  | .partial => .partialS

def safetyToLean : DSafety → DefinitionSafety
  | .unsafeS => .unsafe
  | .safeS => .safe
  | .partialS => .partial

/-- The mirror's view of a kernel constant. -/
def infoOf? (ci : ConstantInfo) : Option CInfo := do
  let ty ← toM? ci.type
  let kind : Kind := match ci with
    | .axiomInfo _ => .axiomK
    | .defnInfo v => .defnK (safetyOfLean v.safety)
    | .thmInfo _ => .thmK
    | .opaqueInfo _ => .opaqueK
    | .quotInfo v => .quotK (match v.kind with
        | .type => .type | .ctor => .mk | .lift => .lift | .ind => .ind)
    | .inductInfo v => .inductK (v.ctors.map nameToM)
    | _ => .otherK
  let value := match ci with
    | .defnInfo v => toM? v.value
    | .thmInfo v => toM? v.value
    | .opaqueInfo v => toM? v.value
    | _ => none
  return ⟨nameToM ci.name, ci.levelParams.map paramCode, ty, value, kind, ci.isUnsafe⟩

/-- The kernel declaration a mirror declaration stands for. -/
def declOfM : Decl → Declaration
  | .axiomD c u => .axiomDecl { name := nameOfM c.name, levelParams := c.lparams.map paramDecode, type := ofM c.type, isUnsafe := u }
  | .defnD d => .defnDecl (defnOfM d)
  | .thmD c v => .thmDecl { name := nameOfM c.name, levelParams := c.lparams.map paramDecode, type := ofM c.type, value := ofM v }
  | .opaqueD c v u => .opaqueDecl { name := nameOfM c.name, levelParams := c.lparams.map paramDecode, type := ofM c.type, value := ofM v, isUnsafe := u }
  | .quotD => .quotDecl
  | .mutualD ds => .mutualDefnDecl (ds.map defnOfM)
  | .inductD _ => .quotDecl
where defnOfM (d : DefnVal) : DefinitionVal :=
  { name := nameOfM d.c.name, levelParams := d.c.lparams.map paramDecode, type := ofM d.c.type, value := ofM d.value, hints := .opaque, safety := safetyToLean d.safety, all := [nameOfM d.c.name] }

/-! ## The kernel as the mirror's oracle -/

/-- A constant as the oracle's environment holds it: its kind kept (an opaque constant must not
unfold), its safety erased, so that `Kernel.check` (safe
mode) never refuses it; the mode is checked by `scanOK` instead. -/
def erased (c : CInfo) : Declaration :=
  let n := nameOfM c.name
  let ps := c.lparams.map paramDecode
  match c.value, c.kind with
  | some v, .opaqueK => .opaqueDecl { name := n, levelParams := ps, type := ofM c.type, value := ofM v, isUnsafe := false }
  | some v, .thmK => .thmDecl { name := n, levelParams := ps, type := ofM c.type, value := ofM v }
  | some v, _ => .defnDecl { name := n, levelParams := ps, type := ofM c.type, value := ofM v, hints := .opaque, safety := .safe, all := [n] }
  | none, _ => .axiomDecl { name := n, levelParams := ps, type := ofM c.type, isUnsafe := false }

/-- The oracle environment for a mirror environment: `base` (which holds the constants of `known`
erased) plus the constants of `E` above `known`, the ones a value check sees in the extended
environment. -/
def oracleEnv (base : Kernel.Environment) (known : Nat) (E : Env) : Kernel.Environment :=
  (E.consts.take (E.consts.length - known)).reverse.foldl (fun k c =>
    match Kernel.Environment.addDeclWithoutChecking k (erased c) with
    | .ok k' => k'
    | .error _ => k) base

/-- `infer_constant`'s safety check and `check_level`, as TB-K-INFER mirrors them, on every
constant and level of a term. -/
def scanOK (E : Env) (m : Formalization.Kernel.Infer.Safety) (lps : Option (List Nat)) : ME → Bool
  | .sort l => Formalization.Kernel.Infer.checkLevel (chk m lps) l
  | .const n ls => ls.all (Formalization.Kernel.Infer.checkLevel (chk m lps)) &&
      match E.find n with
      | some c => Formalization.Kernel.Infer.safetyOK (chk m lps)
          ⟨c.lparams, c.type, c.isUnsafe, (match c.kind with | .defnK .partialS => true | _ => false), none⟩
      | none => true
  | .app f a | .lam f a | .pi f a => scanOK E m lps f && scanOK E m lps a
  | .letE t v b => scanOK E m lps t && scanOK E m lps v && scanOK E m lps b
  | .mdata e | .proj _ _ e => scanOK E m lps e
  | _ => true
where chk (m : Formalization.Kernel.Infer.Safety) (lps : Option (List Nat)) : Formalization.Kernel.Infer.Checker :=
  ⟨fun _ => none, m, lps, fun _ => true, fun _ e => e, fun _ _ _ _ => false, fun _ => 0⟩

def kernelOracle (base : Kernel.Environment) (known : Nat) : Oracle where
  check E m lps e :=
    if scanOK E m (some lps) e then
      match Kernel.check (Environment.ofKernelEnv (oracleEnv base known E)) {} (ofM e) with
      | .ok t => toM? t
      | .error _ => none
    else none
  infer E _ e :=
    match Kernel.check (Environment.ofKernelEnv (oracleEnv base known E)) {} (ofM e) with
    | .ok t => toM? t
    | .error _ => none
  whnf E _ e :=
    match Kernel.whnf (Environment.ofKernelEnv (oracleEnv base known E)) {} (ofM e) with
    | .ok t => toM? t
    | .error _ => none
  isDefEq E _ a b :=
    match Kernel.isDefEq (Environment.ofKernelEnv (oracleEnv base known E)) {} (ofM a) (ofM b) with
    | .ok r => r
    | .error _ => false
  addInductive _ _ := none
  data := exData

/-! ## Wrong mirrors -/

/-- The whole dispatch with one path replaced. -/
def addDeclVariant (variant : Nat) (O : Oracle) (E : Env) (d : Decl) : Option Env :=
  match variant, d with
  | 0, .thmD c v => addTheoremNoProp O E c v
  | 1, .axiomD c false => addAxiomNoName O E c
  | 2, .mutualD ds => addMutualNoDup O E ds
  | _, d => addDecl O true E d

/-! ## Random numbers -/

abbrev R := StateM UInt64

def next : R Nat := modifyGet fun (s : UInt64) =>
  let s' := s * 6364136223846793005 + 1442695040888963407
  ((s' >>> 33).toNat, s')

def pick (n : Nat) : R Nat := do return (← next) % (max n 1)

def choose {α : Type} [Inhabited α] (xs : Array α) : R α := do return xs[← pick xs.size]!

/-! ## The pool -/

def c0 (n : Name) : ME := .const (nameToM n) []
def natE' : ME := c0 `Nat
def pu : ML := .param 0
def pv : ML := .param 1

/-- Types: declarations of these types. -/
def baseTypes : Array ME := #[
  natE', c0 `True, .sort .zero, .sort (.succ .zero), .pi natE' natE', .sort pu, .sort pv,
  c0 `Nat.zero, .pi natE' (.fvar 0), .app (.lam (.sort (.succ .zero)) (.bvar 0)) natE',
  c0 `EnvDiffPW, c0 `EnvDiffTW, .app (.app (.app (.const ["Eq"] [.succ .zero]) natE') (.lit 0)) (.lit 0),
  .app (.app (.app (.const ["Eq"] [.succ .zero]) natE') (.lit 0)) (.lit 1), .pi (.sort pu) (.bvar 0),
  .const ["EnvDiffPoly"] [pu], .const ["EnvDiffPoly"] [pv]]

/-- Values. -/
def baseValues : Array ME := #[
  c0 `Nat.zero, c0 `True.intro, .lam natE' (.bvar 0), c0 `Nat.succ, .lit 3, .fvar 0, natE',
  .sort .zero, .sort pu, .app (.app (.const ["Eq", "refl"] [.succ .zero]) natE') (.lit 0),
  c0 `EnvDiffUZ, c0 `EnvDiffPZ, c0 `EnvDiffPWv, c0 `EnvDiffTWv, .lam (.sort pu) (.bvar 0),
  .app (.lam natE' (.bvar 0)) (.lit 2)]

def baseNames : Array Name := #[`Nat, `Nat.zero, `True, `EnvDiffPW, `EnvDiffUZ, `Quot]

def lparamChoices : Array (List Nat) := #[[], [], [], [0], [0], [0, 1], [0, 0], [1]]

structure G where
  names : Array (List String)   -- accepted test names
  counter : Nat

def genName (g : G) : R (List String × G) := do
  let r ← pick 20
  if r < 2 && g.names.size > 0 then return (← choose g.names, g)
  if r < 3 then return (nameToM (← choose baseNames), g)
  return (["EnvDiff", s!"n{g.counter}"], { g with counter := g.counter + 1 })

/-- A reference to an earlier test constant, at the declaration's parameters. -/
def genRef (E : Env) (g : G) (lps : List Nat) (self : List String) : R ME := do
  let r ← pick 4
  if r == 0 then return .const self (lps.map .param)
  if g.names.size == 0 then return natE'
  let n ← choose g.names
  match E.find n with
  | some c => return .const n (c.lparams.map fun _ => match lps with | p :: _ => .param p | [] => .zero)
  | none => return .const n []

def genType (E : Env) (g : G) (lps : List Nat) (self : List String) : R ME := do
  if (← pick 8) == 0 then genRef E g lps self else choose baseTypes

def genValue (E : Env) (g : G) (lps : List Nat) (self : List String) : R ME := do
  if (← pick 4) == 0 then genRef E g lps self else choose baseValues

/-- A value of the right type for a type, when one is known, half of the time. -/
def fitValue (t : ME) (v : ME) : R ME := do
  if (← pick 2) == 0 then return v
  match t with
  | .const ["Nat"] [] => return c0 `Nat.zero
  | .const ["True"] [] => return c0 `True.intro
  | .sort .zero => return c0 `True
  | .sort (.succ .zero) => return natE'
  | .pi (.const ["Nat"] []) (.const ["Nat"] []) => return .lam natE' (.bvar 0)
  | .const ["EnvDiffPW"] [] => return c0 `EnvDiffPWv
  | .const ["EnvDiffTW"] [] => return c0 `EnvDiffTWv
  | .pi (.sort (.param 0)) (.bvar 0) => return .lam (.sort pu) (.bvar 0)
  | .app (.app (.app (.const ["Eq"] _) _) (.lit 0)) (.lit 0) =>
      return .app (.app (.const ["Eq", "refl"] [.succ .zero]) natE') (.lit 0)
  | _ => return v

instance : Inhabited DSafety := ⟨.safeS⟩
instance : Inhabited DefnVal := ⟨⟨⟨[], [], .sort .zero⟩, .sort .zero, .safeS⟩⟩

def safeties : Array DSafety := #[.unsafeS, .safeS, .partialS]

def genDefn (E : Env) (g : G) (lps : List Nat) (s : DSafety) : R (DefnVal × G) := do
  let (n, g) ← genName g
  let t ← genType E g lps n
  let v ← fitValue t (← genValue E g lps n)
  return (⟨⟨n, lps, t⟩, v, s⟩, g)

def genDecl (E : Env) (g : G) : R (Decl × String × G) := do
  let lps ← choose lparamChoices
  let r ← pick 10
  if r == 0 then
    let (n, g) ← genName g
    let u := (← pick 3) == 0
    let t ← genType E g lps n
    return (.axiomD ⟨n, lps, t⟩ u, if u then "axiom unsafe" else "axiom", g)
  else if r ≤ 2 then
    let s ← choose safeties
    let (d, g) ← genDefn E g lps s
    let kind := match s with | .unsafeS => "def unsafe" | .safeS => "def" | .partialS => "def partial"
    return (.defnD d, kind, g)
  else if r ≤ 4 then
    let (n, g) ← genName g
    let t ← genType E g lps n
    let v ← fitValue t (← genValue E g lps n)
    return (.thmD ⟨n, lps, t⟩ v, "theorem", g)
  else if r ≤ 6 then
    let (n, g) ← genName g
    let t ← genType E g lps n
    let u := (← pick 3) == 0
    let v ← fitValue t (← genValue E g lps n)
    return (.opaqueD ⟨n, lps, t⟩ v u, if u then "opaque unsafe" else "opaque", g)
  else if r ≤ 8 then
    let s ← choose #[DSafety.unsafeS, .partialS, .partialS, .unsafeS, .safeS]
    let k := 1 + (← pick 3)
    let mut ds : Array DefnVal := #[]
    let mut g := g
    for _ in [0:k] do
      let s2 ← choose safeties
      let l2 ← choose lparamChoices
      let s' := if (← pick 8) == 0 then s2 else s
      let lps' := if (← pick 8) == 0 then l2 else lps
      let (d, g') ← genDefn E g lps' s'
      g := g'
      let d := if (← pick 3) == 0 && ds.size > 0 then { d with c := { d.c with name := (ds[0]?.map (·.c.name)).getD [] } } else d
      -- members refer to each other
      let d := if (← pick 3) == 0 && ds.size > 0 then { d with value := .const ((ds[0]?.map (·.c.name)).getD []) (lps'.map .param) } else d
      ds := ds.push d
      -- a whole member again, so that only the block duplicate check refuses it
      if (← pick 8) == 0 && ds.size > 0 then ds := ds.push ds[ds.size - 1]!
    return (.mutualD ds.toList, "mutual", g)
  else return (.quotD, "quot", g)

/-! ## Part A -/

def kernelOK (k : Kernel.Environment) (d : Declaration) : Except String Kernel.Environment :=
  match k.addDecl {} d with
  | .ok k' => .ok k'
  | .error e => .error (match e with
    | .alreadyDeclared .. => "already declared"
    | .declTypeMismatch .. => "type mismatch"
    | .declHasFVars .. => "free variables"
    | .declHasMVars .. => "metavariables"
    | .thmTypeIsNotProp .. => "theorem type not Prop"
    | .unknownConstant .. => "unknown constant"
    | .typeExpected .. => "type expected"
    | .appTypeMismatch .. => "app mismatch"
    | .funExpected .. => "function expected"
    | .other msg => if (msg.splitOn "universe").length > 1 then "universe" else if (msg.splitOn "mutual").length > 1 then "mutual" else "other"
    | _ => "other")

def newNames : Decl → List (List String)
  | .axiomD c _ | .thmD c _ | .opaqueD c _ _ => [c.name]
  | .defnD d => [d.c.name]
  | .mutualD ds => ds.map (·.c.name)
  | _ => []

def sameType (k : Kernel.Environment) (E : Env) (n : List String) : Bool :=
  match k.find? (nameOfM n), E.find n with
  | some ci, some c => match toM? ci.type with
    | some t => Formalization.Kernel.Whnf.eqE t c.type
    | none => false
  | _, _ => false

def seedNames : List Name := [`Nat, `Nat.zero, `Nat.succ, `True, `True.intro, `Eq, `Eq.refl, `Quot,
  `Quot.mk, `Quot.lift, `Quot.ind, `EnvDiffPW, `EnvDiffTW, `EnvDiffSP, `EnvDiffST, `EnvDiffUZ,
  `EnvDiffPZ, `EnvDiffPWv, `EnvDiffTWv, `EnvDiffPoly, `EnvDiffUT]

/-- The kernel environment, the mirror's environment (the base constants the generator can name),
and the oracle's environment (the base, with the seed's unsafe and partial constants erased). -/
def setup : CoreM (Kernel.Environment × Env × Kernel.Environment) := do
  let k0 := (← getEnv).toKernelEnv
  let seed := (seedNames.filterMap fun s => (k0.find? s).bind infoOf?).reverse
  let ob := seed.reverse.foldl (fun k c =>
    if c.isUnsafe || (match c.kind with | .defnK .partialS => true | _ => false) then
      match Kernel.Environment.addDeclWithoutChecking k (erased c) with
      | .ok k' => k' | .error _ => k
    else k) k0
  return (k0, ⟨seed, k0.quotInit⟩, ob)

def runA (n : Nat) : CoreM Unit := do
  let (k0, E0, ob0) ← setup
  let mut E := E0
  let mut ob := ob0
  let mut k := k0
  let mut g : G := ⟨#[], 0⟩
  let mut s : UInt64 := 20261005
  let mut bad := 0
  let mut stats : Std.HashMap String (Nat × Nat) := {}
  let mut reasons : Std.HashMap String Nat := {}
  let mut typeBad := 0
  let mut caught := #[0, 0, 0]
  let mut accepted : Array (List String × ME) := #[]
  for _ in [0:n] do
    let ((d, kind, g'), s') := (genDecl E g).run s
    s := s'
    g := g'
    let O := kernelOracle ob E.consts.length
    let m := addDecl O true E d
    let kv := kernelOK k (declOfM d)
    let kAcc := match kv with | .ok _ => true | .error _ => false
    let (a, r) := stats.getD kind (0, 0)
    stats := stats.insert kind (if kAcc then (a + 1, r) else (a, r + 1))
    if let .error why := kv then reasons := reasons.insert why (reasons.getD why 0 + 1)
    for i in [0:3] do
      if (addDeclVariant i O E d).isSome != kAcc then caught := caught.set! i (caught[i]! + 1)
    if m.isSome != kAcc then
      bad := bad + 1
      if bad ≤ 10 then
        IO.println s!"disagree on {kind}: kernel {kAcc} ({match kv with | .error e => e | .ok _ => "ok"}), mirror {m.isSome}: {repr (declOfM d).getNames}"
        match declOfM d with
        | .defnDecl v => IO.println s!"    {v.levelParams} {v.type} := {v.value}"
        | .mutualDefnDecl vs => for v in vs do IO.println s!"    {v.name} {v.levelParams} {v.type} := {v.value}"
        | _ => pure ()
    match kv, m with
    | .ok k', some E' =>
      for nm in newNames d do
        if !sameType k' E' nm then typeBad := typeBad + 1
        else accepted := accepted.push (nm, (E'.find nm).map (·.type) |>.getD natE')
        if !g.names.contains nm then g := { g with names := g.names.push nm }
      -- keep the oracle environment in step: the new constants, erased
      ob := (E'.consts.take (E'.consts.length - E.consts.length)).reverse.foldl (fun kk c =>
        match Kernel.Environment.addDeclWithoutChecking kk (erased c) with
        | .ok k'' => k'' | .error _ => kk) ob
      k := k'
      E := E'
    | _, _ => pure ()
  -- No overwrite: every accepted name keeps its type to the end.
  let mut overwritten := 0
  for (nm, t) in accepted do
    match k.find? (nameOfM nm) with
    | some ci => if !(match toM? ci.type with | some t' => Formalization.Kernel.Whnf.eqE t' t | none => false) then overwritten := overwritten + 1
    | none => overwritten := overwritten + 1
  let total := stats.fold (fun acc _ (a, r) => acc + a + r) 0
  let acc := stats.fold (fun acc _ (a, _) => acc + a) 0
  IO.println s!"part A: declarations {total}, kernel accepts {acc}, rejects {total - acc}"
  for (kind, (a, r)) in stats.toList.mergeSort (fun x y => x.1 ≤ y.1) do
    IO.println s!"  {kind}: accepted {a}, rejected {r}"
  IO.println s!"  rejection reasons: {(reasons.toList.mergeSort (fun x y => x.1 ≤ y.1))}"
  IO.println s!"installed types differ {typeBad}; accepted names {accepted.size}, overwritten at the end {overwritten}"
  IO.println s!"wrong mirrors caught: no is_prop check {caught[0]!}, no check_name {caught[1]!}, no block duplicate check {caught[2]!}"
  IO.println s!"env disagreements {bad}"

/-! ## Part B: `add_quot` -/

def u : Level := .param `u
def eqTy (w : Name) : Expr :=
  .forallE `α (.sort (.param w)) (.forallE `a (.bvar 0) (.forallE `b (.bvar 1) (.sort .zero) .default) .default) .implicit
def reflTy (eq : Name) (w : Name) : Expr :=
  .forallE `α (.sort (.param w)) (.forallE `a (.bvar 0)
    (mkApp3 (.const eq [.param w]) (.bvar 1) (.bvar 0) (.bvar 0)) .default) .implicit

def eqDecl (ps : List Name) (ty : Expr) (nparams : Nat) (ctors : List Constructor) : Declaration :=
  .inductDecl ps nparams [{ name := `Eq, type := ty, ctors := ctors }] false

def stdEq (w : Name) (ctor : Name := `Eq.refl) : Declaration :=
  eqDecl [w] (eqTy w) 2 [{ name := ctor, type := reflTy `Eq w }]

def mirrorOf (k : Kernel.Environment) : Env :=
  let names := [`Eq, `Eq.refl, `Eq.mk, `Eq.refl2, `Quot, `Quot.mk, `Quot.lift, `Quot.ind]
  ⟨(names.filterMap fun n => (k.find? n).bind infoOf?), k.quotInit⟩

def runB : CoreM Unit := do
  let e0 := (← mkEmptyEnvironment).toKernelEnv
  let addAll (k : Kernel.Environment) (ds : List Declaration) : Option Kernel.Environment :=
    ds.foldlM (fun k d => match k.addDecl {} d with | .ok k' => some k' | .error _ => none) k
  -- Eq variants: (label, declarations before quot)
  let wrongTy : Expr := .forallE `α (.sort u) (.forallE `a (.bvar 0) (.sort .zero) .default) .implicit
  let wrongRefl : Expr := .forallE `α (.sort u) (.forallE `a (.bvar 0) (mkApp2 (.const `Eq [u]) (.bvar 1) (.bvar 0)) .default) .implicit
  let twoRefl : Expr := .forallE `α (.sort u) (.forallE `a (.bvar 0) (.forallE `b (.bvar 1)
      (mkApp3 (.const `Eq [u]) (.bvar 2) (.bvar 1) (.bvar 0)) .default) .default) .implicit
  let cases : List (String × List Declaration) := [
    ("no Eq", []),
    ("Eq an axiom", [.axiomDecl { name := `Eq, levelParams := [`u], type := eqTy `u, isUnsafe := false }]),
    ("Eq with two universe parameters", [eqDecl [`u, `v] (eqTy `u) 2 [{ name := `Eq.refl, type := .forallE `α (.sort u) (.forallE `a (.bvar 0)
      (mkApp3 (.const `Eq [u, .param `v]) (.bvar 1) (.bvar 0) (.bvar 0)) .default) .implicit }]]),
    ("wrong Eq type", [eqDecl [`u] wrongTy 2 [{ name := `Eq.refl, type := wrongRefl }]]),
    ("wrong constructor type", [eqDecl [`u] (eqTy `u) 1 [{ name := `Eq.refl, type := twoRefl }]]),
    ("two constructors", [eqDecl [`u] (eqTy `u) 2 [{ name := `Eq.refl, type := reflTy `Eq `u },
        { name := `Eq.refl2, type := reflTy `Eq `u }]]),
    ("renamed parameter and constructor", [stdEq `w `Eq.mk]),
    ("Quot taken", [stdEq `u, .axiomDecl { name := `Quot, levelParams := [], type := .sort .zero, isUnsafe := false }]),
    ("Quot.ind taken", [stdEq `u, .axiomDecl { name := `Quot.ind, levelParams := [], type := .sort .zero, isUnsafe := false }]),
    ("Eq as in the Prelude", [stdEq `u])]
  let O := exO
  let mut bad := 0
  let mut n := 0
  let mut acc := 0
  let mut setup := 0
  for (label, ds) in cases do
    let some k := addAll e0 ds | setup := setup + 1; IO.println s!"setup failed: {label}"; continue
    n := n + 1
    let kv := k.addDecl {} .quotDecl
    let mv := addDecl O true (mirrorOf k) .quotD
    let kAcc := match kv with | .ok _ => true | .error _ => false
    if kAcc then acc := acc + 1
    IO.println s!"  {label}: kernel {if kAcc then "accepts" else "rejects"}, mirror {if mv.isSome then "accepts" else "rejects"}"
    if kAcc != mv.isSome then
      bad := bad + 1; IO.println s!"disagree on {label}: kernel {kAcc}, mirror {mv.isSome}"
    if let .ok k' := kv then
      -- the four installed types, against the mirror's
      let E' := mirrorOf k'
      for (nm, ty) in [(quotN, quotType), (quotMkN, quotMkType), (quotLiftN, quotLiftType), (quotIndN, quotIndType)] do
        n := n + 1
        if !(match E'.find nm with | some c => Formalization.Kernel.Whnf.eqE c.type ty | none => false) then
          bad := bad + 1; IO.println s!"type of {nameOfM nm} differs"
      -- a second quot: no-op in both
      n := n + 1
      let kv2 := k'.addDecl {} .quotDecl
      let mv2 := addDecl O true E' .quotD
      let same := match kv2 with | .ok k'' => (match k''.find? `Quot, k'.find? `Quot with | some a, some b => a.type == b.type | _, _ => false) | .error _ => false
      if !same || mv2.isNone then bad := bad + 1; IO.println s!"second quot: kernel {same}, mirror {mv2.isSome}"
      -- redeclaring Quot
      n := n + 1
      let kv3 := k'.addDecl {} (.axiomDecl { name := `Quot, levelParams := [], type := .sort .zero, isUnsafe := false })
      let mv3 := addDecl O true E' (.axiomD ⟨quotN, [], .sort .zero⟩ false)
      if (match kv3 with | .ok _ => true | .error _ => false) || mv3.isSome then
        bad := bad + 1; IO.println s!"redeclaring Quot accepted"
  IO.println s!"part B: quot cases {n} ({cases.length} Eq variants, quot accepted {acc}), setup failures {setup}"
  IO.println s!"quot disagreements {bad}"


/-! ## Part C: targeted cases -/

def dn (n : String) (t v : ME) (s : DSafety) : DefnVal := ⟨⟨["EnvDiffC", n], [], t⟩, v, s⟩

def runC : CoreM Unit := do
  let (k, E, ob) ← setup
  let nat := natE'
  let O := kernelOracle ob E.consts.length
  let cases : List (String × Decl) := [
    ("unsafe opaque using an unsafe constant", .opaqueD ⟨["EnvDiffC", "o"], [], nat⟩ (c0 `EnvDiffUZ) true),
    ("safe opaque using an unsafe constant", .opaqueD ⟨["EnvDiffC", "o"], [], nat⟩ (c0 `EnvDiffUZ) false),
    ("unsafe definition using an unsafe constant", .defnD (dn "d" nat (c0 `EnvDiffUZ) .unsafeS)),
    ("partial definition using a partial constant", .defnD (dn "d" nat (c0 `EnvDiffPZ) .partialS)),
    ("partial block using a partial constant", .mutualD [dn "d" nat (c0 `EnvDiffPZ) .partialS]),
    ("unsafe block using an unsafe constant", .mutualD [dn "d" nat (c0 `EnvDiffUZ) .unsafeS]),
    ("safe block", .mutualD [dn "d" nat (c0 `Nat.zero) .safeS]),
    ("empty block", .mutualD []),
    ("block with mixed safety", .mutualD [dn "d" nat (c0 `Nat.zero) .partialS, dn "e" nat (c0 `Nat.zero) .unsafeS]),
    ("block with mixed universe parameters", .mutualD [dn "d" nat (c0 `Nat.zero) .partialS,
      ⟨⟨["EnvDiffC", "e"], [0], nat⟩, c0 `Nat.zero, .partialS⟩]),
    ("block with a repeated name", .mutualD [dn "d" nat (c0 `Nat.zero) .partialS, dn "d" (c0 `True) (c0 `True.intro) .partialS]),
    ("block whose members refer to each other", .mutualD [dn "d" nat (c0 `EnvDiffC.e) .partialS, dn "e" nat (c0 `EnvDiffC.d) .partialS]),
    ("block member named like a constant", .mutualD [dn "d" nat (c0 `Nat.zero) .partialS, ⟨⟨["Nat", "zero"], [], nat⟩, c0 `Nat.zero, .partialS⟩]),
    ("unsafe axiom of a type using an unsafe constant", .axiomD ⟨["EnvDiffC", "a"], [], c0 `EnvDiffUT⟩ true),
    ("safe axiom of a type using an unsafe constant", .axiomD ⟨["EnvDiffC", "a"], [], c0 `EnvDiffUT⟩ false),
    ("theorem whose type is a Prop after whnf", .thmD ⟨["EnvDiffC", "t"], [], c0 `EnvDiffPW⟩ (c0 `EnvDiffPWv)),
    ("theorem of a type that is not a Prop", .thmD ⟨["EnvDiffC", "t"], [], nat⟩ (c0 `Nat.zero)),
    ("theorem of type Prop", .thmD ⟨["EnvDiffC", "t"], [], .sort .zero⟩ (c0 `True)),
    ("redeclaring Nat.zero", .axiomD ⟨["Nat", "zero"], [], nat⟩ false),
    ("unsafe definition referring to itself", .defnD (dn "d" nat (c0 `EnvDiffC.d) .unsafeS)),
    ("safe definition referring to itself", .defnD (dn "d" nat (c0 `EnvDiffC.d) .safeS)),
    ("partial definition referring to itself", .defnD (dn "d" nat (c0 `EnvDiffC.d) .partialS)),
    ("undefined universe parameter", .defnD (dn "d" (.sort (.succ pu)) (.sort pu) .safeS)),
    ("repeated universe parameter", .axiomD ⟨["EnvDiffC", "a"], [0, 0], nat⟩ false),
    ("free variable in an opaque value", .opaqueD ⟨["EnvDiffC", "o"], [], nat⟩ (.fvar 0) false),
    ("free variable in an axiom type", .axiomD ⟨["EnvDiffC", "a"], [], .pi nat (.fvar 0)⟩ false),
    ("value type mismatch", .defnD (dn "d" nat (c0 `True.intro) .safeS)),
    ("value type equal after delta", .defnD (dn "d" (c0 `EnvDiffTW) (c0 `EnvDiffTWv) .safeS)),
    ("type not a type", .axiomD ⟨["EnvDiffC", "a"], [], c0 `Nat.zero⟩ false),
    ("Quot again", .quotD)]
  let mut bad := 0
  let mut caught := #[0, 0, 0]
  for (label, d) in cases do
    let kAcc := match kernelOK k (declOfM d) with | .ok _ => true | .error _ => false
    let why := match kernelOK k (declOfM d) with | .ok _ => "ok" | .error e => e
    let m := (addDecl O true E d).isSome
    for i in [0:3] do
      if (addDeclVariant i O E d).isSome != kAcc then caught := caught.set! i (caught[i]! + 1)
    IO.println s!"  {label}: kernel {why}, mirror {if m then "accepts" else "rejects"}"
    if m != kAcc then bad := bad + 1
  IO.println s!"part C: cases {cases.length}; wrong mirrors caught: no is_prop check {caught[0]!}, no check_name {caught[1]!}, no block duplicate check {caught[2]!}"
  IO.println s!"targeted disagreements {bad}"

/-! ## Seeds and run -/

#eval show CoreM Unit from do
  let nat := mkConst ``Nat
  let add (d : Declaration) : CoreM Unit := do
    match (← getEnv).addDeclCore 0 0 d none with
    | .ok env => setEnv env
    | .error _ => throwError "seed failed"
  add (.defnDecl { name := `EnvDiffSP, levelParams := [], type := mkSort (.succ .zero), value := mkSort .zero, hints := .abbrev, safety := .safe, all := [`EnvDiffSP] })
  add (.defnDecl { name := `EnvDiffST, levelParams := [], type := mkSort (.succ (.succ .zero)), value := mkSort (.succ .zero), hints := .abbrev, safety := .safe, all := [`EnvDiffST] })
  add (.axiomDecl { name := `EnvDiffPW, levelParams := [], type := mkConst `EnvDiffSP, isUnsafe := false })
  add (.axiomDecl { name := `EnvDiffTW, levelParams := [], type := mkConst `EnvDiffST, isUnsafe := false })
  add (.axiomDecl { name := `EnvDiffPWv, levelParams := [], type := mkConst `EnvDiffPW, isUnsafe := false })
  add (.axiomDecl { name := `EnvDiffTWv, levelParams := [], type := mkConst `EnvDiffTW, isUnsafe := false })
  add (.defnDecl { name := `EnvDiffUZ, levelParams := [], type := nat, value := mkConst ``Nat.zero, hints := .opaque, safety := .unsafe, all := [`EnvDiffUZ] })
  add (.defnDecl { name := `EnvDiffPZ, levelParams := [], type := nat, value := mkConst ``Nat.zero, hints := .opaque, safety := .partial, all := [`EnvDiffPZ] })
  add (.defnDecl { name := `EnvDiffUT, levelParams := [], type := mkSort (.succ .zero), value := nat, hints := .opaque, safety := .unsafe, all := [`EnvDiffUT] })
  add (.defnDecl { name := `EnvDiffPoly, levelParams := [`u], type := mkSort (.succ (.param `u)), value := mkSort (.param `u), hints := .abbrev, safety := .safe, all := [`EnvDiffPoly] })
  let t0 ← IO.monoMsNow
  runA 6000
  runB
  runC
  IO.println s!"time {(← IO.monoMsNow) - t0} ms"
