/-
Differential test: the `infer_type_core` mirror (Formalization/Kernel/Infer.lean) against the
compiled kernel. The mirror runs as `inferF` (proved sound for the relation, `inferF_sound`) on
the kernel's own `Kernel.whnf` and `Kernel.isDefEq` as its oracles, with the environment read from
the running Lean environment.

The kernel exposes only the checking path: `Lean.Kernel.check` is
`type_checker(env, lctx).check(e)`, which is `check_ignore_undefined_universes`, so
`infer_only = false`, no `check_level`, safety `safe` (library/elab_environment.cpp,
type_checker.h). The infer-only path is observed through proof irrelevance: `Kernel.isDefEq t h`
reaches `is_def_eq_proof_irrel`, which calls `infer_type(t)` (infer-only) and `is_prop`, and then
compares that type with the type of `h`.

Part A, real terms. Values of definitions and theorems of Init (at most 120 nodes, no string
literal), deterministic sample. `Kernel.check` against the mirror in checking mode, compared
structurally (binder names and information dropped); the mirror's infer-only answer must equal its
checking answer (`derive_only`).
Part B, ill-typed terms. Each Part A term mutated three ways (first argument replaced by a
literal, first lambda domain replaced by a literal, one universe level too many on the first
constant). Kernel and mirror in checking mode must agree (both reject, or the same type). How
often infer-only mode still answers is counted: a mirror that skipped the checks in checking mode
would be caught that many times.
Part C, universes. Random telescopes `∀ (x₁ : Sort l₁) … (xₖ : Sort lₖ), B` with `B` a sort or a
bound variable, levels over two parameters. The kernel's `Sort` must equal the mirror's
structurally, so `mk_imax`'s simplifications are compared exactly; a mirror folding `mk_max`
instead of `mk_imax` is run on the same cases.
Part E, generated terms. Lambdas, `let`s (some that the type depends on), beta redexes, projections out of `Prod`, `Nat.succ`,
literals and metadata, typed by construction with a 1-in-25 chance of a type error at each node,
plus some Pi types. Kernel and mirror in checking mode must agree; the infer-only answer must
equal the checking one when that exists.
Part D, the infer-only path on ill-typed terms. In a context `P Q : Prop, hp : P, hq : Q,
f : P → P, g : Nat → P, k : Nat → And P P`, terms such as `f 3`, `g true`, `(k true).1`,
`f (g Nat)`, `f undefinedConstant`: the mirror in checking mode must reject (as `Kernel.check`
does); the mirror in infer-only mode answers `T`; then `Kernel.isDefEq t hp` must hold exactly
when `T` is `P`, and `Kernel.isDefEq t hq` must fail.

Run: `lake env lean tests/InferDiff.lean`.
-/
import Lean
import Formalization
open Lean
open Formalization.Kernel.Infer
abbrev ME := Formalization.Kernel.Expr.Expr
abbrev ML := Formalization.Kernel.Level.Level

set_option maxHeartbeats 0

/-! ## Conversions -/

/-- Level parameter names as `Nat`, injectively (bijective base over code points). -/
def paramCode (n : Name) : Nat := n.toString.foldl (fun acc c => acc * 1114112 + c.toNat + 1) 0

partial def paramDecode (k : Nat) : Name :=
  let rec go (k : Nat) (acc : List Char) : List Char :=
    if k = 0 then acc else go ((k - 1) / 1114112) (Char.ofNat ((k - 1) % 1114112) :: acc)
  (String.ofList (go k [])).toName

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

def fvName (k : Nat) : FVarId := ⟨Name.mkNum `_ifv k⟩

def toM? : Expr → Option ME
  | .bvar i => some (.bvar i)
  | .fvar id => match id.name with
    | .num `_ifv k => some (.fvar k)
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

def lctxOf (Γ : LCtx) : LocalContext :=
  Γ.reverse.foldl (fun lctx d => match d.value with
    | some v => lctx.mkLetDecl (fvName d.id) `x (ofM d.type) (ofM v)
    | none => lctx.mkLocalDecl (fvName d.id) `x (ofM d.type)) {}

def infoOf (ci : ConstantInfo) : Option ConstInfo := do
  let ty ← toM? ci.type
  let isPartial := match ci with
    | .defnInfo v => v.safety == .partial
    | _ => false
  let ind := match ci with
    | .inductInfo v => some ⟨v.numParams, v.numIndices, v.ctors.map nameToM⟩
    | _ => none
  return ⟨ci.levelParams.map paramCode, ty, ci.isUnsafe, isPartial, ind⟩

/-- The mirror's checker on the kernel's own oracles. `base` is a fresh-name offset above the
caller's free variables. -/
def kernelChecker (env : Environment) (base : Nat) : Checker where
  env := fun n => (env.find? (nameOfM n)).bind infoOf
  safety := .safe
  lparams := none
  natOK := fun _ => true
  whnf := fun Γ e => match Kernel.whnf env (lctxOf Γ) (ofM e) with
    | .ok r => (toM? r).getD (.const ["__oracle_failure"] [])
    | .error _ => e
  isDefEq := fun Γ _ a b => match Kernel.isDefEq env (lctxOf Γ) (ofM a) (ofM b) with
    | .ok r => r
    | .error _ => false
  fresh := fun Γ => base + Γ.length

def fuel : Nat := 100000

def kernelType? (env : Environment) (lctx : LocalContext) (e : ME) : Except String ME :=
  match Kernel.check env lctx (ofM e) with
  | .ok t => match toM? t with
    | some t => .ok t
    | none => .error "unconvertible kernel type"
  | .error _ => .error "kernel rejects"

/-! ## Random numbers -/

abbrev R := StateM UInt64

def next : R Nat := modifyGet fun (s : UInt64) =>
  let s' := s * 6364136223846793005 + 1442695040888963407
  ((s' >>> 33).toNat, s')

def pick (n : Nat) : R Nat := do return (← next) % (max n 1)

/-! ## Part A and B: real terms and their mutations -/

def size : ME → Nat
  | .app f a => size f + size a + 1
  | .lam t b | .pi t b => size t + size b + 1
  | .letE t v b => size t + size v + size b + 1
  | .mdata e | .proj _ _ e => size e + 1
  | _ => 1

/-- Replace the first application argument (preorder) by a literal. -/
partial def mutArg : ME → Option ME
  | .app f _ => some (.app f (.lit 7))
  | .lam t b => (do return .lam (← mutArg t) b) <|> (do return .lam t (← mutArg b))
  | .pi t b => (do return .pi (← mutArg t) b) <|> (do return .pi t (← mutArg b))
  | .letE t v b => (do return .letE (← mutArg t) v b) <|> (do return .letE t (← mutArg v) b) <|>
      (do return .letE t v (← mutArg b))
  | .mdata e => (mutArg e).map .mdata
  | .proj s i e => (mutArg e).map (.proj s i)
  | _ => none

/-- Replace the first lambda domain by a literal. -/
partial def mutDom : ME → Option ME
  | .lam _ b => some (.lam (.lit 0) b)
  | .app f a => (do return .app (← mutDom f) a) <|> (do return .app f (← mutDom a))
  | .pi t b => (do return .pi (← mutDom t) b) <|> (do return .pi t (← mutDom b))
  | .letE t v b => (do return .letE (← mutDom t) v b) <|> (do return .letE t (← mutDom v) b) <|>
      (do return .letE t v (← mutDom b))
  | .mdata e => (mutDom e).map .mdata
  | .proj s i e => (mutDom e).map (.proj s i)
  | _ => none

/-- Give the first constant one universe level too many. -/
partial def mutLvl : ME → Option ME
  | .const n ls => some (.const n (.zero :: ls))
  | .app f a => (do return .app (← mutLvl f) a) <|> (do return .app f (← mutLvl a))
  | .lam t b => (do return .lam (← mutLvl t) b) <|> (do return .lam t (← mutLvl b))
  | .pi t b => (do return .pi (← mutLvl t) b) <|> (do return .pi t (← mutLvl b))
  | .letE t v b => (do return .letE (← mutLvl t) v b) <|> (do return .letE t (← mutLvl v) b) <|>
      (do return .letE t v (← mutLvl b))
  | .mdata e => (mutLvl e).map .mdata
  | .proj s i e => (mutLvl e).map (.proj s i)
  | _ => none

/-- Which rules a term exercises, for the report. -/
def kinds (e : ME) (acc : Array Nat := #[0, 0, 0, 0, 0, 0, 0, 0]) : Array Nat :=
  let bump (a : Array Nat) (i : Nat) := a.set! i (a[i]! + 1)
  match e with
  | .lam t b => kinds b (kinds t (bump acc 0))
  | .pi t b => kinds b (kinds t (bump acc 1))
  | .app f a => kinds a (kinds f (bump acc 2))
  | .letE t v b => kinds b (kinds v (kinds t (bump acc 3)))
  | .proj _ _ e => kinds e (bump acc 4)
  | .lit _ => bump acc 5
  | .mdata e => kinds e (bump acc 6)
  | .sort _ => bump acc 7
  | _ => acc

structure AB where
  cases := 0
  accepted := 0
  rejectedBoth := 0
  dis := 0
  onlyDis := 0
  mutCases := 0
  mutAgree := 0
  mutDis := 0
  mutKernelRejects := 0
  onlyAcceptsIllTyped := 0
  skipped := 0
  rules : Array Nat := #[0, 0, 0, 0, 0, 0, 0, 0]

def compareCheck (env : Environment) (e : ME) : Except String ME × Option ME :=
  (kernelType? env {} e, inferF (kernelChecker env 1) fuel [] false e)

def partAB (env : Environment) : IO AB := do
  let mut names : Array Name := #[]
  for (n, ci) in env.constants.toList do
    let some idx := env.getModuleIdxFor? n | continue
    let mod := env.header.moduleNames[idx.toNat]!
    unless (`Init).isPrefixOf mod do continue
    match ci with
    | .defnInfo _ | .thmInfo _ => names := names.push n
    | _ => pure ()
  names := names.qsort Name.lt
  let mut a : AB := {}
  let mut i := 0
  for n in names do
    i := i + 1
    if i % 11 != 0 then continue
    if a.cases ≥ 700 then break
    let some ci := env.find? n | continue
    let some v := ci.value? (allowOpaque := true) | continue
    let some e := toM? v | continue
    if size e > 120 then continue
    -- string literals are not modelled: skip terms whose constants have one in their type
    unless v.getUsedConstants.all (fun c => ((env.find? c).bind (toM? ·.type)).isSome) do
      a := { a with skipped := a.skipped + 1 }
      continue
    a := { a with cases := a.cases + 1, rules := kinds e a.rules }
    let (k, m) := compareCheck env e
    let mo := inferF (kernelChecker env 1) fuel [] true e
    match k, m with
    | .ok t, some t' =>
      if t == t' then a := { a with accepted := a.accepted + 1 }
      else
        a := { a with dis := a.dis + 1 }
        if a.dis ≤ 5 then IO.println s!"disagreement on {n}\n  kernel {ofM t}\n  mirror {ofM t'}"
    | .error _, none =>
      a := { a with rejectedBoth := a.rejectedBoth + 1 }
      if a.rejectedBoth ≤ 3 then IO.println s!"both reject {n} (unsafe {ci.isUnsafe}, partial {match ci with | .defnInfo v => v.safety == DefinitionSafety.partial | _ => false})"
    | k, m =>
      a := { a with dis := a.dis + 1 }
      if a.dis ≤ 5 then
        IO.println s!"disagreement on {n}: kernel {match k with | .ok t => toString (ofM t) | .error s => s}, mirror {m.map ofM}"
    if let some t' := m then
      if mo != some t' then
        a := { a with onlyDis := a.onlyDis + 1 }
        if a.onlyDis ≤ 5 then IO.println s!"infer-only differs on {n}: {mo.map ofM} vs {ofM t'}"
    for mut? in [mutArg e, mutDom e, mutLvl e] do
      let some e' := mut? | continue
      a := { a with mutCases := a.mutCases + 1 }
      let (k', m') := compareCheck env e'
      let agree := match k', m' with
        | .ok t, some t' => t == t'
        | .error _, none => true
        | _, _ => false
      if agree then a := { a with mutAgree := a.mutAgree + 1 }
      else
        a := { a with mutDis := a.mutDis + 1 }
        if a.mutDis ≤ 5 then
          IO.println s!"mutant disagreement from {n}: {ofM e'}\n  kernel {match k' with | .ok t => toString (ofM t) | .error s => s}\n  mirror {m'.map ofM}"
      if let .error _ := k' then
        a := { a with mutKernelRejects := a.mutKernelRejects + 1 }
        if (inferF (kernelChecker env 1) fuel [] true e').isSome then
          a := { a with onlyAcceptsIllTyped := a.onlyAcceptsIllTyped + 1 }
  return a

/-! ## Part C: universes of Pi telescopes -/

def randLevel : R ML := do
  let u : ML := .param (paramCode `u)
  let v : ML := .param (paramCode `v)
  match ← pick 9 with
  | 0 => return .zero
  | 1 => return .succ .zero
  | 2 => return u
  | 3 => return v
  | 4 => return .succ u
  | 5 => return .max u v
  | 6 => return .imax u v
  | 7 => return .imax (.succ .zero) v
  | _ => return .max (.succ .zero) u

structure CC where
  cases := 0
  dis := 0
  maxCaught := 0
  imaxNodes := 0

def partC (env : Environment) : IO CC := do
  let mut c : CC := {}
  let mut s : UInt64 := 7
  for _ in [0:1500] do
    let ((e, us, body), s') := (do
      let k := (← pick 4) + 1
      let mut ls : List ML := []
      for _ in [0:k] do ls := ls ++ [← randLevel]
      let useVar := (← pick 2) = 0
      let j ← pick k
      let lb ← randLevel
      -- the body: a sort, or the bound variable of binder j (a type of sort ls[j])
      let b : ME := if useVar then .bvar (k - 1 - j) else .sort lb
      let bodyLvl : ML := if useVar then ls[j]! else .succ lb
      let e := ls.foldr (fun l acc => Formalization.Kernel.Expr.Expr.pi (.sort l) acc) b
      return (e, ls.map Formalization.Kernel.Level.Level.succ, bodyLvl) : R _).run s
    s := s'
    c := { c with cases := c.cases + 1 }
    let k := kernelType? env {} e
    let m := inferF (kernelChecker env 1) fuel [] false e
    match k, m with
    | .ok t, some t' =>
      if t != t' then
        c := { c with dis := c.dis + 1 }
        if c.dis ≤ 5 then IO.println s!"universe disagreement on {ofM e}\n  kernel {ofM t}\n  mirror {ofM t'}"
      let wrong : ME := .sort (us.foldr Formalization.Kernel.LevelGeq.mkMax2 body)
      if wrong != t then c := { c with maxCaught := c.maxCaught + 1 }
      if toString (ofM t) |>.contains "imax" then c := { c with imaxNodes := c.imaxNodes + 1 }
    | _, _ =>
      c := { c with dis := c.dis + 1 }
      if c.dis ≤ 5 then IO.println s!"universe disagreement (rejection) on {ofM e}"
  return c

/-! ## Part D: the infer-only path, through proof irrelevance -/

structure DD where
  cases := 0
  checkDis := 0
  rejected := 0
  irrelDis := 0
  inferOnlyP := 0

def dCtx : LCtx :=
  let P : ME := .fvar 0
  let Q : ME := .fvar 1
  [⟨6, .pi (.const ["Nat"] []) (.app (.app (.const ["And"] []) P) P), none⟩,
   ⟨5, .pi (.const ["Nat"] []) P, none⟩,
   ⟨4, .pi P P, none⟩,
   ⟨3, Q, none⟩,
   ⟨2, P, none⟩,
   ⟨1, .sort .zero, none⟩,
   ⟨0, .sort .zero, none⟩]

/-- Junk arguments: wrong type, not a term, or an unknown constant. -/
def junk : R ME := do
  match ← pick 6 with
  | 0 => return .lit (← pick 10)
  | 1 => return .const ["Bool", "true"] []
  | 2 => return .const ["Nat"] []
  | 3 => return .const ["doesNotExist"] []
  | 4 => return .sort .zero
  | _ => return .fvar 3

/-- An ill-typed term whose infer-only type is `P`, mostly. -/
partial def badP (d : Nat) : R ME := do
  match ← pick (if d = 0 then 3 else 5) with
  | 0 => return .app (.fvar 4) (← junk)
  | 1 => return .app (.fvar 5) (← junk)
  | 2 => return .proj ["And"] (← pick 2) (.app (.fvar 6) (← junk))
  | 3 => return .app (.fvar 4) (← badP (d - 1))
  | _ => return .mdata (← badP (d - 1))

def partD (env : Environment) : IO DD := do
  let lctx := lctxOf dCtx
  let mut d : DD := {}
  let mut s : UInt64 := 11
  for _ in [0:600] do
    let (t, s') := (badP 2).run s
    s := s'
    d := { d with cases := d.cases + 1 }
    let C := kernelChecker env 100
    -- checking mode: the kernel and the mirror agree (most of these are ill-typed)
    let kc := Kernel.check env lctx (ofM t)
    let mc := inferF C fuel dCtx false t
    let agree := match kc, mc with
      | .error _, none => true
      | .ok k, some m => toM? k == some m
      | _, _ => false
    if let .error _ := kc then d := { d with rejected := d.rejected + 1 }
    unless agree do
      d := { d with checkDis := d.checkDis + 1 }
      if d.checkDis ≤ 5 then IO.println s!"check disagreement on {ofM t}: mirror {mc.map ofM}"
    -- infer-only mode: the mirror's type against proof irrelevance
    let mo := inferF C fuel dCtx true t
    let isP := mo == some (.fvar 0)
    if isP then d := { d with inferOnlyP := d.inferOnlyP + 1 }
    let kp := Kernel.isDefEq env lctx (ofM t) (.fvar (fvName 2))
    let kq := Kernel.isDefEq env lctx (ofM t) (.fvar (fvName 3))
    let ok := match kp, kq with
      | .ok bp, .ok bq => bp == isP && !bq
      | _, _ => false
    unless ok do
      d := { d with irrelDis := d.irrelDis + 1 }
      if d.irrelDis ≤ 5 then
        IO.println s!"proof-irrelevance disagreement on {ofM t}: mirror infer-only {mo.map ofM}, kernel t =?= hp {repr (kp.toOption)}, t =?= hq {repr (kq.toOption)}"
  return d

/-! ## Part E: generated terms with `let`, lambdas, beta redexes and projections -/

inductive Ty where
  | nat | bool | prod
  deriving Inhabited

def tyE : Ty → ME
  | .nat => .const ["Nat"] []
  | .bool => .const ["Bool"] []
  | .prod => .app (.app (.const ["Prod"] [.zero, .zero]) (.const ["Nat"] [])) (.const ["Bool"] [])

def tyEq : Ty → Ty → Bool
  | .nat, .nat | .bool, .bool | .prod, .prod => true
  | _, _ => false

def randTy : R Ty := do
  match ← pick 3 with
  | 0 => return .nat
  | 1 => return .bool
  | _ => return .prod

/-- A term of type `ty` over bound variables of types `ctx` (innermost first), with a small chance
of a deliberate type error at each node. -/
partial def genT (ctx : List Ty) (ty : Ty) (d : Nat) : R ME := do
  if (← pick 25) = 0 then
    -- a type error: a term of another type, or a type where a term is expected
    match ← pick 3 with
    | 0 => return .lit 5
    | 1 => return .const ["Bool", "false"] []
    | _ => return tyE ty
  let vars := (List.range ctx.length).filter fun i => tyEq ctx[i]! ty
  match ← pick (if d = 0 then 2 else 7) with
  | 0 =>
    if !vars.isEmpty && (← pick 2) = 0 then return .bvar vars[← pick vars.length]!
    match ty with
    | .nat => if (← pick 2) = 0 then return .lit (← pick 100) else return .const ["Nat", "zero"] []
    | .bool => return .const [if (← pick 2) = 0 then "Bool" else "Bool", if (← pick 2) = 0 then "true" else "false"] []
    | .prod => return .app (.app (.app (.app (.const ["Prod", "mk"] [.zero, .zero]) (tyE .nat)) (tyE .bool))
        (.lit (← pick 9))) (.const ["Bool", "true"] [])
  | 1 =>
    match ty with
    | .nat => return .app (.const ["Nat", "succ"] []) (← genT ctx .nat (d - 1))
    | .bool => return .proj ["Prod"] 1 (← genT ctx .prod (d - 1))
    | .prod => return .app (.app (.app (.app (.const ["Prod", "mk"] [.zero, .zero]) (tyE .nat)) (tyE .bool))
        (← genT ctx .nat (d - 1))) (← genT ctx .bool (d - 1))
  | 2 | 3 =>
    let t ← randTy
    return .letE (tyE t) (← genT ctx t (d - 1)) (← genT (t :: ctx) ty (d - 1))
  | 4 =>
    let t ← randTy
    return .app (.lam (tyE t) (← genT (t :: ctx) ty (d - 1))) (← genT ctx t (d - 1))
  | 5 =>
    match ty with
    | .nat => return .proj ["Prod"] 0 (← genT ctx .prod (d - 1))
    | _ => return .mdata (← genT ctx ty (d - 1))
  | _ => return .mdata (← genT ctx ty (d - 1))

/-- A closed term: a telescope of lambdas (or a `Pi` of the types, as a type) around a body. -/
def genTop : R ME := do
  let k ← pick 3
  let mut ctx : List Ty := []
  let mut tys : List Ty := []
  for _ in [0:k] do
    let t ← randTy
    ctx := t :: ctx
    tys := tys ++ [t]
  let b ← genT ctx (← randTy) 3
  if (← pick 8) = 0 then
    -- a `let` the type depends on: `let α : Type := T; λ (x : α), x`, typed `let α := T; α → α`
    let t ← randTy
    let body : ME := if (← pick 2) = 0 then .lam (.bvar 0) (.bvar 0) else .lam (.bvar 0) b
    return .letE (.sort (.succ .zero)) (tyE t) body
  if (← pick 6) = 0 then
    return tys.foldr (fun t acc => .pi (tyE t) acc) (tyE (← randTy))
  return tys.foldr (fun t acc => .lam (tyE t) acc) b

structure EE where
  cases := 0
  accepted := 0
  rejected := 0
  dis := 0
  onlyDis := 0
  onlyIll := 0
  letTypes := 0

def partE (env : Environment) : IO EE := do
  let mut e : EE := {}
  let mut s : UInt64 := 23
  for _ in [0:1500] do
    let (t, s') := genTop.run s
    s := s'
    e := { e with cases := e.cases + 1 }
    let C := kernelChecker env 1
    let k := kernelType? env {} t
    let m := inferF C fuel [] false t
    let mo := inferF C fuel [] true t
    match k, m with
    | .ok ty, some ty' =>
      if ty == ty' then
        e := { e with accepted := e.accepted + 1 }
        if toString (ofM ty) |>.contains "let" then e := { e with letTypes := e.letTypes + 1 }
      else
        e := { e with dis := e.dis + 1 }
        if e.dis ≤ 5 then IO.println s!"disagreement on {ofM t}\n  kernel {ofM ty}\n  mirror {ofM ty'}"
      if mo != some ty' then e := { e with onlyDis := e.onlyDis + 1 }
    | .error _, none =>
      e := { e with rejected := e.rejected + 1 }
      if mo.isSome then e := { e with onlyIll := e.onlyIll + 1 }
    | _, _ =>
      e := { e with dis := e.dis + 1 }
      if e.dis ≤ 5 then IO.println s!"disagreement on {ofM t}: kernel {match k with | .ok t => toString (ofM t) | .error s => s}, mirror {m.map ofM}"
  return e

#eval show CoreM Unit from do
  let env ← getEnv
  let t0 ← IO.monoMsNow
  let a ← partAB env
  IO.println s!"part A: {a.cases} Init values ({a.skipped} skipped for string literals in a constant's type; lam {a.rules[0]!}, pi {a.rules[1]!}, app {a.rules[2]!}, let {a.rules[3]!}, proj {a.rules[4]!}, lit {a.rules[5]!}, mdata {a.rules[6]!}, sort {a.rules[7]!}); both accept, same type {a.accepted}; both reject {a.rejectedBoth}; check disagreements {a.dis}; infer-only differs from check {a.onlyDis}"
  IO.println s!"part B: {a.mutCases} mutants; kernel rejects {a.mutKernelRejects}; agree {a.mutAgree}; mutant disagreements {a.mutDis}; infer-only answers on kernel-rejected mutants {a.onlyAcceptsIllTyped}"
  let t1 ← IO.monoMsNow
  let c ← partC env
  IO.println s!"part C: {c.cases} Pi telescopes over sorts ({c.imaxNodes} kernel types keep an imax); universe disagreements {c.dis}; a max fold caught {c.maxCaught}"
  let d ← partD env
  IO.println s!"part D: {d.cases} terms, kernel rejects {d.rejected}; check disagreements {d.checkDis}; infer-only type P {d.inferOnlyP}; proof-irrelevance disagreements {d.irrelDis}"
  let e ← partE env
  IO.println s!"part E: {e.cases} generated terms; both accept, same type {e.accepted} ({e.letTypes} types keep a let); both reject {e.rejected}; disagreements {e.dis}; infer-only differs from check {e.onlyDis}; infer-only answers on rejected terms {e.onlyIll}"
  let t2 ← IO.monoMsNow
  IO.println s!"infer disagreements {a.dis + a.onlyDis + a.mutDis + c.dis + d.checkDis + d.irrelDis + e.dis + e.onlyDis}; time A+B {t1 - t0} ms, C+D+E {t2 - t1} ms"
