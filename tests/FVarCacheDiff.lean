import Lean
import Formalization.Kernel.FVarCache
/-!
Observational test of fresh-name generation in the compiled kernel
(Formalization/Kernel/FVarCache.lean; reports/2026-10-03-fvar-cache.md).

The kernel's caches are private to a checker, so no entry point shows them. The names it draws
do show: a type error raised inside binders carries the checker's local context
(`KernelException.appTypeMismatch`), whose free variables are the names `name_generator::next`
returned. Each declaration below opens `a` binders in its type and a chain of binders in its
value, then fails on `Nat.succ x` with `x` not a `Nat`. A predictor states which names the
value's binders get:

* the names come from `kernelName` (`_kernel_fresh.0`, `.1`, ...), restarted for every checker;
* a safe definition and an opaque check type and value with one checker, so the value starts
  after the `a` names of the type; an unsafe definition checks the value with a second checker
  (start 0); a theorem also runs `is_prop` on the type, whose inference cache (`infer_only`) is
  separate from `check`'s, so the value starts at `2a`;
* a domain `(fun y : Type => y) Prop` or `(fun y : Prop => y) x_j` draws one name when its inner
  lambda is inferred, restored at once and never reused; the lambda is a closed subterm, so the
  second time it is met (in any such domain, whatever `x_j`) the cache answers and nothing is
  drawn.

Wrong predictors, each caught: names reused after a scope closes, no cache, one start for every
declaration kind, one generator for all declarations. Inductive declarations put the
`_ind_fresh` parameters and the checker's `_kernel_fresh` names in one context; every observed
context must have distinct names.
-/
open Lean

def kf (i : Nat) : Name := .num (.str .anonymous "_kernel_fresh") i

def ctxNames (lctx : LocalContext) : List Name :=
  lctx.decls.toList.filterMap (·.map (·.fvarId.name))

def observe (env : Kernel.Environment) (d : Declaration) : Option (List Name) :=
  match env.addDecl {} d with
  | .error (.appTypeMismatch _ lctx _ _ _) => some (ctxNames lctx)
  | _ => none

def prop : Expr := .sort 0
def d1 : Expr := .app (.lam `y (.sort 1) (.bvar 0) .default) prop
def d2 (x : Expr) : Expr := .app (.lam `y prop (.bvar 0) .default) x

/-- Binder codes: 0 `fun x : Prop`, 1 `fun x : (fun y : Type => y) Prop`, 2 `let z : Prop := True`,
`3 + j` `fun x : (fun y : Prop => y) x_j`. -/
def build (bs : List Nat) : Expr :=
  let rec go (i : Nat) : List Nat → Expr
    | [] => .app (.const ``Nat.succ []) (.bvar 0)
    | b :: rest =>
      let dom : Expr := if b = 0 then prop else if b = 1 then d1 else if b = 2 then prop
        else d2 (.bvar (i - 1 - (b - 3)))
      if b = 2 then .letE `z prop (.const ``True []) (go (i + 1) rest) false
      else .lam `x dom (go (i + 1) rest) .default
  go 0 bs

structure Mirror where
  rewind : Bool := false   -- names drawn inside a closed scope are reused
  noCache : Bool := false  -- every domain is inferred again
  oneStart : Bool := false -- the value always starts after the type's names
  global : Bool := false   -- one generator for all declarations

/-- Predicted names of the value's binders, and the counter after the declaration. -/
def predict (m : Mirror) (start : Nat) (bs : List Nat) : List Nat × Nat := Id.run do
  let mut c := start
  let mut seen : List Nat := []
  let mut out : List Nat := []
  for b in bs do
    if b = 1 || b ≥ 3 then
      -- the name is drawn by the inner lambda, a cached subterm shared by every `d2 x_j`
      let key := if b = 1 then 1 else 3
      if m.noCache || !seen.contains key then
        seen := key :: seen
        unless m.rewind do c := c + 1
    out := out ++ [c]
    c := c + 1
  return (out, c)

/-- kinds: 0 safe def, 1 unsafe def, 2 opaque, 3 theorem. -/
def startOf (m : Mirror) (kind a : Nat) : Nat :=
  if m.oneStart then a else if kind = 1 then 0 else if kind = 3 then 2 * a else a

def mkDecl (kind a : Nat) (n : Name) (v : Expr) : Declaration :=
  let rec pis : Nat → Expr → Expr
    | 0, e => e
    | k + 1, e => .forallE `t prop (pis k e) .default
  let ty := pis a (.const ``Nat [])
  match kind with
  | 0 => .defnDecl { name := n, levelParams := [], type := ty, value := v, hints := .opaque,
                     safety := .safe, all := [n] }
  | 1 => .defnDecl { name := n, levelParams := [], type := ty, value := v, hints := .opaque,
                     safety := .unsafe, all := [n] }
  | 2 => .opaqueDecl { name := n, levelParams := [], type := ty, value := v, isUnsafe := false,
                       all := [n] }
  | _ => .thmDecl { name := n, levelParams := [], type := pis a (.const ``True []), value := v,
                    all := [n] }

/-- Valid binder sequences: `3 + j` only over a binder `j` whose type is a sort (codes 0 to 2). -/
def seqs : Nat → List (List Nat)
  | 0 => [[]]
  | n + 1 => (seqs n).flatMap fun s =>
      let ext := [0, 1, 2] ++ ((List.range s.length).filter (fun j => s[j]! ≤ 2)).map (· + 3)
      ext.map (s ++ [·])

def pisP : Nat → Expr → Expr
  | 0, e => e
  | k + 1, e => .forallE `p prop (pisP k e) .default

/-- `f` Prop fields, then a field `h : Nat.succ g_0`-style mismatch, then the result `I params`. -/
def indFields (n : Name) (p f : Nat) : Nat → Expr
  | 0 => .forallE `h (.app (.const ``Nat.succ []) (.bvar 0)) (mkAppN (.const n [])
           ((List.range p).reverse.map (fun i => Expr.bvar (i + f + 1))).toArray) .default
  | k + 1 => .forallE `g prop (indFields n p f k) .default

def runAll : CoreM Unit := do
  let env := (← getEnv).toKernelEnv
  let corpus := ((List.range 4).flatMap fun n => seqs (n + 1))
  let mirrors : List (String × Mirror) :=
    [("reuse after scope", { rewind := true }), ("no cache", { noCache := true }),
     ("one start", { oneStart := true }), ("one generator", { global := true })]
  let mut decls := 0
  let mut bad := 0
  let mut unobserved := 0
  let mut names : Std.HashSet Name := {}
  let mut caught : Array Nat := mirrors.toArray.map fun _ => 0
  let mut globalCtr := 0
  let mut idx := 0
  for bs in corpus do
    for kind in [0, 1, 2, 3] do
      for a in [0, 1, 2] do
        idx := idx + 1
        let some obs := observe env (mkDecl kind a (Name.mkSimple s!"FVC{idx}") (build bs))
          | unobserved := unobserved + 1
        decls := decls + 1
        for x in obs do names := names.insert x
        let want := (predict {} (startOf {} kind a) bs).1.map kf
        if obs != want then
          bad := bad + 1
          if bad ≤ 5 then IO.println s!"disagreement: kind {kind} a {a} {bs}: {obs} vs {want}"
        let mut i := 0
        for (_, m) in mirrors do
          let st := if m.global then globalCtr + startOf m kind a else startOf m kind a
          if (predict m st bs).1.map kf != obs then caught := caught.modify i (· + 1)
          i := i + 1
        globalCtr := globalCtr + (predict {} (startOf {} kind a) bs).2
  IO.println s!"declarations {decls}, unobserved {unobserved}, distinct names {names.size}, disagreements {bad}"
  let mut i := 0
  for (s, _) in mirrors do
    IO.println s!"wrong mirror caught: {s} {caught[i]!}"
    i := i + 1
  -- the mirror's names are the kernel's
  let mirrorOk := (List.range 6).all fun j =>
    Formalization.Kernel.FVarCache.kernelName j = [Sum.inl "_kernel_fresh", Sum.inr j]
  IO.println s!"kernelName matches _kernel_fresh.j for j < 6: {mirrorOk}"
  -- inductive declarations: `_ind_fresh` parameters and `_kernel_fresh` names in one context
  let mut indCtx := 0
  let mut indMixed := 0
  let mut indDup := 0
  for p in [1, 2, 3] do
    for f in [0, 1, 2] do
      let n := Name.mkSimple s!"FVCI{p}_{f}"
      let indTy := pisP p (.sort 1)
      let ctorTy := pisP p (indFields n p f f)
      let ind : InductiveType := { name := n, type := indTy, ctors := [{ name := n ++ `mk, type := ctorTy }] }
      match env.addDecl {} (.inductDecl [] p [ind] false) with
      | .error (.appTypeMismatch _ lctx _ _ _) =>
        let ns := ctxNames lctx
        indCtx := indCtx + 1
        if ns.any (fun x => x.getRoot == `_ind_fresh) && ns.any (fun x => x.getRoot == `_kernel_fresh) then
          indMixed := indMixed + 1
        if ns.eraseDups.length != ns.length then indDup := indDup + 1
      | _ => pure ()
  IO.println s!"inductive contexts {indCtx}, with both prefixes {indMixed}, with a repeated name {indDup}"

#eval runAll
