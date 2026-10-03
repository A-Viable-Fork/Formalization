import Lean
import Formalization
/-!
Kernel-exposure guard for the closed library (reports/2026-10-02-omega-free-test.md).
`omega` puts `Nat.gcd` on literals (evaluated by the kernel through GMP) and the nested-inductive
module (through `LawfulGetElem`'s auto-param and `Lean.Syntax`) into a proof's kernel trusted base.
The closed library is written to avoid both, including the automatic termination proofs and the
core lemmas `simp` can reach; this fails if any theorem's dependency closure regains one of them.
-/
open Lean

partial def closure (env : Environment) (root : Name) : Std.HashSet Name := Id.run do
  let mut seen : Std.HashSet Name := {}
  let mut stack := #[root]
  while !stack.isEmpty do
    let c := stack.back!
    stack := stack.pop
    if seen.contains c then continue
    seen := seen.insert c
    let some ci := env.find? c | continue
    let mut deps := ci.type.getUsedConstants ++
      ((ci.value? (allowOpaque := true)).map (·.getUsedConstants)).getD #[]
    match ci with
    | .inductInfo v => deps := deps ++ v.ctors.toArray
    | .ctorInfo v => deps := deps.push v.induct
    | _ => pure ()
    for d in deps do
      unless seen.contains d do stack := stack.push d
  return seen

def forbidden (n : Name) : Bool :=
  (`Lean.Omega).isPrefixOf n || n == `Lean.Syntax || n == `Nat.gcd || n == `LawfulGetElem

/-- Theorems about the kernel's `Nat.gcd` extension (Formalization/Kernel/NatLit.lean) must name
`Nat.gcd`. They are exempt from that one entry, and only while no application of `Nat.gcd` in
their closure has two closed arguments, the case the kernel would evaluate through GMP. -/
def gcdSubject (n : Name) : Bool := (`Formalization.Kernel.NatLit).isPrefixOf n

def closedGcdApp (e : Lean.Expr) : Bool :=
  (e.find? fun s => s.isAppOfArity ``Nat.gcd 2 &&
    s.getAppArgs.all fun a => !a.hasLooseBVars && !a.hasFVar && !a.hasMVar).isSome

def closedGcdIn (env : Environment) (cl : Std.HashSet Name) : List Name :=
  cl.toList.filter fun c => match env.find? c with
    | some ci => closedGcdApp ci.type || ((ci.value? (allowOpaque := true)).map closedGcdApp).getD false
    | none => false

#eval show CoreM Unit from do
  let env ← getEnv
  let mut checked := 0
  let mut bad := 0
  for (c, ci) in env.constants.toList do
    let .thmInfo _ := ci | continue
    unless (`Formalization).isPrefixOf c && !c.isInternal do continue
    checked := checked + 1
    let cl := closure env c
    let mut hits := cl.toList.filter forbidden
    if gcdSubject c then
      hits := hits.filter (· != ``Nat.gcd) ++ closedGcdIn env cl
    unless hits.isEmpty do
      bad := bad + 1
      IO.println s!"exposed: {c} via {hits.take 3}"
  IO.println s!"checked {checked}, exposed {bad}"
