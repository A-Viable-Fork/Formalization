import Mathlib
open Lean

/-! Trust-surface census of the environment `import Mathlib` builds: per package, declarations,
axioms declared, unsafe / partial / opaque constants, `implemented_by` and `extern` attributes,
and every theorem or definition whose axiom closure leaves {propext, Classical.choice, Quot.sound}. -/

def pkgOf (env : Environment) (n : Name) : String :=
  match env.getModuleIdxFor? n with
  | some idx => (env.header.moduleNames[idx.toNat]!).getRoot.toString
  | none => "<current>"

partial def axiomsOf (env : Environment) (memo : IO.Ref (Std.HashMap Name (Array Name))) (n : Name) :
    IO (Array Name) := do
  if let some a := (← memo.get)[n]? then return a
  memo.modify (·.insert n #[])  -- cycle guard
  let some ci := env.find? n | return #[]
  let mut acc : Std.HashSet Name := {}
  if ci matches .axiomInfo _ then acc := acc.insert n
  let refs := ci.type.getUsedConstants ++ (ci.value?.map (·.getUsedConstants)).getD #[]
  for r in refs do
    for a in (← axiomsOf env memo r) do acc := acc.insert a
  let arr := acc.toArray.qsort Name.lt
  memo.modify (·.insert n arr)
  return arr

unsafe def main : IO Unit := do
  enableInitializersExecution
  initSearchPath (← findSysroot)
  let env ← importModules #[{module := `Mathlib}] {} (trustLevel := 0) (loadExts := true)
  let std : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut decls : Std.HashMap String Nat := {}
  let mut unsafeC : Std.HashMap String Nat := {}
  let mut partialC : Std.HashMap String Nat := {}
  let mut implBy : Std.HashMap String Nat := {}
  let mut externC : Std.HashMap String Nat := {}
  let mut axiomsDecl : Array (String × Name) := #[]
  for (n, ci) in env.constants.toList do
    let p := pkgOf env n
    decls := decls.insert p (decls.getD p 0 + 1)
    if ci.isUnsafe then unsafeC := unsafeC.insert p (unsafeC.getD p 0 + 1)
    if ci.isPartial then partialC := partialC.insert p (partialC.getD p 0 + 1)
    if (Compiler.implementedByAttr.getParam? env n).isSome then implBy := implBy.insert p (implBy.getD p 0 + 1)
    if isExtern env n then externC := externC.insert p (externC.getD p 0 + 1)
    if ci matches .axiomInfo _ then axiomsDecl := axiomsDecl.push (p, n)
  IO.println s!"constants total: {env.constants.toList.length}"
  IO.println s!"modules: {env.header.moduleNames.size}"
  for (p, k) in decls.toList do
    IO.println s!"pkg {p}: decls {k} unsafe {unsafeC.getD p 0} partial {partialC.getD p 0} implemented_by {implBy.getD p 0} extern {externC.getD p 0}"
  IO.println s!"axioms declared: {axiomsDecl.size}"
  for (p, n) in axiomsDecl do IO.println s!"  axiom {p} {n}"
  -- axiom closure of every safe theorem/definition in non-core packages
  let memo ← IO.mkRef ({} : Std.HashMap Name (Array Name))
  let mut nonstd : Std.HashMap Name Nat := {}
  let mut examples : Std.HashMap Name (Array Name) := {}
  let mut checked := 0
  for (n, ci) in env.constants.toList do
    let p := pkgOf env n
    if p == "Init" || p == "Std" || p == "Lean" || p == "Lake" then continue
    if ci.isUnsafe then continue
    match ci with
    | .thmInfo _ | .defnInfo _ =>
      checked := checked + 1
      for a in (← axiomsOf env memo n) do
        unless std.contains a do
          nonstd := nonstd.insert a (nonstd.getD a 0 + 1)
          let ex := examples.getD a #[]
          if ex.size < 5 then examples := examples.insert a (ex.push n)
    | _ => pure ()
  IO.println s!"safe theorems+definitions outside core checked: {checked}"
  for (a, k) in nonstd.toList do
    IO.println s!"  nonstandard axiom {a}: {k} decls, e.g. {examples.getD a #[]}"
