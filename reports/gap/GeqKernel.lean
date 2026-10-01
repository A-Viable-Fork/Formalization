import Lean
open Lean Meta
set_option Elab.async false
def u : Level := .param `u
def lit3 : Level := .succ (.succ (.succ .zero))
/-- inductive T.{u} (X : Sort F) : Sort R | mk : X → T X ; accepted iff is_geq(R, F) (R never zero). -/
def tryInd (nm : Name) (R F : Level) : MetaM Unit := do
  let X := mkSort F
  let ty := mkForall `X .default X (mkSort R)
  let ctorTy := mkForall `X .default X (mkForall `x .default (.bvar 0) (mkApp (mkConst nm [u]) (.bvar 1)))
  let decl := Declaration.inductDecl [`u] 1 [{ name := nm, type := ty, ctors := [{ name := nm ++ `mk, type := ctorTy }] }] false
  try addDecl decl; IO.println s!"{nm}: accepted (R = {R}, F = {F})"
  catch e => IO.println s!"{nm}: rejected (R = {R}, F = {F}): {(← e.toMessageData.toString).take 120}"
#eval do
  tryInd `GeqA (.imax u lit3) (.max u lit3)
  tryInd `GeqB (.max u lit3) (.imax u lit3)
  tryInd `GeqC (.max lit3 u) (.max u lit3)
