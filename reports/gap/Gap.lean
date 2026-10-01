import Lean
open Lean Meta
set_option Elab.async false
def u : Level := .param `u
def lit3 : Level := .succ (.succ (.succ .zero))
def mk (nm : Name) (dom arg : Level) : MetaM Unit := do
  let fTy := mkForall `_ .default (mkSort dom) (mkSort .zero)
  let ty := mkForall `f .default fTy (mkForall `X .default (mkSort arg) (mkSort .zero))
  let val := mkLambda `f .default fTy (mkLambda `X .default (mkSort arg) (mkApp (.bvar 1) (.bvar 0)))
  withOptions (fun o => o.setBool `debug.skipKernelTC true) do
    addDecl (.defnDecl (mkDefinitionValEx nm [`u] ty val .opaque .safe [nm]))
run_meta mk `gapMaxImax (.max u lit3) (.imax u lit3)
