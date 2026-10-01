import Lean
open Lean
def u : Level := .param `u
def lit3 : Level := .succ (.succ (.succ .zero))
#eval (Level.imax u lit3).normalize
#eval (Level.max u lit3).normalize
#eval Level.isEquiv (.imax u lit3) (.max u lit3)
