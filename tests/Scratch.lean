import Lean
open Lean
#check @Lean.Kernel.Environment.addDecl
#check @Lean.Environment.toKernelEnv
#check @Lean.Kernel.Exception.declHasMVars
#check @Lean.Kernel.Exception.declHasFVars
#check @Lean.Expr.eqv
#check @Lean.Expr.equal
#check @Lean.Expr.data
#check @Lean.Expr.Data.looseBVarRange
#check @Lean.Expr.approxDepth
#check @Lean.Expr.looseBVarRange
#print Lean.FVarId
#check (inferInstance : Hashable FVarId)
