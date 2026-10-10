/-
Closed library: every declaration here passes `lake check --paranoid` with only
propext, Quot.sound and Classical.choice (CONTRACT.md).
-/
import Formalization.Basic
import Formalization.Kernel.Level
import Formalization.Kernel.LevelGeq
import Formalization.Kernel.LevelNormalize
import Formalization.Kernel.LevelEquivDecide
import Formalization.Kernel.LevelInst
import Formalization.Kernel.IsProp
import Formalization.Kernel.Expr
import Formalization.Kernel.DefEqCache
import Formalization.Kernel.NestedGuard
import Formalization.Kernel.InductiveElim
import Formalization.Kernel.InductiveUniform
import Formalization.Kernel.InductiveNested
import Formalization.Kernel.LevelData
import Formalization.Kernel.ExprData
import Formalization.Kernel.LevelAdditive
import Formalization.Kernel.NatLit
import Formalization.Kernel.FVarCache
import Formalization.Kernel.RecReduce
import Formalization.Kernel.Whnf
import Formalization.Kernel.DeBruijn
import Formalization.Kernel.DefEq
import Formalization.Kernel.Infer
import Formalization.Kernel.InductivePositivity
import Formalization.Kernel.Env
import Formalization.Kernel.RecBuild
import Formalization.Kernel.RecBuildProof
