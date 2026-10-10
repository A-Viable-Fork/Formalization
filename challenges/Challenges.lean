/-
Trusted challenges for every theorem a proved node of the trusted-base map names
(trusted-base/nodes.js, field `lean`; TRUSTED-BASE.md, TB-PIPELINE).

Each module restates, by hand, the theorems of one closed-library module with `sorry` proofs,
together with the definitions their statements mention. Names, namespaces and universe parameter
names are the solution's, because comparator matches by full name. Definitions are written out
in full and are never listed as definition holes, so comparator compares each one, and its whole
transitive closure, against the solution's (TB-COMPARATOR).

How it is used (scripts/gold.sh; CI job "challenge"): this directory alone is copied out of a
git checkout into an empty directory, built there with its own .lake, and exported with
`leanexport`. `lake comparator --challenge-from-export` then judges the real project against that
export. Nothing the solution controls (its lakefile, sources or .lake) reaches the export.

A change here is a change to what the repository claims. Review it as such.
-/
import Challenges.Kernel.Level
import Challenges.Kernel.LevelGeq
import Challenges.Kernel.LevelNormalize
import Challenges.Kernel.LevelInst
import Challenges.Kernel.IsProp
import Challenges.Kernel.Expr
import Challenges.Kernel.DefEqCache
import Challenges.Kernel.NestedGuard
import Challenges.Kernel.LevelEquivDecide
import Challenges.Kernel.InductiveElim
import Challenges.Kernel.InductiveUniform
import Challenges.Kernel.InductiveNested
import Challenges.Kernel.LevelData
import Challenges.Kernel.ExprData
import Challenges.Kernel.LevelAdditive
import Challenges.Kernel.NatLit
import Challenges.Kernel.FVarCache
import Challenges.Kernel.RecReduce
import Challenges.Kernel.Whnf
import Challenges.Kernel.DeBruijn
import Challenges.Kernel.DefEq
import Challenges.Kernel.Infer
import Challenges.Kernel.InductivePositivity
import Challenges.Kernel.Env
import Challenges.Kernel.RecBuild
import Challenges.Kernel.RecBuildProof
