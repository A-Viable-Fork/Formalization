/-
Probe, not in CI: `infer_proj` (type_checker.cpp 247-298) instantiates the constructor's type at
the levels of the structure as they occur in the projected term's type, and
`instantiate_type_lparams` (instantiate.cpp 248-254) answers a level-count mismatch with
`lean_internal_panic`, which ends the process.

The count is checked only by `infer_constant`. Checking mode checks every binder domain before
opening it, so a projection never sees a structure with the wrong number of levels, and
`Kernel.check` rejects the term below. Infer-only mode does not check binder domains
(`lamStepOnly`, Formalization/Kernel/Infer.lean), and `is_def_eq` infers in that mode in its
proof-irrelevance step, before anything has checked the term. So `Kernel.isDefEq` on
`fun (h : Prod.{0} Nat Nat) => h.1`, where `Prod` takes two levels, aborts the process. So does
`Kernel.check` of `h.1` with a caller-built local context declaring that `h`. The declaration
paths hand `is_def_eq` only checked terms and their reducts, so this is reachable through the
API, not through a declaration: hardening, not soundness, like tests/CheapBetaLooseProbe.lean.

Run: `lake env lean tests/InferProjPanicProbe.lean; echo $?` (expected: "rejected", then
`INTERNAL PANIC: #universes mismatch at instantiateTypeLevelParams` and exit 1; "after" is never
printed).
-/
import Lean
open Lean

def term : Expr :=
  let ty := mkApp2 (.const ``Prod [Level.zero]) (.const ``Nat []) (.const ``Nat [])
  .lam `h ty (.proj ``Prod 0 (.bvar 0)) .default

#eval show CoreM Unit from do
  match Kernel.check (← getEnv) {} term with
  | .ok r => IO.println s!"Kernel.check: accepted, {r}"
  | .error _ => IO.println "Kernel.check: rejected"

#eval show CoreM Unit from do
  match Kernel.isDefEq (← getEnv) {} term (.const ``Nat.zero []) with
  | .ok b => IO.println s!"Kernel.isDefEq: {b}"
  | .error _ => IO.println "Kernel.isDefEq: error"
  IO.println "after"
