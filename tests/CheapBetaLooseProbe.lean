/-
Probe, not in CI: `cheap_beta_reduce` (instantiate.cpp 211-230) on a type with a loose bound
variable reads outside its argument buffer.

`infer_lambda` passes the inferred type of the body to `cheap_beta_reduce`. For a local `h` whose
type is `(fun x : Nat => #1) Nat`, the body after peeling one lambda is `bvar 1`, so the C++
computes `args[i - bvar_idx(fn) - 1] = args[1 - 1 - 1]`, an unsigned wrap-around; its
`lean_assert(bvar_idx(fn) < i)` is compiled out. `Kernel.check` then crashes (exit 139 on this
toolchain). The kernel builds its own local contexts from closed types, so declarations sent to
the kernel do not reach this; `Lean.Kernel.check` with a caller-built `LocalContext` does.
`cheapBeta_sound` (Formalization/Kernel/DeBruijn.lean) assumes the body's loose range is within
the arguments for this reason.

Run: `lake env lean tests/CheapBetaLooseProbe.lean; echo $?` (expected: 139). The controls
(`#0` for `#1`, and `#1 #0`) run normally.
-/
import Lean
open Lean

def probe (body : Expr) : CoreM Unit := do
  let hId : FVarId := ⟨`h⟩
  let T := Expr.app (.lam `x (mkConst ``Nat) body .default) (mkConst ``Nat)
  let lctx : LocalContext := ({} : LocalContext).mkLocalDecl hId `h T
  IO.println s!"h : {T}"
  (← IO.getStdout).flush
  match Kernel.check (← getEnv) lctx (.lam `y (mkConst ``Nat) (.fvar hId) .default) with
  | .ok t => IO.println s!"  type {t}"
  | .error _ => IO.println "  kernel error"
  (← IO.getStdout).flush

#eval probe (.bvar 0)
#eval probe (.app (.bvar 1) (.bvar 0))
#eval probe (.bvar 1)
