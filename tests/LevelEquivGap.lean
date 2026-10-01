/-
Kernel completeness gap: level equivalence (`is_equivalent`, src/kernel/level.cpp) compares
normal forms, and `normalize` does not put `imax u k` (k a nonzero literal) and `max u k` into the
same form, although the two levels are equal under every assignment. The kernel therefore
rejects conversions between `Sort (imax u 3)` and `Sort (max u 3)`. This is incompleteness (a
valid term rejected), not unsoundness. The elaborator simplifies `imax u 3` before the kernel
sees it, so the gap is reachable only by building terms directly. Reported upstream as
leanprover/lean4#12747; verification in reports/2026-10-01-level-equivalence-gap.md.

This file records the behaviour on the pinned toolchain. Run: `lake env lean tests/LevelEquivGap.lean`.
It prints the mirror's normal forms, then sends three definitions straight to the kernel with
asynchronous checking off, and prints `rejected` or `accepted` for each. On v4.35.0-rc3 the two
gap cases are rejected and the control is accepted; CI asserts exactly that. If a toolchain
update makes the gap cases pass, the gap has closed and the assertion should be updated.
-/
import Lean
import Formalization
open Lean Meta

set_option Elab.async false
open Formalization.Kernel.LevelGeq

abbrev KL := Formalization.Kernel.Level.Level

def isort (xs : List KL) : List KL :=
  xs.foldr (fun x acc => ins x acc) []
where ins (x : KL) : List KL → List KL
  | [] => [x]
  | y :: ys => if normLt y x then y :: ins x ys else x :: y :: ys

def three : KL := .succ (.succ (.succ .zero))

-- Same value under every assignment (both are `max u 3`, since 3 ≠ 0):
example (σ : Nat → Nat) :
    Formalization.Kernel.Level.eval σ (.imax (.param 0) three) =
    Formalization.Kernel.Level.eval σ (.max (.param 0) three) := by
  simp [Formalization.Kernel.Level.eval, three]

-- Different normal forms in the mirror, so `is_equivalent` answers no:
#eval repr (normalize isort (.imax (.param 0) three))
#eval repr (normalize isort (.max (.param 0) three))

def u : Level := .param `u
def lit3 : Level := .succ (.succ (.succ .zero))

/-- `fun (f : Sort dom → Prop) (X : Sort arg) => f X`, sent to the kernel without elaboration. -/
def send (nm : Name) (dom arg : Level) : MetaM Unit := do
  let fTy := mkForall `_ .default (mkSort dom) (mkSort .zero)
  let ty := mkForall `f .default fTy (mkForall `X .default (mkSort arg) (mkSort .zero))
  let val := mkLambda `f .default fTy (mkLambda `X .default (mkSort arg) (mkApp (.bvar 1) (.bvar 0)))
  let verdict ← try
      addDecl (.defnDecl (mkDefinitionValEx nm [`u] ty val .opaque .safe [nm]))
      pure "accepted"
    catch _ => pure "rejected"
  IO.println s!"{nm} {verdict}: Sort ({arg}) where Sort ({dom}) is expected"

#eval do
  send `gapMaxImax (.max u lit3) (.imax u lit3)
  send `gapImaxMax (.imax u lit3) (.max u lit3)
  send `controlMaxMax (.max u lit3) (.max lit3 u)
