/-
Probe: `consume_type_annotations` is name-based (Lean/Expr.lean, receipt K671), so the binder types
of a recursor's minor premises depend on the annotation gadgets' names, not their definitions. In
an environment where `outParam` is defined as something other than the identity (a `prelude`
file can do this), `declare_recursors` builds a minor premise for `T.node (x : outParam T)` that
takes `x : T`, although the constructor's field has type `B`. At 470d5ce `check_recursors`
re-checks the rule and the kernel rejects the declaration; inductive.cpp at v4.32.0 has no
`check_recursors` (reports/2026-10-05-recbuild.md, Found).

Run: `lake env lean tests/RecBuildAnnotProbe.lean` (expects a line starting "T rejected").
-/
import Lean
open Lean

/-- A custom environment where `outParam` is not the identity: `outParam α := B` for a fixed
type `B`. `consume_type_annotations` strips by name, so the recursor's minor premise declares the
field of `T.node (x : outParam T)` at `T`, while the constructor takes a `B`. -/
def run : IO Unit := do
  let env0 := (← mkEmptyEnvironment).toKernelEnv
  let u := Level.param `u
  let ty1 := mkSort (.succ .zero)
  -- inductive B : Type | b
  let cb : Constructor := ⟨`B.b, mkConst `B⟩
  let tB : InductiveType := ⟨`B, ty1, [cb]⟩
  let dB := Declaration.inductDecl [] 0 [tB] false
  let some env1 := (env0.addDecl {} dB).toOption | IO.println "B failed"
  -- def optParam.{u} (α : Sort u) (d : α) : Type := B
  let optTy := Expr.forallE (Name.mkSimple "a") (mkSort u) ty1 .default
  let optVal := Expr.lam (Name.mkSimple "a") (mkSort u) (mkConst `B) .default
  let cv : ConstantVal := ⟨`outParam, [Name.mkSimple "u"], optTy⟩
  let dOpt := Declaration.defnDecl (DefinitionVal.mk cv optVal .abbrev .safe [`outParam])
  match env1.addDecl {} dOpt with
  | Except.error _ => IO.println "optParam failed"
  | Except.ok env2 =>
    -- inductive T : Type | leaf | node (x : optParam T T.leaf)   -- x : B after unfolding
    -- the field mentions T inside optParam's arguments: positivity sees whnf = B, no occurrence.
    let fieldTy := mkApp (mkConst `outParam [.succ .zero]) (mkConst `T)
    let c1 : Constructor := ⟨`T.leaf, mkConst `T⟩
    let c2 : Constructor := ⟨`T.node, .forallE `x fieldTy (mkConst `T) .default⟩
    let tT : InductiveType := ⟨`T, ty1, [c1, c2]⟩
    let dT := Declaration.inductDecl [] 0 [tT] false
    match env2.addDecl {} dT with
    | Except.error e => IO.println s!"T rejected: {← (e.toMessageData {}).toString}"
    | Except.ok env3 =>
      IO.println "T accepted"
      match env3.find? `T.rec with
      | some ci => IO.println s!"T.rec : {ci.type}"; match ci with | .recInfo rv => IO.println s!"rules {rv.rules.map (·.rhs)}" | _ => pure ()
      | none => pure ()

#eval run
