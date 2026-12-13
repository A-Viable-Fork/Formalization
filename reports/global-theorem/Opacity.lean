/- Role: witness that the official kernel accepts a declaration con-leche rejects (theorem bodies are
   opaque to con-leche). From a ChatGPT reproducer, re-run here (reports/2026-10-13-global-theorem-routes.md). -/
import Lean

structure AuditProofBox : Prop where
  proof : True

theorem audit_box : AuditProofBox := ⟨True.intro⟩

noncomputable def audit_out : Nat :=
  AuditProofBox.rec (motive := fun _ => Nat) (fun _ => 0) audit_box

run_elab do
  let decl : Lean.Declaration := .thmDecl {
    name := `audit_out_zero
    levelParams := []
    type := Lean.mkApp3 (Lean.mkConst `Eq [Lean.Level.one])
      (Lean.mkConst `Nat) (Lean.mkConst `audit_out) (Lean.mkNatLit 0)
    value := Lean.mkApp2 (Lean.mkConst `Eq.refl [Lean.Level.one])
      (Lean.mkConst `Nat) (Lean.mkNatLit 0)
  }
  liftM <| Lean.addDecl decl

#print axioms audit_out_zero
#print AuditProofBox.rec
#print audit_out
#print audit_out_zero
