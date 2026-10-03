/- Residual classes from surface syntax: a Pi type's sort is an imax, so ordinary source reaches
them. All five are expected to fail, at the elaborator, before the kernel sees them (elab.log).
Run: `lake env lean reports/normalize/Elab.lean`. -/
universe u v w

-- R2: imax (max u 1) u = u
def r2 (A : Sort (max u 1)) (B : Sort u) : Sort u := A → B

-- R4: max v (imax u v) = imax u v
def r4 (A : Sort u) (B : Sort v) (C : Sort (max v (imax u v)) → Prop) : Prop := C (A → B)

-- R1: imax u (max u v) = max u v
def r1 (A : Sort u) (B : Sort (max u v)) : Sort (max u v) := A → B

-- R3: imax u (imax v w) = imax (max u v) w
def r3 (A : Sort u) (B : Sort v) (C : Sort w) (D : Sort (imax (max u v) w) → Prop) : Prop :=
  D (A → B → C)

-- R6: max 1 (imax (u+1) u) = u+1
def r6 (A : Sort (u+1)) (B : Sort u) (C : Sort (u+1) → Prop) (D : Sort (max 1 (imax (u+1) u)) := A → B) : Prop := True
