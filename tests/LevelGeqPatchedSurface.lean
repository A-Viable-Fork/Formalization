/-
The `is_geq` regression of the proposed `normalize` patch, from surface syntax
(reports/2026-10-03-patch-compiled.md, tests/LevelGeqPatched.lean). No imports beyond `Init`.

`R = (imax v (u+1)) + 1` and `F = (imax u v) + 1` satisfy `R ≥ F` under every assignment.
The pinned kernel's `is_geq(R, F)` is true; with the patch, `normalize R` is `max (u+2) (v+1)`
(offset distributed), and `is_geq_core`'s offset rule no longer applies, so it is false.
The elaborator rejects both declarations first, on the pinned and on the patched build alike
("Invalid universe level ... max (u + 2) (v + 1)"): its own level normalizer already distributes
the offset, so the regression is not reachable from this syntax.
Run: `<lean> tests/LevelGeqPatchedSurface.lean`; four errors are expected on either build.
-/
universe u v

inductive SurfT (X : Sort (imax u v + 1)) : Sort (imax v (u+1) + 1) where
  | mk : X → SurfT X

structure SurfS (X : Sort (imax u v + 1)) : Sort (imax v (u+1) + 1) where
  x : X

#check @SurfT.mk
#check @SurfS.mk
