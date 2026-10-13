# Port of the landed source

The landed source (SOURCE.json) builds upstream on Lean v4.34.1 with Mathlib `d13f23b`. `lake comparator` exists from v4.35.0 on (Lake/CLI/Check.lean is absent at the v4.34.1 tag and present at v4.35.0-rc3, read 2026-10-13), so the gold standard needs the source on this repository's toolchain, v4.35.0-rc3, with Mathlib at `380f2aa`, the pin Math_Map uses on the same toolchain. Every change from the landed text is listed here and is its own commit; `git diff` against the landing commit shows them all.

| File | Change | Why | Bears on the statement |
|---|---|---|---|
| `OAI/Computability/UniqueGames/Model.lean` | `import Mathlib` replaced by five Mathlib modules (`Computability.TuringMachine.Computable`, `Data.ZMod.Defs`, `Data.Real.Basic`, `Data.Nat.Bits`, `Algebra.BigOperators.Group.Finset.Basic`) | Mathlib's prebuilt cache is unreachable from the build machine, so the whole of Mathlib would be built from source; the narrower import builds only the closure the library uses | No: an import changes which declarations are in scope, not what a definition elaborates to. The comparator compares the elaborated statement and its closure, so a changed meaning would be caught there |

The build files `lakefile.toml`, `lake-manifest.json` and `lean-toolchain` are this repository's, not upstream's: upstream's `lakefile.lean` requires thirty unrelated projects and patches eleven of them before resolution, none reached by the Unique Games modules (their only imports outside the package are Mathlib, `Std` and `Lean.Elab.Tactic.Omega`, read).
