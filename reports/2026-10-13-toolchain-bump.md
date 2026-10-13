# Toolchain bump: v4.35.0-rc3 to v4.35.0

Date 2026-10-13. Evidence marks: **read**, **secondary**, **inferred**, **recalled**, **unknown**. Verdicts: confirmed, marginal, plausible, needs refinement, dead. Working files in `reports/toolchain-bump/` and `reports/gmp/`.

## Why

Under v4.35.0-rc3 the bundled con-leche was built on the v4.33.0 runtime, with GMP 6.1.2 and no sticky reference counts (OB-1; reports/2026-10-02-gmp-binary.md). That made it a weaker independent witness against the two runtime proofs of False (#14833, #14838), and it was the binary behind TB-LOGIC's con-leche route. Upstream v4.35.0 bundles con-leche 67f0463 (K909). The bump was ruled on by the operator [ruling: operator, 2026-10-13].

## What changed upstream (confirmed, read)

`git diff 470d5ce eb6cafb` (`toolchain-bump/source-diff.txt`): no file differs under `src/kernel`, `src/runtime`, `src/util`, `src/lake` or in `src/include/lean/lean.h`. Every mirror, receipt and reading of the C++ made at 470d5ce therefore holds at the new pin without change. Eighteen files differ outside `stage0`:

- `src/CMakeLists.txt`: the bundled checkers move: nanoda 4c544ed to 3a24072, con-leche b46cb0e to 67f0463, con-ron cb54c9a to dd8d821.
- `src/LeanExport/Parse.lean` and a new `src/LeanExport/Json.lean`: the export reader rejects JSON objects with duplicate keys and any name, level, expression or recursor-rule index bound twice. This hardens the parser that leanchecker and comparator share (TB-OLEAN, TB-COMPARATOR). It only adds rejections.
- `src/Init/Prelude.lean`: the `Decidable (And p q)` and `Decidable (Or p q)` instances change from `@[inline]` to `@[macro_inline]`. That is a compiler attribute; the declarations the kernel checks are unchanged (**inferred** from the diff, which touches only the attribute lines).
- The compiler (`LCNF/ToDecl`, `LCNF/ToLCNF`), library suggestions, tests and CI: untrusted by design (TB-ELAB).

## The binary (confirmed, run)

The tarball was fetched from the official release URL; its sha256 and the key files' are in `gmp/toolchain.sha256`. Comparing them with the digest GitHub publishes is still open, since the release API was out of reach from this session. `bin/lean` is byte-identical to rc3's.

`scripts/gmp-version.py --rc-test` with the v4.33.0 control (`gmp/run-4.35.0.txt`, exit 0): libleanshared.so matches the shipped GMP 6.3.0 archive in all 506 functions, and the control distinguishes; the sticky-count C test passes. The bundled con-leche, lean4lean and leanchecker-paranoid each carry GMP 6.3.0 and sticky counts. con-leche was the one flagged before. CI's `--known-old con-leche` assertion is therefore removed: with it, the step would exit 4, as the script is meant to when a known-old binary is fixed.

## con-leche at 67f0463 (confirmed, read and run)

The main theorem is now `model_exists`: every environment the verified mode accepts has a model in any `V` with `SetTheory V`, at every pin list (K912). The statement b46cb0e called `no_proof_of_False` is `Cached.no_proof_of_False_cached` (K916). `.verified` is still the default mode (K913), which is the mode the paranoid gate runs (K910). `False` and `Eq` are pinned (K915). The axiom footprint is stated as the three standard axioms (K914). Building `ConLecheTests.Axioms` at 67f0463 with its own toolchain (v4.35.0-rc3) confirms it (**run**: 542 jobs, exit 0; its `#guard_msgs` pins `[propext, Classical.choice, Quot.sound]` on `model_exists`, `no_proof_of_False_cached` and the other capstones).

## This repository

- `lean-toolchain` and `challenges/lean-toolchain`: `leanprover/lean4:v4.35.0`.
- The closed library builds unchanged; `trusted-base/lean-audit.json` changes only in its source hash (391 declarations, all on the standard axioms).
- `trusted-base/kernel-inventory.json` is re-listed at eb6cafb: all 119 paths and blobs are identical, and it records 470d5ce under `identical_to`. `scripts/check.mjs` accepts a bug's pinned fix-site receipt read at a commit listed there, and `scripts/coverage.py` takes a receipt's path from its URL whatever the commit; `coverage.json` changes only in its pin.
- TB-LOGIC cites 67f0463; TB-RUNTIME, TB-INDEP and TB-COMPARATOR say what the bump changed. CLAUDE.md and DISCLOSURE.md name the new pin. `scripts/coverage.py` reads the new toolchain directory. Its symbol table (`reports/coverage/kernel-symbols.tsv`) was taken on rc3; the kernel sources are identical, and the table was not regenerated.
- Local CI on the bump (`node scripts/ci-local.mjs`): all 33 steps pass, including the GMP step without the known-old assertion, the differential tests against the v4.35.0 kernel, `lake check --paranoid` over the six bundled kernels, and the gold standard.

## OB-1

OB-1 (con-leche on the v4.33.0 runtime) is fixed upstream and at this pin. Recommendation: close it without sending anything. Closing it is the operator's call; OUTBOUND.md is untouched.
