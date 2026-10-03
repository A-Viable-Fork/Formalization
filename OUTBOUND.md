# Outbound

Findings that may go to someone outside this repository. Each entry is held until the owner signs off; nothing here has been sent unless its status says so. Statuses: **held** (evidence still being gathered or the field still being scoped), **ready** (evidence complete, recipient and wording settled, awaiting sign-off), **sent** (with where and when).

| ID | Finding | Evidence | Recipient | Status |
|---|---|---|---|---|
| OB-1 | The bundled `con-leche` kernel is built on the v4.33.0 runtime: GMP 6.1.2 and no sticky reference counts, so it lacks the fixes for #14833 and #14838. It cannot weaken an acceptance under the six-kernel gate, but it is not an independent witness against those two classes. | `reports/2026-10-02-gmp-binary.md`; `scripts/gmp-version.py` flags it (exit 3 without `--known-old con-leche`); gdb test shows a frozen count moving (-1610612736 to -1610612735). | con-leche maintainers, or whoever bundles it in the toolchain | held |
| OB-2 | The level-equivalence incompleteness of leanprover/lean4#12747 covers a wider family than `imax u k`: 58 of 2014 pairs equal on every assignment of 0..3 are rejected, all through `normalize`'s `imax` case. A patch and an exhaustive search on the patched mirror are in progress. | `reports/2026-10-02-normalize-soundness.md`; `tests/LevelNormalizeDiff.lean`; TB-K-LEVELEQ | leanprover/lean4#12747 (comment, with patch if it closes the family) | held |
