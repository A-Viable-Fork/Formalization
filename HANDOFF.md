# Handoff (2026-10-10)

For the next session. `CLAUDE.md` (with `.infra/CONVENTIONS.md`) has the conventions; this is what is in flight.

## 2026-11-06: map intake stress test and the first Mathlib workspace

- `reports/2026-11-06-map-intake-stress.md` answers the operator's question about Math_Map's intake. Its draft note for Math_Map, `reports/intake/to-math-map.md` (13 unflagged misaligned D8 rows, the dropped `ISO / DEP / CS` layer, schema proposals, formal links for the Laplace entries), waits for the operator to carry it into Math_Map's `docs/inbound/`; this repository cannot push there.
- `Bridges/` is a Lake workspace requiring Mathlib at `380f2aa`. A fresh container needs `cd Bridges && lake exe cache get` (about 7 GB, under 30 minutes) before `lake build`, and `bubblewrap` (`apt-get install -y bubblewrap`) for `lake check` and the gold standard. Its gold standard is `scripts/bridges-gold.sh` (about 7 minutes; passing, with both negative controls rejected). Owed there: a CI step for it, the layer-2 audit steps 2 to 7.

## State

- Branch `ccr-664fa731-7w9q3u` carries everything since PR #7 (merged 2026-10-10): TB-K-NESTED (the blueprint's last sorry paid in corrected form; `Blueprint/` owes nothing), TB-K-RECBUILD (recursor construction on non-nested blocks), the coverage cache moved to `~/.cache/formalization/kernel-src`, and main merged back in (the Teaching library). Not yet in a pull request.
- Kernel coverage (`trusted-base/coverage.json`, `reports/2026-10-10-coverage-refresh.md`): 2807 of 3885 logic lines in proved functions, 203 functions proved. 41 nodes, 535 receipts, 409 audited theorems, all on the standard axioms.
- GitHub Actions minutes are held [ruling: operator, 2026-10-10]. Every check runs locally with `node scripts/ci-local.mjs` (31 steps, about 40 minutes); a push carries `[skip ci]` in its head commit's subject. Pull requests show red checks (no runner); the operator merges on the local results.
- Receipt ranges in use: up to K715, then K650 to K671 (RECBUILD), K750 to K774 (staged in the bundle below). Next free: K800.

## In flight

1. **Inductive admission** (coverage unit inductive-admission, the first bug-carrying unit in the ranking): four commits on top of `4d897c3` saved in `reports/wip/inductive-admission.bundle`: the mirror (`Formalization/Kernel/InductiveAdmission.lean`, the `add_inductive` driver with check order, exactness and no overwrite), `tests/InductiveAdmissionDiff.lean` wired into CI, receipts K750 to K774 staged, and a challenge of 33 theorems. Not yet done: merging this branch (it advanced: RECBUILD now mirrors the recursor part, which the driver may use in place of an oracle), the report with its draft node, the gold run on the merged tree. Recover with `git fetch reports/wip/inductive-admission.bundle worktree-agent-ada285e2f8e3d789f:wip/inductive-admission`, merge this branch into it, finish, then integrate as below and delete the bundle.
2. **Term helpers** (units expr-update, app-spine, traversals; ranks 1, 4, 5): started, nothing saved. Restart from the ranking.

## Integrating a finished piece of work

Merge it; `lake build Formalization Blueprint Teaching`; run its test and `tests/KernelExposure.lean`; `node scripts/receipt.mjs <pending.json>`; add its node to `trusted-base/nodes.js` (only challenged theorems in `lean`); README rows; PROVED and TESTS rows in `scripts/coverage.py`; regenerate (`node scripts/check.mjs`, `node scripts/lean-audit.mjs`, `python3 scripts/coverage.py`, `node .infra/tools/repo-map.mjs`); `node .infra/run.mjs`; commit; `node scripts/ci-local.mjs` before pushing.

## Waiting on the operator

- OB-2 (comment on leanprover/lean4#12747, drafted in `reports/2026-10-03-patch-additive.md`) is ready and awaits sign-off. OB-1 and OB-3 to OB-7 are held (`OUTBOUND.md`); OB-7 needs a reproduction against v4.32.0 before any wording.
- A proposed pilot, not started: audit five formalized results from OpenAI's `openai/math` release (2026-10-06) through this repository's gold standard and grade each one's statement fidelity, starting with the Navier-Stokes result that Bastounis, Circelli and Hansen critiqued. Disk (about 10 GB free) allows one Mathlib pin at a time.
- Coverage refresh inconsistencies 2 to 6 (`reports/2026-10-10-coverage-refresh.md`) are proposals: notably moving the coverage rows and bug weights from parent nodes to the proved child nodes.

## Next, by the ranking

After the two above: env-lookup, declaration-records and local-context (ranks 2, 3, 6), then the frontier the per-function work leaves: a declarative typing judgment, so that "accepted implies derivable" can be stated over the composed mirrors (TB-KERNEL and TB-K-INDUCTIVE stay redundant until then).
