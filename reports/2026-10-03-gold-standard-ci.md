# Gold standard on our own theorems

Date: 2026-10-03. Node: TB-PIPELINE (status open since reports/2026-10-03-comparator-audit.md, F5). Files: `challenges/`, `scripts/gold.sh`, `scripts/check.mjs`, `.github/workflows/check.yml` (jobs `challenge` and `gold`).

## What was missing

TB-PIPELINE claims every published theorem passes comparator against a trusted challenge file. CI ran comparator only in the negative controls. The audit also showed that comparator's default mode builds the challenge from the judged project, so the project's lakefile or `.lake` can choose the statement (B1, B2). Only `--challenge-from-export`, with an export built outside the project, holds (B1M).

## Challenges

`challenges/` is a standalone Lake package with no dependencies and the same `lean-toolchain`.

| Module | Node | Theorems |
|---|---|---|
| `Challenges.Kernel.Level` | TB-K-LEVEL | `normalizesToZero_iff`, `isNotZero_iff` |
| `Challenges.Kernel.LevelGeq` | TB-K-LEVELGEQ | `normLt_irrefl`, `normLt_trans`, `normLt_total`, `eval_normalize`, `isGeq_sound` |
| `Challenges.Kernel.LevelNormalize` | TB-K-LEVELNORM | `isort_spec`, `normalize_sort_indep`, `eval_normalizeK`, `isEquivalent_sound`, `isEquivalentK_sound` |

All twelve theorems named in a proved node's `lean` list are covered, under their full names, each with a `sorry` proof. The statements and the definitions they mention were written by hand in the solution's namespaces. Nothing was taken from the solution's elaboration or export.

Definitions. comparator compares every constant the challenge statement mentions, and that constant's whole closure (types, values and hints), against the solution, unless the constant is listed in `definition_names`. That field is for definition holes, which are matched by signature and safety only, so the solver chooses the body. The challenges therefore list no holes, and every definition is compared in full: `Level` with its derived `DecidableEq` (`==` goes through it), `eval`, the two predicates, the whole `normalize` and `is_geq` mirror, `SortSpec`, `isort`, `normalizeK`, `isEquivalentK`. `normLt` and `normalize` use well-founded recursion, so their values contain their termination proofs. The six `sizeOf` lemmas those proofs use are given with their proofs. They are bookkeeping, not claims.

Config: `challenges/comparator.json`, with challenge module `Challenges`, solution module `Formalization`, the twelve theorems, no holes, and the three standard axioms. Different module names did not matter: no constant in the closure carries a module-derived name.

`scripts/check.mjs` now fails if any proved-node theorem is missing from `challenges/comparator.json`, or has no `theorem` declaration under its namespace in `challenges/Challenges/`. It also fails if the config lists a definition hole, or if `challenges/lean-toolchain` differs from the root's. Tested: removing `normLt_total` from the config fails the check.

## Isolation

`scripts/gold.sh export <out>` copies `challenges/` alone, without `.lake`, into an empty directory. It builds it there, exports each challenge module with the toolchain's `leanexport` (the configs' theorems plus the kernel constants comparator always exports), copies the configs, and writes `SHA256SUMS`. `scripts/gold.sh judge <out>` checks the sums. It then runs `lake comparator --config <out>/comparator.json --challenge-from-export <out>/Challenges.ndjson --paranoid` from the project root, and finally the two negative controls. The configs are read from the export directory, not from the project.

CI:
- Job `challenge` runs on its own runner. Its sparse checkout (non-cone) holds only `/challenges/`, `/scripts/gold.sh` and `/lean-toolchain`. A step asserts that no `Formalization`, `Formalization.lean`, root `lakefile.toml` or `.lake` exists. It then exports and uploads the artifact, and publishes the hash of `SHA256SUMS` as a job output.
- Job `gold` (`needs: challenge`) runs on a fresh runner. It does a full checkout, installs elan and bubblewrap, downloads the artifact, and checks the hash against the job output. It then runs `gold.sh judge`. This runner does no `lake build` outside the sandbox, so no solution code runs before comparator, which builds the project inside bwrap.

Locally, `scripts/gold.sh [workdir]` takes `challenges/` from `git archive HEAD` (or the working tree with `GOLD_REV=WORKTREE`), then exports and judges.

What is still trusted: the `challenges/` tree at the judged commit. A change there changes the claim. Solver and challenge author share the repository, so review of `challenges/` diffs is the control, as it is for any challenge file.

## Negative controls

Both go through the same export and `--challenge-from-export` path.

| Control | Challenge | Expected | Observed |
|---|---|---|---|
| stronger statement | `isEquivalentK_sound` stated as an iff (completeness of `is_equivalent`, false at the pin, TB-K-LEVELEQ) | reject | rejected: "Challenge and solution theorem statement do not match: 'Formalization.Kernel.LevelNormalize.isEquivalentK_sound'" |
| stronger by definition | `normalizesToZero_iff` with its text unchanged, but `normalizesToZero` reads `imax a b` as `max a b` | reject | rejected: "Const does not match between challenge and target 'Formalization.Kernel.Level.normalizesToZero._f'" |

The second control shows why no definition holes are listed: as a hole, `normalizesToZero` would have matched by signature.

## Runs and timings

This machine has 4 cores. Runs used bubblewrap 0.9.0 and toolchain v4.35.0-rc3.

| Run | Step | Time |
|---|---|---|
| 1, working tree, default kernels | challenge build (first ever) | 31 s |
| | three exports | 4 s |
| | gold accepted, project `.lake` warm | 4 s |
| | negatives: complete rejected; redefined rejected (message pattern widened to `._f` after this run) | 1 s each |
| 2, git HEAD, `--paranoid`, project `.lake` removed | challenge build | 1 s |
| | exports | 4 s |
| | gold accepted by all six kernels (build in sandbox, export, Lean paranoid, lean4lean, nanoda, con-leche, con-ron, Lean default) | 25 s |
| | both negatives rejected | 1 s each |
| 3, CI simulation: sparse-equivalent tree from `git archive`, export mode, then judge mode with project `.lake` removed | export job | 4 s |
| | judge job: gold accepted under `--paranoid` | 23 s |
| | judge job: both negatives rejected | 2 s, 1 s |

The 31 s first build was a one-off: the same build took 1 s in every later run, from fresh directories with no `.lake`. `--paranoid` is cheap at this library size (1439 declarations checked by lean4lean), so CI uses it.

After the runs, `lake build` and `node scripts/check.mjs --check` passed.

## Draft TB-PIPELINE text

Status: redundant.

Residual (draft): "Built and green on GitHub: runs 1 to 4 (commits 424cb5d, f40ce58, 86bc383, add983d) all passed. On every push CI runs the map check, both library builds, the sorry inventory (the closed library must have none), the is_geq property and differential tests, the differential test of normalizes_to_zero and is_not_zero (tests/LevelPredDiff.lean), the differential test of is_equivalent (tests/LevelNormalizeDiff.lean), the level-equivalence completeness probes (tests/LevelNormalizeComplete.lean), the kernel-exposure guard (tests/KernelExposure.lean), the level-equivalence gap assertion, lake check --paranoid over six kernels, and seven negative controls (a correct proof accepted; a sorry, a custom axiom, native_decide, a changed statement and a sorry under comparator rejected). Comparator on our own theorems (reports/2026-10-03-gold-standard-ci.md): every theorem a proved node names has a hand-written challenge in challenges/, with the definitions its statement mentions written in full and none declared a definition hole, so comparator compares each definition's whole closure (scripts/check.mjs fails if a proved-node theorem has no challenge). A separate CI job builds and exports challenges/ from a sparse checkout holding no solution source, lakefile or .lake, on its own runner. The gold job checks the export's hash and runs lake comparator --challenge-from-export --paranoid against the project, with nothing built outside the sandbox first; all six kernels accept (about 25 s). Two stronger challenges go through the same path and are rejected: completeness of is_equivalent (statement mismatch) and normalizes_to_zero with imax read as max (definition mismatch). Redundant, not proved: the controls test the pipeline, not the kernels; comparator's matcher and axiom walk are single implementations (TB-COMPARATOR); and the challenges/ tree at the judged commit is trusted, so a change there is a change to the claim and is reviewed as one. One known false-negative path: a term containing a raw imax u k with k a nonzero literal would fail the official kernel and so fail paranoid (TB-K-LEVELEQ; the failure is conservative). Status returns to redundant once the gold job has run green on GitHub."

Receipts: K020, K021, K039 (unchanged). The coordinator may add K124 (the `--challenge-from-export` help text), once the audit's pending receipts are appended.

## For the coordinator

- README script table: add `scripts/gold.sh` ("builds the challenges in isolation, exports them, and judges the closed library with `lake comparator --challenge-from-export --paranoid`, plus two stronger-challenge controls that must be rejected"), and mention CI's `challenge` and `gold` jobs.
- When a node becomes proved, its theorems need challenges, or `check.mjs --check` fails.
- The status should move to redundant only after the `gold` job is green on GitHub. It has only run locally.
