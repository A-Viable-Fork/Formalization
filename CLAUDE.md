# Formalization

The Lean side of the map. This repository owns the toolchain (`lean-toolchain`, v4.35.0-rc3) and formalizes as much of the map as possible on the way to its targets, with every layer compiled and every remaining gap carried as a named liability. Its first layer is the trusted base: everything a Lean theorem here relies on, from the logic down to the kernel's C++ at the pinned commit 470d5ce, each part with a status, its receipts, and what it still assumes (README.md).

@.infra/CONVENTIONS.md

## Checks

- `node .infra/run.mjs` before every commit: the kit's checks (`infra.json`) and the local map check (`scripts/map-check.mjs`, which runs `node scripts/check.mjs --check`). Commit only on PASS.
- `node scripts/ci-local.mjs` before every push: every step of `.github/workflows/check.yml`, read from the workflow itself, run on this machine (the builds, the sorry inventory, every differential test, `lake check --paranoid`, the negative controls, the comparator attacks, and the gold standard through `GOLD_REV=WORKTREE scripts/gold.sh`). `--job map|lean|gold` runs one job; `--list` prints the steps.
- GitHub Actions minutes are held [ruling: operator, 2026-10-10]: checks run locally, and a push carries `[skip ci]` in its head commit's message so it starts no workflow run. Do not re-run workflows. This holds until the operator lifts it.
- Generated files the gate compares: `TRUSTED-BASE.md` (`node scripts/check.mjs`), `trusted-base/coverage.json` (`python3 scripts/coverage.py`), `REPO-MAP.md` (`node .infra/tools/repo-map.mjs`, after any file is added or removed), and `trusted-base/lean-audit.json` (`node scripts/lean-audit.mjs`, after any change under `Formalization/`, with the library built).
- Lean lives in `~/.elan/bin`; put it on `PATH`.

## Layout

- `Formalization/` is the closed library, the default target: no `sorry`, only the three standard axioms, passes `lake check --paranoid` and the gold standard. Its proofs avoid `omega`, whose closure reaches GMP through `Nat.gcd` and nested inductives through `Lean.Syntax` (`tests/KernelExposure.lean` fails on any exposure).
- `Blueprint/` holds stated-but-owed results. Its sorries are listed by `scripts/sorries.lean` as the ledger's liabilities, each naming its floor (CONTRACT.md, Floors). A result moves to `Formalization/` when its last floor is paid.
- `Bridges/` is a separate Lake workspace for results of the map that need Mathlib, pinned at Math_Map's pin (`380f2aa`) so Mathlib's closure stays out of the root workspace. Build with `cd Bridges && lake exe cache get && lake build`. Held to the closed library's floor (no `sorry`, standard axioms only, its closure replayed by `lake check --from-export --paranoid`); its gold standard is `scripts/bridges-gold.sh` over the challenges in `Bridges/challenges/`, run locally before a push that touches `Bridges/`; its place in CI is owed (STATUS.md).
- `Teaching/` is a separate library of proofs written for a learner, each the fact one of Tutor's practice topics rests on (README.md, Teaching); held to the same floor (no `sorry`, standard axioms only, `tests/TeachingAxioms.lean`). `scripts/teaching-answer-key.mjs` checks Tutor's answer key in Lean against the verbatim copy in `tests/teaching-answer-key/`.
- `challenges/` is the gold standard on our own theorems: hand-written challenge files, `challenges/comparator.json` listing the theorem names, and no definition holes, so every definition is compared in full. Statements avoid the derived `DecidableEq Expr` (reports/2026-10-03-expr-data.md); term equality is written out.
- `trusted-base/` holds the nodes (`nodes.js`), receipts (`receipts.js`), bugs (`bugs.js`) and landed sources (`sources/`, each with `meta.json` and verbatim `excerpt*.txt`). `TRUSTED-BASE.md` is generated from them by `node scripts/check.mjs`; never edit it by hand.
- `reports/` holds dated reports (`YYYY-MM-DD-topic.md`) and their working files.
- `tests/` holds the differential tests (a Lean mirror against the compiled kernel), the exposure test, and the negative controls.

## Trusted base

- Statuses: proved, redundant, receipted, assumed, open (TRUSTED-BASE.md). Claim statuses for the ledger: receipted, stated, proved, known, verified not digested (CONTRACT.md). Every proved or stated theorem names its hard step and its disposition (CONTRACT.md, the crux record), and every published statement carries a non-degeneracy check (CONTRACT.md, Statement fidelity).
- A kernel claim is made on a mirror: a Lean mirror of the C++ is proved against a declarative specification, a differential test in CI runs it against the compiled kernel, and non-degeneracy examples show that wrong mirrors fail.
- Sources land with `scripts/land-source.py spec.json`; receipts with `node scripts/receipt.mjs spec.json`, at exact offsets in the landed excerpts. `scripts/check.mjs` rejects a receipt no node cites, so a receipt lands in the same commit as the node that cites it.
- Receipt ids are `K` numbers; work done in parallel takes disjoint ranges.

## Outbound

`OUTBOUND.md` holds findings that may go to someone outside this repository (upstream issues, maintainers, private reports). Each is held until the operator signs off; nothing is sent from a session on its own.
