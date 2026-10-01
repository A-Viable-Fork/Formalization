# Pipeline smoke test

Date: 2026-10-01. Toolchain `leanprover/lean4:v4.35.0-rc3` (commit 470d5ce). Inputs and logs are in `reports/smoke/`. The test asks whether the gold-standard tools in the installed toolchain run here and whether they fail when they should.

## Setup

A three-library Lake package: `Smoke` (the default target), `Challenge` (the statement with `sorry`), and `Solution`. The theorem is `a + b = b + a` on `Nat`, proved by `Nat.add_comm`. `comparator.json` permits only `propext`, `Quot.sound` and `Classical.choice`. The container had no `bwrap`, which both commands require; `bubblewrap` 0.9.0 was installed from the distribution's packages, and unprivileged sandboxing worked.

## Results

| Run | Expected | Exit | What the log says |
|---|---|---|---|
| `lake check --paranoid` on `Smoke` | accept | 0 | Accepted by the Lean paranoid kernel, lean4lean, nanoda, con-leche, con-ron and the default kernel; axioms `Classical.choice, propext, Quot.sound` (`check.log`) |
| `lake comparator --paranoid` | accept | 0 | "Your solution is okay!" after the same six kernels (`comp.log`) |
| `lake check` with `theorem smoke_sorry : 1 = 2 := sorry` added | reject | 1 | "Axiom 'sorryAx' is not permitted; it is used by 'smoke_sorry'" (`neg.log`) |
| `lake comparator` with the solution's statement changed to `a + b = a + b` | reject | 1 | "Challenge and solution theorem statement do not match" (`neg2.log`) |

## What this shows and what it leaves

The commands exist, run in this environment once `bubblewrap` is installed, and fail on the two errors a reader most needs caught: a hidden `sorry`, and a proof of a different statement under the same name. The kernel itself did not fail on this test, so the controls exercise the pipeline, not kernel soundness. That rests on the arena (TB-INDEP).

Two design consequences for this repository:
- `lake check` rejects any `sorry`, and the blueprint carries sorries by design (CONTRACT.md, floors). Closed results and the blueprint therefore live in separate libraries. Only the closed library is a default target that `lake check` must pass. The blueprint's sorries are counted and listed as liabilities, never hidden.
- CI needs `bubblewrap` and the toolchain; neither is set up yet. Until it is, TB-PIPELINE stays open.
