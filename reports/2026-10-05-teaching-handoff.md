# Teaching library: handoff to finish the branch

For the session that owns `ccr-bc6a7bc1-iy9s6s`. Written by the coordinating session on `ccr-664fa731-7w9q3u`, which reviewed A-Viable-Fork/Tutor's math course against this branch.

## State, verified 2026-10-05

- The branch is one commit (`bc5c8e5`) on top of `main` at `c7fabe2` (PR #4). No conflict with `main`.
- `lake build Teaching` succeeds. `tests/TeachingAxioms.lean`: all 25 theorems use at most `propext`, `Classical.choice`, `Quot.sound` (15 use all three, 2 use two, 3 use one, 5 none).
- The three files are byte-identical to Tutor's copies (`courses/math-foundations/sources/lean/`, sha256 as in its `PROVENANCE.json`).
- Gap found: CI did not build Teaching (`check.yml` ran `lake build Formalization Blueprint` only), so Tutor's blueprint status "proved, checked by Lean at that commit" rested on a local run.

## Done in this commit

- `.github/workflows/check.yml`: a step after "Build both libraries" that builds `Teaching`, runs `tests/TeachingAxioms.lean`, fails if any theorem's output line is missing, and fails if any theorem depends on an axiom outside the standard three. Run locally as CI would: passes. Negative control (a `sorryAx` line injected into the log): caught.

## To finish, in order

1. **Open a PR from this branch to `main` and merge when CI is green.** Nothing else blocks it. Note that `main` moves: the coordinating session's branch carries TB-K-WHNF and more, and will open PR #5; merge `main` into this branch if it has moved.
2. **Repoint Tutor's provenance at `main`.** After the merge, `courses/math-foundations/sources/lean/PROVENANCE.json` in Tutor should cite the merge commit on `main` (a commit only this branch keeps alive is fragile). Contents are unchanged, so the sha256 values stay.
3. **(Optional, recommended) Answer-key checks.** Tutor grades learners against answers computed by Java generators (`android/.../Generators.java`), which Lean never sees. Proposed: for each of the 22 topics, a Lean function computing the generator's answer from its parameters, with a theorem that it meets the topic's specification (for `linear-1`, the answer `x` satisfies `a * x + b = c`); and a CI check in which Tutor dumps sampled `(topic, parameters, answer)` triples from the generators and Lean checks each by computation. Owned here (the Lean side) and in Tutor (the dump).
4. **(Optional) Tutorial examples paired with Lean examples.** A check that every `example.problem` in Tutor's `tutorials.json` has a matching `example` in the Teaching file checked by computation. `int-add`'s `-7 - (-3) = -4` already has one.
5. **(Optional) The proof-checking workflow of Tutor's `docs/math.md`, section 8.** A `workflow_dispatch` job that takes a statement and a proof and reports checked, failed with Lean's message, or used `sorry` or a new axiom. Teaching is core Lean only, so no Mathlib cache is needed and a check should take seconds, not minutes.

Teaching is not a trusted-base node, so it needs no `challenges/` entries; if its theorems are ever cited by a node, the gold job's rule (`scripts/check.mjs`) applies.
