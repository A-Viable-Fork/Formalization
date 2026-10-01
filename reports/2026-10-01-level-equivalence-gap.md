# The level-equivalence gap: is it real, and is it known?

Date: 2026-10-01. Follows `2026-10-01-kernel-variant-reading.md`. Evidence files are in `reports/gap/`. New receipts: K096 and K097. Map node: TB-K-LEVELEQ.

## Verdict

**Real**, and **already reported upstream** as [leanprover/lean4#12747](https://github.com/leanprover/lean4/issues/12747), "`Level.normalize` incomplete for `imax-to-max` simplification". The issue is open, labelled P-low and bug, opened 2026-03-01, with no assignee and no linked pull request. It classifies the gap as completeness, not soundness. Our case, `imax u 3` against `max u 3`, is the simplest instance of the issue's second bug: the C++ kernel does not sort the `max` that `mk_imax` produces. **Nothing needs filing.**

The issue page was found by web search and read with a web fetch. It is **not** landed as a hashed receipt, because this session's network proxy blocks github.com pages for repositories not attached to the session. The issue's content is therefore recorded here as read, not receipted.

## Why "real"

**1. The two levels are equal by Lean's own semantics.** Under every assignment, `imax u 3` and `max u 3` take the same value. This is proved in `tests/LevelEquivGap.lean` from the `Nat.imax` semantics (K079). The community specification of the kernel (ammkrn, *Type Checking in Lean 4*, Levels chapter) defines level equality by antisymmetry, `l1 ≤ l2` and `l2 ≤ l1`; that page was read, not receipted.

**2. The kernel's own comparison agrees they are equal; only its equivalence check disagrees.**
- `is_geq` says each is at least the other: the mirror gives `(true, true)`. The compiled kernel shows the first direction directly: it accepts an inductive whose `Sort (imax u 3)` result holds a `Sort (max u 3)` field (`GeqKernel.lean`, `GeqA`).
- The reverse direction cannot be reached the same way, because a sharper symptom intervenes (`GeqB`). The kernel rewrites the inductive's own parameter type from `Sort (imax u 3)` to `Sort (max u 3)`. It then rejects the constructor with an application type mismatch, because its equivalence check cannot match the type it wrote itself.

**3. The elaborator agrees they are equal.** Lean-side `Level.isEquiv (imax u 3) (max u 3)` returns `true`, and its `normalize` maps both to `max 3 u` (`LeanSide.lean`). The C++ kernel maps `imax u 3` to `max u 3` and `max u 3` to `max 3 u`, so `is_equivalent` returns false. This matches the issue's statement that the sorting half of the bug is C++-only.

**4. Every independent checker in the toolchain accepts the term; only the official kernel rejects it.** `Gap.lean` adds the definition `fun (f : Sort (max u 3) → Prop) (X : Sort (imax u 3)) => f X` with kernel checking skipped. Its export (`gap.ndjson`, 24 lines, one declaration) was then run through `lake check --paranoid --from-export`, twice, with the same result (`kernels.log`):

| Checker | Verdict |
|---|---|
| Lean default kernel | rejected |
| Lean paranoid kernel | rejected |
| lean4lean | accepted |
| nanoda | accepted |
| con-leche | accepted (`--verified`) |
| con-ron | accepted (`--verified`) |

**5. It is still present upstream.** On lean4 master at e70fdc7 (committed 2026-10-01), both the `imax` case of `normalize` (K096) and `is_equivalent` (K097) are unchanged.

## What it means here

- **Soundness.** None. Rejecting a valid term cannot prove anything false.
- **Reachability.** Only directly built terms reach it: the elaborator simplifies `imax u k` before the kernel sees it, and the kernel's own type inference uses the simplifying constructor. The issue rates the practical impact low for the same reason.
- **For this repository.** A proof that reached such a term would pass four of six checkers and fail the official kernel, so `lake check --paranoid` would fail. That is the conservative outcome. It is also the one place where our paranoid check could reject a correct proof.
- **Upstream.** No action needed. If the owner wants to add our evidence to #12747 (the six-checker table, or the `GeqB` example where the kernel cannot match its own rewritten type), that is an outward-facing comment and waits for a go-ahead.

## One loose end

The first, full-library run used `import Lean`, so the export held about 164,000 declarations. In that run nanoda rejected and printed no reason. On the one-declaration export nanoda accepts the gap term, so that rejection concerns something else in the `Lean` library export. It is not investigated here.
