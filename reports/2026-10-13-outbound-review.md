# Outbound review

Date 2026-10-13. Evidence marks: **read**, **secondary**, **inferred**, **recalled**, **unknown**. Verdicts: confirmed, marginal, plausible, needs refinement, dead.

## Question

Which OUTBOUND.md items are still worth sending? Each item was re-checked against current upstream: leanprover/lean4 master at daa5601 (2026-10-13 16:55 UTC), the issue tracker, and the reference manual's Validating Proofs page for 4.35.0-rc4. Nothing here was sent.

## Upstream since our reading

`git diff 470d5ce daa5601 -- src/kernel` (**read**) contains only deletions of unreachable code (#15268: `eta_expand`, `head_beta_reduce`, `occurs`, `to_explicit` and the like). No function any item names changed. `src/lake/Lake/Check`, `src/lake/Lake/CLI/Check.lean`, `src/LeanChecker.lean` and `src/Lean/Replay.lean` are unchanged. `src/LeanExport/Parse.lean` gained the duplicate-key and rebinding checks that v4.35.0 ships (reports/2026-10-13-toolchain-bump.md).

The issue tracker was read through its web pages, since the GitHub API was out of reach from this session (**secondary**, as summarised by the page reader).

## Verdicts

**OB-1, con-leche on the v4.33.0 runtime: dead, fixed upstream.** v4.35.0-rc4 and v4.35.0 bundle con-leche 67f0463 on the fixed runtime (K909; reports/gmp/run-4.35.0.txt on the bump branch). Closed [ruling: operator, 2026-10-13].

**OB-2, #12747 and the additive patch: confirmed, still worth sending, draft needs refinement.** The issue is open, labelled P-low. nomeata replied that "the incompleteness of the kernel's level algorithm is well-known". The patch still applies to master's `level.cpp` (`git apply --check`, **run**). Three things the draft must now account for:

- phiferd's comment of 2026-09-08 reports a declaration-level case (`imax u (succ v)` against `succ (max u (succ v))`) and notes that the C++ `normalize` is not idempotent. Our draft's "normalize is also not idempotent" is no longer new, and the comment should credit theirs.
- kmill's draft #13366 (open since April) changes Lean's `Level.normalize`, not the C++ kernel. digama0's #14356 (open, `breaks-mathlib`) aligns `mk_max` and `mkLevelIMaxCore` and leaves the imax-to-max case alone.
- Given P-low and nomeata's reply, the value we add is the evidence, not the report. The comment should lead with what is new: a C++-only patch that leaves `normalize` and `is_geq` alone, proved for a mirror and tested on 64,116 inductives. It should also name the residual families no normal-form fix reaches.

The refreshed draft is below.

**OB-3, comparator builds the challenge from the solver's project: confirmed, ready to draft.** The held condition was whether the manual already requires `--challenge-from-export`. It does not. The Validating Proofs page tells the user to write the challenge "in a trusted environment" and then run `lake comparator`. It never says where the challenge is built and never mentions `--challenge-from-export` (**secondary**, page as read 2026-10-13). #15157, which added the flag, gives VM isolation and third-party exports as its reasons and says nothing about the trust boundary. B1 and B2 are still accepted on v4.35.0: the comparator attacks are asserted in local CI and passed on the bump branch (**run**). The code that builds the challenge is unchanged on master (**read**). The recipient is still a private report to the Lean FRO, because the attack makes all six kernels certify a weakened statement. No security contact was found in the repository root (**read**: no SECURITY.md at daa5601), so the operator chooses the channel.

**OB-4, shiftLeft size guard overshoots by up to 7 bytes: marginal; withdraw proposed.** Still present at master: the check is `size(v) + k/8 + 1`, and the comment on `check_nat_size` still says `num_bytes` "is an upper bound". The fact is real but tiny: at most 7 bytes over a 128 MB default, not compounding, not soundness. The OB-5 precedent below suggests maintainers will treat an imprecise comment as noise.

**OB-5, `cheap_beta_reduce` bounds rely on an assert: dead, already reported and declined.** Issue #13620 (trackoor, 2026-05-03) reported the same indexing on a loose bound variable and proposed the same remedy. nomeata closed it: "Not valid. The assert clearly documents an invariant of the code." Sending ours would repeat a declined report. (OB-5 names type_checker.cpp; at 470d5ce and on master `cheap_beta_reduce` is in instantiate.cpp.)

**OB-6, `Kernel.isDefEq` panics on a universe-count mismatch: dead as a standalone report; withdraw proposed.** It is the same class as OB-5, an API caller breaking a documented precondition, and is unreachable from a declaration. The panic itself was pointed out in 2022 (gebner, comment on #1756: "you can get an internal panic with very innocent safe Lean code") and was left as is. The OB-5 ruling applies.

## Refreshed draft comment for #12747 (OB-2, not posted)

> A C++-only patch for the imax-to-max half of this issue, with a proof for a model and kernel tests. It applies to master (daa5601) and to v4.35.0.
>
> **Cause**, as tcosmo and phiferd describe: in `normalize`'s `IMax` case, `mk_imax` can return a `max`, which skips the `Max` case's sorting, subsumption and offset distribution. The same cause rejects `imax (u+1) 1` vs `u+1`, `imax u (max v 1)` vs `max u (max v 1)`, `(imax u 1)+1` vs `(max u 1)+1` and `(imax 1 (max u v))+1` vs `(max u v)+1`.
>
> **Why the patch leaves `normalize` alone.** Re-normalizing inside `normalize` fixes `is_equivalent` but changes `is_geq`, which also calls `normalize`. Over all pairs of levels in two parameters up to size 5, 8 pairs the current kernel accepts would be rejected (smallest `(imax v (u+1))+1 >= (imax u v)+1`).
>
> **Patch** (`level.cpp` only, +65/-46). `normalize` is unchanged. `is_equivalent` compares re-normalized forms only after the existing comparison fails. `is_geq` and `normalizes_to_zero` are untouched. For a Lean model of the patched functions we proved that `is_geq` is unchanged, that `is_equivalent` accepts every pair it accepted before, that it stays sound, and that it is complete whenever every `imax` right side is never zero. A kernel built with the patch accepts the cases above and phiferd's. It rejects none of 64,116 enumerated inductive declarations the current kernel accepts, gives the same results on the elab, elab_fail, compile, misc and pkg tests, and re-checks core from an export.
>
> **Not fixed**, and out of reach of any normal form: an `imax` whose right side can be zero is never rewritten. So `imax (max u 1) u` vs `u`, `imax u (max u v)` vs `max u v` and `imax u (imax v w)` vs `imax (max u v) w` stay rejected. A case split on which parameters are zero decides them, and we proved that for the model too.
>
> This is orthogonal to #13366 (Lean's `Level.normalize`) and #14356 (`mk_max` parity).

phiferd's case was evaluated on the mirrors (**run**): `succ (imax u (succ v))` against `succ (max u (succ v))` gives `false` for the pinned `isEquivalentK` and `true` for the additive `isEquivalentAddK`. The additive mirror agrees with the compiled patched kernel on 2,592 pairs (reports/2026-10-03-patch-additive.md), so the claim that the patched kernel accepts it is **inferred** from that agreement. A run in the compiled kernel would make it read.

## Proposed statuses

| ID | Now | Proposed |
|---|---|---|
| OB-1 | held | closed: fixed upstream [ruling: operator, 2026-10-13] |
| OB-2 | ready | ready, with the refreshed draft above |
| OB-3 | held | held until the operator picks the private channel, then ready |
| OB-4 | held | withdrawn [ruling: operator, 2026-10-13] |
| OB-5 | held | withdrawn: declined upstream as #13620 [ruling: operator, 2026-10-13] |
| OB-6 | held | withdrawn: same class as OB-5 [ruling: operator, 2026-10-13] |
