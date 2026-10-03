# Deciding level equality: the canonicity floors paid

Date: 2026-10-03. Follows `2026-10-02-normalize-completeness.md`. Map node: TB-K-LEVELEQ. Lean: `Formalization/Kernel/LevelEquivDecide.lean` (closed library; replaces `Blueprint/Kernel/LevelNormalizeComplete.lean`). Challenge: `challenges/Challenges/Kernel/LevelEquivDecide.lean`.

## Question

The blueprint stated two results on the patched normalizer (`normalizePatched`, the mirror of `reports/normalize/normalize.patch`) and owed one floor: canonicity of imax-free normal forms, split as 2a (shape) and 2b (the max-plus function determines a canonical list). Can it be paid, and does it give a decision procedure for level equality, `imax` included, proved sound and complete?

## Result

All floors are paid. No statement was changed: `canon_of_imaxFree`, `canon_eq_of_listMax`, `imaxFree_canonical`, `complete_imaxNZ` and `equiv_iff_caseSplit` keep the blueprint's statements, moved from namespace `Blueprint.Kernel.LevelNormalizeComplete` to `Formalization.Kernel.LevelEquivDecide`. The blueprint file is removed; `scripts/sorries.lean` now lists one sorry in the blueprint library (`InductiveNested`), none from this work.

New on top of the blueprint:

| theorem | says |
|---|---|
| `isEquivalent_patched_sound` | the patched `is_equivalent` is sound |
| `decideEq_iff` | `decideEq sort l1 l2 = true ↔ ∀ σ, eval σ l1 = eval σ l2`, for every sort meeting `std::sort`'s postcondition |
| `decideEqK_iff`, `complete_imaxNZK`, `isEquivalentPatchedK_sound` | the same with the insertion sort fixed |

`decideEq` is `isEquivalent (normalizePatched sort) l1 l2 || caseSplit sort l1 l2`. `caseSplit` runs over the zero patterns of the parameters occurring in `l1` and `l2` (`subsets (params l1 ++ params l2)`), substitutes `0` or `succ p`, and compares patched normal forms. Finite, computable, and checked by `decide` on four examples in the file.

**Scope: complete for all levels.** Every level built from `zero`, `succ`, `max`, `imax` and parameters, against `Nat.imax` semantics. The patched `is_equivalent` alone is complete only on a fragment: levels whose `imax` right sides `is_not_zero` accepts (`complete_imaxNZ`). Its smallest miss, `imax (max u 1) u` against `u`, is checked in the file to be rejected by it and accepted by `decideEq`.

## How the floors were paid

- **2b** (`canon_eq_of_listMax`). Two strictly sorted lists with the same members are equal (`normLt` is a strict total order). Members agree because each parameter atom is read off at an assignment sending that parameter above every offset (`param_dom`, `param_mem`), and the explicit universe at the all-zero assignment, where it dominates (`explicit_mem`).
- **2a** (`canon_of_imaxFree`). Induction on the level. If the output is imax-free, so is every argument the max case was given: `dedup` keeps a representative of every base, `dropExplicit` drops only explicit universes, `mk_max` drops only what another argument covers (`imaxFree_of_maxCore`). So every subterm's normal form is canonical, hence a right-nested `max` of its list (`maxArgs_mkMaxList_canon`), and the max case only sorts atoms. On atoms `is_norm_lt` is lexicographic on (base rank, offset) (`atom_normLt`), so the sorted, subsumed, deduplicated list is canonical (`canon_maxCore`).
- Omega-free: `tests/KernelExposure.lean` reports 348 checked, 0 exposed. Two `simp` calls initially reached `Nat.right_eq_add`, whose proof uses `omega`; excluded explicitly.

## Checks

- `lake build Formalization Blueprint`: green. `node scripts/check.mjs --check`: ok.
- `tests/LevelNormalizeComplete.lean` (import moved to the closed library): patched failures 0, probe disagreements 0, equivalence disagreements 0, split disagreements with the oracle 0.
- `scripts/gold.sh` (working-tree challenges, nine new theorems, no definition holes): gold accepted under `--paranoid` (21 s); both stronger negatives rejected.

## Verdicts

- **Imax-free patched normal forms are canonical: proved** (was confirmed by search).
- **The patched `is_equivalent` is complete on #12747's fragment: proved** (`complete_imaxNZ`).
- **The zero-pattern case split over the patched normalizer decides level equality: proved** (`equiv_iff_caseSplit`, `decideEq_iff`), for all levels.
- **The patched `is_equivalent` alone is complete: dead**, as before; the miss is now a checked example in the closed library.
- **The proof covers the C++ patch: not shown.** It covers the Lean mirror. The C++ diff is not compiled, and the mirror's faithfulness to it rests on reading the diff.

## Not done

The C++ patch is not compiled or run against the kernel. `decideEq`'s case split enumerates `2^n` patterns for `n` parameter occurrences (repetitions not removed); cost is not measured. Géran's canonical form in lean4lean is still read, not receipted. `README.md`, `TRUSTED-BASE.md` and `trusted-base/nodes.js` are not edited; README still says the blueprint holds the completeness result. `reports/normalize/explore/Explore.lean` still names the old blueprint path in a comment.

## Draft node text

**New node, TB-K-LEVELDECIDE (proved).** Claim: level equality, with imax, is decidable on the patched normalizer; the decision procedure is sound and complete against Nat.imax semantics for every level.

> Proved for a Lean mirror (Formalization/Kernel/LevelEquivDecide.lean) of normalize with the proposed patch for leanprover/lean4#12747 (a max returned by mk_imax goes back through the max case; reports/normalize/normalize.patch, not compiled). Imax-free patched normal forms are canonical: equal levels whose patched normal forms are imax-free have the same normal form. Hence the patched is_equivalent is complete on levels whose imax right sides is_not_zero accepts, and comparing patched normal forms after substituting 0 or succ p for each zero pattern of the occurring parameters decides equality under every assignment, for all levels. decideEq (patched is_equivalent, then that case split) is proved sound and complete. The patched is_equivalent alone is not: imax (max u 1) u and u are equal and get different normal forms (checked in the file). std::sort is abstracted by its postcondition, with insertion-sort instances. Crux: canonicity, proved; 2a by showing the max case only ever sorts atoms when its output is imax-free, 2b by reading each parameter's offset off one assignment. No omega (tests/KernelExposure.lean). Report: reports/2026-10-03-level-decide.md.
>
> Lean: `Formalization.Kernel.LevelEquivDecide.eval_normalizePatched`, `Formalization.Kernel.LevelEquivDecide.imaxFree_canonical`, `Formalization.Kernel.LevelEquivDecide.complete_imaxNZ`, `Formalization.Kernel.LevelEquivDecide.equiv_iff_caseSplit`, `Formalization.Kernel.LevelEquivDecide.isEquivalent_patched_sound`, `Formalization.Kernel.LevelEquivDecide.decideEq_iff`, `Formalization.Kernel.LevelEquivDecide.isEquivalentPatchedK_sound`, `Formalization.Kernel.LevelEquivDecide.complete_imaxNZK`, `Formalization.Kernel.LevelEquivDecide.decideEqK_iff`.

**Sentence for TB-K-LEVELEQ**, replacing "Blueprint/Kernel/LevelNormalizeComplete.lean states both results, with floors 1 and 3 paid and canonicity of imax-free normal forms owed.":

> Both are now proved for the mirror (TB-K-LEVELDECIDE): the patch makes is_equivalent complete on #12747's fragment, and the case split over the patched normalizer decides level equality for all levels; the pinned kernel remains incomplete.
