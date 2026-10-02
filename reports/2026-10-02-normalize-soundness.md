# Soundness of the level normalizer and of `is_equivalent`

Date: 2026-10-02. Follows `2026-10-01-level-equivalence-gap.md`. Source: `src/kernel/level.cpp` at 470d5ce (`lean4-470d5ce-level`; the full file was fetched and its sha256 matches the receipt metadata). New file: `Formalization/Kernel/LevelNormalize.lean`. New test: `tests/LevelNormalizeDiff.lean`.

## Verdict

**Sound.** For every level `l` and every assignment `σ`, `eval σ (normalize l) = eval σ l`. If `is_equivalent l1 l2` answers true, `l1` and `l2` are equal under every assignment. Both are proved for the mirror with only `propext`, `Quot.sound` and `Classical.choice`, without `omega`, and pass `lake check --paranoid`. No counterexample exists for the mirror, and the differential test found no disagreement between the mirror and the compiled kernel.

## What was already there

`Formalization/Kernel/LevelGeq.lean` already mirrors `normalize` and its helpers (`to_offset`, `push_max_args`, `is_norm_lt`, `mk_succ`, `mk_max` binary and list, `mk_imax`) and proves `eval_normalize`: meaning is preserved for any `sort` meeting `std::sort`'s postcondition (`SortSpec`). That mirror was re-read against the full C++ for this report, case by case, including the explicit-universe step (`j < args.size()` then `i++`), the deduplication loop and the right fold in `mk_max(buffer)`. It matches. This work reuses it and does not duplicate it.

## What is new

The `SortSpec` abstraction left two questions: is it satisfiable, and does the mirror compute the kernel's normal form whichever sorted permutation `std::sort` returns? Both are now answered.

| Theorem | Statement |
|---|---|
| `isort_spec` | an insertion sort by `is_norm_lt` meets `SortSpec` |
| `eq_of_perm_of_sorted` | two permutations of one list, both sorted by `is_norm_lt`, are equal |
| `normalize_sort_indep` | `normalize s1 l = normalize s2 l` for any two sorts meeting `SortSpec` |
| `eval_normalizeK` | `eval σ (normalize isort l) = eval σ l`, unconditionally |
| `isEquivalent_sound` | `isEquivalent sort l1 l2 = true → ∀ σ, eval σ l1 = eval σ l2`, for any `SortSpec` sort |
| `isEquivalentK_sound` | the same for `isort`, unconditionally |

`eq_of_perm_of_sorted` uses that `is_norm_lt` is a strict total order (`normLt_total`, floor 1 of LevelGeq). So the normal form is a function of the level alone, and `normalize isort` is the kernel's `normalize`, not one of several candidates. Non-degeneracy is checked by kernel evaluation: `max u 0 ≡ u` and `max 3 (max 1 u) ≡ max u 3` are accepted (the second needs the sort), and `imax u 3 ≡ max u 3` is rejected.

Crux record. Hard step: the explicit-universe step of `normalize`, where sortedness is needed. Disposition: proved in LevelGeq (`listMax_dropExplicit`) and reused. Second hard step: that the abstract sort stands for `std::sort`. Disposition: proved (`normalize_sort_indep`).

## Differential test

`tests/LevelNormalizeDiff.lean` sends `fun (f : Sort A → Prop) (X : Sort B) => f X` straight to the kernel. The kernel checks `Sort B =?= Sort A` with `is_equivalent` in `quick_is_def_eq`, so acceptance is the kernel's answer. 2014 pairs: 14 hand-picked, 1500 random levels against a meaning-preserving random rewrite of themselves, 500 independent random pairs.

| | count |
|---|---|
| kernel accepted (equivalent) | 1480 |
| accepted but unequal on some assignment of 0..3 | 0 |
| rejected but equal on every assignment of 0..3 | 58 |
| mirror and kernel disagree | 0 |

`imax u 3` against `max u 3` is rejected by both, as required. CI runs the test and asserts `unsound 0, equivalence disagreements 0`.

All 58 rejected-but-equal pairs contain `imax`. They are instances of #12747 (TB-K-LEVELEQ): `normalize`'s `imax` case returns `mk_imax`'s result without flattening, sorting, deduplicating or pushing the offset inside. Examples beyond the known one: `imax (u+1) (max u1 1 1)` normalizes to `max (u+1) 1 u1`, keeping a subsumed `1`; `(imax (imax 0 (max u0 u2)) ((imax 0 u1)+1))+2` normalizes to `(max (max u0 u2) (u1+1))+2`, with the offset left outside. The gap is wider than the `imax u k` family named in the map, but has one cause and stays on the safe side.

## Limits

What is proved is the mirror. Its faithfulness rests on the reading above and on the differential test. Parameter names are `Nat`, standing in for `name::operator<`. Level metavariables are omitted. `std::sort` is assumed to meet its postcondition, which it does for a strict weak order, as `is_norm_lt` is.

## Draft node text (for the coordinator)

TB-K-LEVELNORM, parent TB-K-DEFEQ, status proved. Claim: if is_equivalent(l1, l2) answers true, l1 and l2 are equal under every assignment; normalize preserves meaning. Residual: Proved for a Lean mirror (Formalization/Kernel/LevelNormalize.lean, on the normalize mirror of LevelGeq.lean). normalize preserves meaning for every level and assignment, and is_equivalent is sound. std::sort is abstracted by its postcondition, and the abstraction is closed: an insertion sort meets it, and every sort that meets it gives the same normal form, because sorted permutations under the strict total order is_norm_lt are unique. So the mirror computes the kernel's normal form whatever std::sort returns. Level equality is structural, as the C++ operator== is. Parameter names are Nat; metavariables are omitted. Faithfulness is tested, not proved: tests/LevelNormalizeDiff.lean sends 2014 conversions Sort B =?= Sort A straight to the compiled kernel; the mirror agrees on all of them (1480 accepted), and no accepted pair differs on any assignment of 0..3. The converse is false (TB-K-LEVELEQ): 58 pairs equal on every small assignment were rejected by both, all through normalize's imax case. Proof avoids omega (tests/KernelExposure.lean). Lean: Formalization.Kernel.LevelNormalize.isort_spec, normalize_sort_indep, eval_normalizeK, isEquivalent_sound, isEquivalentK_sound. Report: reports/2026-10-02-normalize-soundness.md.
