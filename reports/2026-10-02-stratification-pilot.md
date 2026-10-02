# Stratification pilot: what checks the proofs about the level code?

Date: 2026-10-02. Question: our proofs about the kernel's level functions (TB-K-LEVEL, TB-K-LEVELGEQ) are checked by the same kernel. Are those proofs just circular, or does checking them rest on something smaller than what they prove? Tools: `scripts/kernel-trace/`. Data: `reports/strat/`. New receipts: K098 to K102.

## Method

1. **Export.** The dependency closure of all 140 theorems in the closed library was exported with the bundled exporter (sha256 in `closed-export.sha256`). The closure has 2,276 declarations: 91 inductive types, the quotient primitives, 54 `Nat` literals, 30 string literals, 296 projections and 443 `let`s. It contains only 52 distinct universe-level nodes.
2. **Replay under trace.** The export was replayed through the official kernel (`leanchecker --from-export`, the command `lake check` uses) under gdb. Breakpoints sat at the entry of the six level functions in `libleanshared.so`; the library keeps its static symbols and debug info at the pin. Each argument's Lean object tree was decoded from memory and logged: 63,753 calls, 605 distinct (`calls-distinct.tsv`).
3. **Classify.** `classify.py` is a Python port of the C++ paths. It classifies each call by the branch it takes and the answer it gives. Its `is_geq` answers on all 26 distinct calls were checked by hand against the context they came from.

## Results

| Function | Calls | What it was actually asked |
|---|---|---|
| `normalizes_to_zero` | 35,860 | Answered **true only on a literal `zero`** (1,396). Every other answer was false: `succ` 34,132, `max` 208, parameter 122, `imax` 2. |
| `is_not_zero` | 25,986 | `zero` 15,582 and parameter 3,398 (false); `succ` 5,371 and `max` 998 (true); `imax` 637 (false, by its right side). |
| `is_equivalent` | 612 (32 distinct) | 7 structurally equal; 23 equal after `normalize`; 2 not equal. |
| `is_geq` | 193 (26 distinct) | 21 true, 5 false. The false ones are four `0 ≥ …` checks on Prop-valued inductives, which `normalizes_to_zero` then accepts, and `u ≥ v`. **No `imax` reached it.** |
| `normalize` (inside the two above) | 1,102 | Max branch 62 times; the sort reordered arguments 27 times; an explicit universe was subsumed and dropped 19 times. **Never two or more explicit universes in one `max`. Never an `imax`.** |

## What this shows

**The hard cases the proofs are about were not used to check the proofs.** Two cases make the level code delicate, and neither occurred.

1. **Non-syntactic zero.** `normalizes_to_zero` answering true on something that is zero without being syntactically `zero`, such as `imax 1 0`. That is the case behind #14613, and the hard direction of `normalizesToZero_iff`. While checking our proofs, the kernel only ever said "zero" to a literal `zero`.
2. **Several explicit universes in one `max`.** `normalize` sees two or more explicit universes in one `max`. This is the only situation where a wrong sort order makes `normalize` unsound, and it is the hard step of the `is_geq` proof. With at most one explicit universe, a wrong order can only cost completeness, because the explicit drop and the same-base deduplication each keep the larger argument either way.

The sort and the single-explicit drop did run (27 and 19 times). So `normalize` is self-supporting only through a fragment that is sound under any argument order.

**So the circularity is real but stratified.** The level code checked its own correctness proofs, but only through branches whose soundness is readable in a line or two: "kind is `zero`, answer true", and "keep the larger of two". The proofs then establish the delicate branches. It is a bootstrap from a trivial fragment to the whole function, not a function vouching for itself.

**Scope of the claim.** This holds for this closure, on this toolchain, in the official kernel. It is a measurement on one run (the replay is deterministic), not a proof that the fragments are closed under all inputs. The other five checkers implement levels differently (lean4lean uses its own complete procedure, K101), so they do not share this fragment structure. The trivial fragment itself is trusted by reading, not proved.

## Prior art found during the pilot

- **lean4lean already verifies level operations.** `Verify/LevelStd.lean` proves semantic soundness of the universe-level operations in Lean's standard library (K098), including soundness of `geq`'s core (K100). Its proof architecture matches ours almost lemma for lemma; it too uses the sort only through permutation and sortedness (K099).
- **The difference is the target.** lean4lean verifies the Lean-side implementation; we verified a mirror of the C++ kernel's `level.cpp`, which the official kernel actually runs. The two implementations differ (K101; #12747's second bug is C++-only). TB-K-LEVELGEQ is therefore a C++ counterpart of an existing result, not a first.
- **Our finding that the sort is load-bearing for soundness** is implicit in their proof's use of sortedness. As a stated hazard for the C++ (with the `max 3 (max 1 u)` example), I have not seen it written down elsewhere, but I would not call it new.
- **Level census.** lean4lean's authors also counted level comparisons over Lean, Std and Batteries: 522k comparisons, 99.8% of the levels reaching them `imax`-free (K102). Ours is consistent: zero `imax` reached `normalize` or `is_geq`. What their census did not measure is which branches decided each call, and that is the stratification question.

## Is this worth doing for the whole kernel?

The pilot answered with structure, not "everything touches everything". For the level module, checking our proofs needed only a syntactically trivial fragment of the functions being proved.

Two cautions before scaling up.
- **The level module is the easy case.** Its functions have a crisp semantics and narrow inputs. `whnf` and `is_def_eq` will be exercised in their full generality by almost any proof, so the same measurement there may well say "self-supporting through the whole function". That would be a real, if less pleasant, answer.
- **The method transfers directly.** gdb on the kernel's static symbols, a decoder, and a classifier per function. It turns "is it circular?" into a branch-coverage measurement per node, which is cheap to run.
