# The omega-free test: proof style changes a proof's kernel trusted base

Date: 2026-10-02. Follows `2026-10-02-kernel-feature-profile.md`, which ended with an untested claim: avoiding `omega` would plausibly remove `Nat.gcd` on literals (GMP) and the nested-inductive module from a proof's kernel trusted base. This tests it causally on `Formalization/Kernel/Level.lean`. Data: `reports/strat/omega-free/`. Tools: `scripts/kernel-trace/`.

## The intervention

`Level.lean` proves that `normalizes_to_zero` and `is_not_zero` are exact (TB-K-LEVEL). Its proofs used `omega` for facts about `Nat.max`. They now use four small lemmas proved by cases on `Nat.max_def`: `le_nmax_left`, `le_nmax_right`, `nmax_le` and `nmax_eq_zero`. The theorem statements are unchanged, and the axioms are still `propext`, `Classical.choice` and `Quot.sound`.

Removing the literal `omega` calls was not enough. One `simp` call closed a goal `x ≤ x` through `Lean.Grind.instIsPreorderNat`, and that instance's proof uses `omega`. The closure still contained all of `Lean.Omega` until that step was written as `Nat.le_refl`. So a proof can depend on a tactic without calling it, and only the closure shows this.

## Closures

The same 36 theorems were exported twice from the same toolchain, once from each version of the file (hashes in `exports.sha256`).

| | with `omega` | without |
|---|---|---|
| declarations (incl. constructors, recursors) | 1,656 | 444 |
| inductive types | 76 | 28 |
| `Lean.Omega.*` declarations | 162 | 0 |
| `Lean.Syntax` (the only nested inductive) | present | absent |
| `LawfulGetElem`, `autoParam` | present | absent |
| `Nat.gcd` | present | absent |
| `Acc` (the only reflexive inductive) | present | absent |

## Kernel replay

Both exports were replayed through `leanchecker --from-export` under gdb with the feature-profile breakpoints (`omega-free-entry-counts.tsv`) and the GMP attribution pass (`gmp-old.tsv`, `gmp-new.tsv`).

| | with `omega` | without |
|---|---|---|
| nested-inductive restoration (`restore_nested`) | 14 calls | **0** |
| `Nat.pow` on literals (`reduce_pow`) | 3 | **0** |
| GMP calls from the kernel | 1,049 (gcd 58, pow 3, plus their allocation) | **0** |
| GMP calls from export parsing | 16,588 | 4,874 |
| GMP calls at runtime startup | 709 | 757 |
| `whnf_core` entries | 314,487 | 31,878 |
| proof-irrelevance tries | 10,000 | 1,258 |
| function-eta tries | 200 | 174 |

`Nat.pow 2 32` also came in with `omega`: the full closure's three `reduce_pow` calls are the same three seen here.

## Verdict

**Confirmed, for this file.** Without `omega`, the kernel never computes on literals through GMP, never runs nested-inductive restoration, and never sees a reflexive inductive. That takes these proofs outside the trusted base of the 2026 nested-inductive bugs (#14576, #14582, #14616) and of the GMP class (#14833). Export parsing still uses GMP, but on the parser's side, outside the kernel's judgment.

**What stays.** Recursor reduction, `Nat` literal arithmetic on small numbers (the native path), delta unfolding, projections, proof irrelevance and the definitional-equality caches. These are smaller by a factor of about ten, but they are what any proof needs. Function eta barely changed (174 tries against 200), so it belongs to the mathematics rather than to `omega`.

**What it costs.** Thirteen lines of lemmas and somewhat longer proofs. `tests/KernelExposure.lean`, now in CI, fails if any theorem in `Formalization.Kernel.Level` regains `Lean.Omega`, `Lean.Syntax`, `Nat.gcd` or `LawfulGetElem` in its closure.

## Correction to the feature profile

`feature-entry-counts.tsv` recorded `restore_nested` as 1 call. The raw gdb output says 14. The parser read the hit count of the following catchpoint instead. The other 35 counts are correct. There is still exactly one nested inductive (`Lean.Syntax`), and restoration ran 14 times for it. The TSV and the report are corrected.

## Limits

As first written, this covered one file, and `LevelGeq.lean` still used `omega` 41 times. The addendum below extends the result to the whole closed library. Core-library lemmas proved with `omega` are reached silently, as the `Grind` instance showed. The guard catches regressions only for the names it lists.

## Addendum, 2026-10-02: the whole closed library

`LevelGeq.lean` is now written without `omega` too. The statements are unchanged, and the axioms are still the standard three. The rewrite used three kinds of change.

- **Arithmetic.** Most of the 41 calls closed facts about `max` after a case split. They are replaced by core `max` lemmas that are themselves `omega`-free (checked one by one), plus a small tactic, `mx_le`, that splits a `max` on the left and descends into a `max` on the right. `Nat.max_self` is the one core lemma here whose closure reaches `Lean.Syntax`, so it is proved locally as `nmax_self`. Size bounds for termination come from six small lemmas about `sizeOf`.
- **A hidden entry: automatic termination proofs.** `isGeq` and `isGeqCore` are mutually recursive, and with no termination hint Lean proved termination itself, with a tactic that calls `omega`. Those six theorems stayed exposed after every explicit `omega` was gone. They now carry the measure `2 * fuel` (plus one for `isGeqCore`), and its decrease is proved directly.
- **A hidden entry: `simp`.** Three `simp` calls reached `Lean.Grind.instIsPreorderNat`, the same instance as in `Level.lean`. They are now explicit.

`tests/KernelExposure.lean` now covers the whole closed library: 153 theorems, 0 exposed. All existing tests give the numbers they gave before:
- the property test: 4,000 pairs, 0 violations;
- the `is_geq` differential: 630 accepted and 85 rejected early, 0 disagreements;
- the predicate differential: 0 disagreements;
- the gap test: both gap cases are still rejected.

So the definitions behave identically.

**Closure of the same 140 theorems as the feature profile** (`closed-new.ndjson`; hash in `exports.sha256`):

| | with `omega` | without |
|---|---|---|
| declarations | 2,492 | 1,520 |
| inductive types | 91 | 58 |
| `Lean.Omega.*` | 166 | 0 |
| `Lean.Syntax`, `LawfulGetElem`, `Nat.gcd` | present | absent |
| `Acc` | present | **present** |

`Acc` stays for a legitimate reason. `normLt`, `normalize`, `normLt_iff` and `isGeq` are defined by well-founded recursion, which is built on `Acc`. The reflexive-inductive check therefore remains in the library's trusted base. Making those definitions structural would remove it; that is not attempted here.

**Kernel replay** (`omega-free-full-entry-counts.tsv`, `gmp-full-new.tsv`):

| | with `omega` | without |
|---|---|---|
| GMP calls from the kernel | 11,819 | **0** |
| nested-inductive restoration | 14 | **0** |
| `Nat.pow` on literals | 3 | **0** |
| `Nat` literal reduction (`reduce_nat`) | 244,627 | 16,624 |
| `whnf_core` entries | 1,292,787 | 221,835 |
| proof-irrelevance tries | 33,047 | 9,371 |
| GMP calls from export parsing | 28,683 | 19,430 |

**Verdict: confirmed for the closed library.** Checking every closed theorem now needs no kernel GMP arithmetic and no nested-inductive restoration. Those are the sites of the 2026 GMP exploit (#14833) and of the nested-inductive bugs (#14576, #14582, #14616). Both now sit outside the closed library's trusted base. GMP still runs in the export parser, outside the kernel's judgment.

**Scope.** The claim is about what each closed theorem depends on. `lake check --paranoid` re-checks the whole environment the library is built in: 58,300 declarations, including Lean's core library, which contains `Lean.Syntax`. That run still exercises the nested-inductive code, through core declarations no closed theorem uses. All six kernels accept the rewritten library.
