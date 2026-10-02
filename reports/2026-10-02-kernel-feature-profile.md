# Kernel feature profile of the closed proofs

Date: 2026-10-02. Follows `2026-10-02-stratification-pilot.md`. Question: when the official kernel checks everything our closed theorems depend on, which of its features does it actually rely on? Tools are in `scripts/kernel-trace/`; data is in `reports/strat/`.

## The principle

A definitional-equality or reduction rule matters to **soundness** only when it makes a positive decision: "these are equal", or "this reduces to that". A rule that runs and answers "no" or "undecided" can only make the kernel reject something, never accept a false proof. So a proof's kernel trusted base is the set of rules that made positive decisions while checking it, not the set of functions that executed.

## Method

The same closure as the pilot was replayed through `leanchecker --from-export` under gdb: 140 theorems, 2,276 declarations, export hash in `closed-export.sha256`. There were three passes.
1. **Entry counts** for 36 kernel functions, using native gdb hit counts: about 4.5 million trapped calls (`feature-entry-counts.tsv`).
2. **Outcomes.** Each rule's return value was read at function exit. This pass was exact for the rare rules (`success-rare.tsv`). For the hot rules it was a prefix sample, because trapping every call costs too much: `success-pi.tsv` covers the first 19% of proof-irrelevance and projection calls, and `success2-partial.tsv` is a partial run sampled 1 in 50 for `Nat` and recursors.
3. **GMP attribution.** Every entry into GMP, the arbitrary-precision library, was classified by its call stack: kernel, runtime startup, or export parsing (`gmp-attribution.tsv`, `gmp-callers.tsv`).

## Results by rule

| Rule (trusted-base node) | Entered | Positive decisions | In these proofs' trusted base? |
|---|---|---|---|
| structure eta (TB-K-DEFEQ) | 398 | **0** (exact) | **no** |
| unit-like eta (TB-K-DEFEQ) | 199 | **0** (exact) | **no** |
| string-literal expansion (TB-K-NAT) | 398 | **0**, all undecided (exact) | **no** |
| `Nat.shiftLeft` on literals, `eta_expand` | 0 | 0 | **no** |
| function eta (TB-K-DEFEQ) | 412 | 9 (exact) | yes, narrowly |
| proof irrelevance (TB-K-PROP) | 33,047 | 21 in the first 6,128 (prefix) | yes, rarely |
| projection reduction (TB-K-DEFEQ) | 28,396 | about half (prefix) | yes |
| recursor and quotient reduction (TB-K-INDUCTIVE) | 325,662 | about 7% (partial sample) | yes, heavily |
| `Nat` literal arithmetic (TB-K-NAT) | 244,627 | about 2% (partial sample) | yes |
| `Nat` offset definitional equality (TB-K-NAT) | 105,844 | about 4% (partial sample) | yes |
| lazy delta unfolding, `whnf_core`, type inference | 105k / 1.29M / 637k | (core machinery) | yes |
| definitional-equality caches (TB-K-DEFEQ) | 300k stores, 139k success lookups, 5k failure lookups | (cache hits are positive decisions) | yes, heavily |

## Inductive types

All 91 inductive declarations in the closure pass through the full inductive module: positivity (194 checks), K-target detection, and the reflexivity check.

**Nested inductives.** Exactly **one** nested inductive is in the closure, `Lean.Syntax` (nested through `Array Syntax`); nested restoration ran 14 times for it. (An earlier version of this report said once; the parser had read the wrong hit count. See `2026-10-02-omega-free-test.md`.) It is there because `omega`'s proofs use `LawfulGetElem`, whose auto-param field type is `autoParam`, and `autoParam`'s type mentions `Syntax`. So the nested-inductive machinery, the site of #14576, #14582 and #14616, enters these proofs' trusted base only through one declaration that our mathematics never uses as data. The path is `dedup_go_spec._proof_1_42 → Lean.Omega.LinearCombo.coordinate_eval_1 → Lean.Omega.IntList.get_cons_zero → List.instLawfulGetElemNatLtLength → LawfulGetElem.mk → autoParam → Lean.Syntax`.

**Reflexive inductives.** `Acc` is the only reflexive inductive in the closure.

## GMP

GMP is the library whose 6.1.2 bug was exploited in the August hunt (#14833). It **is** in these proofs' trusted base, through a narrow door.

- **Export parsing** made 28,683 GMP calls and **runtime startup** made 757. The JSON parser and the runtime's initialization of core-library constants are outside the kernel's judgment, though export parsing is part of the checking pipeline.
- **The kernel** made 11,819 GMP calls, from exactly two entry points:
  - `Nat.gcd` on literals, 11,780 calls through `reduce_bin_nat_op`. The runtime's `lean_nat_gcd` goes through GMP even for small numbers. The likely source is `omega`, which normalizes coefficients by gcd.
  - `Nat.pow 2 32`, 39 calls through `reduce_pow`: the same power evaluated three times.
- **No literal in the closure is 2^63 or larger** (the largest is 2^32), so no big-number arithmetic in the usual sense occurs. The GMP code that runs is the small-number path, the best-exercised part of the library.

## What this changes in the map

- **Outside this proof set's trusted base.** Structure eta, unit-like eta, string-literal expansion and `Nat.shiftLeft` made no positive decision. A soundness bug confined to their positive branches could not have affected these proofs.
- **Inside, but narrow.** Proof irrelevance (21 decisions in the measured prefix), function eta (9), the nested-inductive module (one declaration, `Syntax`, reached only through `autoParam`), and GMP (gcd and one power of two).
- **Inside, and heavy.** Recursor reduction, `Nat` literal arithmetic, projections, delta unfolding and the definitional-equality caches. These are where the trust in these proofs actually rests, and where the 2026 cache bugs (#14806, CVE-2026-72711) lived.

## Something actionable

Proof style determines kernel exposure. Much of the narrow-but-present trust comes from one tactic: `omega` brings in `Nat.gcd` on literals (GMP) and, through `LawfulGetElem`'s auto-param, the nested-inductive module. Avoiding `omega` in a proof removes both from its trusted base. `2026-10-02-omega-free-test.md` checks this on `Level.lean`: without `omega`, its proofs need no kernel GMP call, no nested restoration and no reflexive inductive.

This is the start of a per-proof kernel-feature budget: a published theorem could carry, next to its axiom list, the list of kernel rules that made positive decisions while checking it.

## Limits

- **Coverage.** Outcomes for the hot rules are prefix or partial samples, so their rates are indicative only; that they are used at all is certain from the samples. Outcomes for the rare rules are exact.
- **Inlined code.** K-like reduction and quotient reduction are inlined into `reduce_recursor` and are not separated here.
- **Scope.** One toolchain, one closure, the official kernel only.
- **Prior art.** lean4lean's authors counted level comparisons (K102), but I found no published per-proof profile of which kernel rules decided. I have not searched exhaustively.
