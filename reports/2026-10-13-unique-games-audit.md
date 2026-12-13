# The Unique Games theorem through the gold standard

Date 2026-10-13. Evidence marks: **read**, **secondary**, **inferred**, **recalled**, **unknown**. Verdicts: confirmed, marginal, plausible, needs refinement, dead. Package: `audits/unique-games/`.

## Question

openai/math (commit `fd4aeeb`) proves `OAI.UniqueGamesTheorem.theorem11`: for every pair of errors in (0, 1/2), one polynomial-time reduction from binary 3SAT to Unique Games with completeness at least 1 - ε and soundness at most δ. Philosophy's floor check (branch `claude/project-thread-1wb1oc`, `analysis/unique-games-lean-floor-0_1.txt`) showed that it compiles on its own toolchain and rests on the three standard axioms. That leaves three questions this report answers:

1. Does the proof pass this repository's gold standard: a hand-written challenge, built where the audited code cannot reach it, compared by `lake comparator --challenge-from-export --paranoid` with six kernels?
2. Does the compiled statement say what the conjecture needs (statement fidelity, CONTRACT.md)?
3. What exactly stands between `theorem11` and the Unique Games Conjecture, stated in Lean?

## Method

**Port.** `lake comparator` ships from v4.35.0 (absent at the v4.34.1 tag, read), so the source was landed verbatim (`SOURCE.json`, 478 files, Apache-2.0) and ported to this repository's toolchain v4.35.0-rc3 on Mathlib `380f2aa`, Math_Map's pin. Five files changed, each listed in `audits/unique-games/PORT.md`: one narrowed import in `Model.lean`, the binder `given` quoted as `«given»` (now a keyword) in three files, and six tactic lines removed where stronger `congr` and `simp` already close the goal. No definition or statement changed. The ported library builds (3053 jobs) and `#print axioms OAI.UniqueGamesTheorem.theorem11` gives `[propext, Classical.choice, Quot.sound]` (read, `UGBlueprint/Axioms.lean`).

**Mathlib from source.** Mathlib's cache host is outside this session's network policy, so both Mathlib builds (the audited package's and the challenge's) were built from the pinned source.

**Gold standard** (`audits/unique-games/gold.sh`, after `scripts/gold.sh`). `challenge/` holds `theorem11` with a `sorry` proof and every definition its statement mentions, read line by line against `Model.lean`. The script copies `challenge/` alone into an empty directory, fetches Mathlib there from the pinned revision, builds it there (so no audited module ever runs in that tree), checks that Mathlib's checkout is at `380f2aa` and unmodified, and exports with `leanexport`. The comparator then judges the audited package against that export. Two negative controls go through the same path: `theorem11` for errors up to 1 (a stronger statement), and the source language with satisfiability dropped (a redefinition).

## Results

| Run | Expected | Result |
|---|---|---|
| Challenge build and export, isolated | builds | built in 1606 s; export 475,896 lines (read, `/out/build.log` of the run) |
| `negative-stronger-statement` | reject | **rejected**, exit 1, "statement do not match" on `theorem11`, 72 s (read) |
| `negative-redefined-language` | reject | **rejected**, exit 1, "Const does not match" on `BinaryLanguage.language`, 74 s (read) |
| `gold`, `--paranoid` | accept | **not accepted**, exit 1, 853 s. The sandboxed build passed and the comparator ran every kernel, so the statement and its closure matched the challenge (inferred from comparator's order: the negatives stop at the match, before any kernel). Lean paranoid, lean4lean (61,262 declarations), con-leche and con-ron (61,261 each, `--verified`) and the Lean default kernel **accept**. nanoda **aborted** on a stack overflow (exit 134), which the comparator counts as a rejection (read, the run's `gold.log`) |
| nanoda alone, outside the comparator | accept | **no verdict**. nanoda 0.4.17 rebuilt from source (`ammkrn/nanoda_lib` at `c940207~1`, version line 0.4.17) with its thread stack raised from 16 MiB to 1 GiB, the only change, run on a `leanexport` of the same theorem from the audit package: killed at 15 GB (the session's memory limit) with four threads; with one thread and an unlimited stack, killed at 15 GB after 5 min 45 s (read, kernel OOM log) |

**Verdict on the gold standard: marginal.** Five kernels accept and the statement matches; the gate as defined needs all six, and nanoda gave no verdict within 16 MiB of stack or 15 GB of memory. This matters more than one kernel in six: nanoda is the only one of the six outside the Lean runtime, so it alone covers the runtime classes (GMP, reference counts; TRUSTED-BASE.md, TB-RUNTIME and TB-INDEP). What would close it: a run on a machine with more memory, or the declaration nanoda recurses on, found by checking the export in pieces, and then either a nanoda fix (an outbound item) or a recorded exception with its reason.

## Statement fidelity

Read against `Model.lean` (the statement's whole vocabulary) and Mathlib at `380f2aa`. Khot's conjecture, in the form used here (recalled; Math_Map D8-X09 records it): for all ε, δ > 0 there is an alphabet size q such that distinguishing Unique Games instances over q labels with value at least 1 - ε from those with value at most δ is NP-hard.

| Point | Reading | Grade |
|---|---|---|
| Source language | `BinaryLanguage.language x` holds exactly when `x` decodes, with canonical names and no trailing bits, to a list of three-literal clauses that some assignment satisfies (read). Repeated variables and literals are allowed, which is still 3SAT. Non-decoding inputs are NO instances and must go to games of value at most δ | confirmed |
| Non-degeneracy of the source | `[false]` is in the language (the empty formula) and `[]` is not, both proved (`UGBlueprint/Hardness.lean`) | confirmed (proved) |
| Value of a game | `countSatisfied labeling constraints / constraints.length` over labelings `Fin vertices → Fin q`; `Instance.nonempty` keeps the denominator positive; completeness is ∃ labeling ≥ 1 - ε, soundness ∀ labeling ≤ δ (read) | confirmed |
| Constraint class | translation games over (Z/2)^s on simple bipartite graphs without parallel edges (read). A subclass of Unique Games, so hardness for it is hardness for Unique Games (inferred, immediate) | confirmed, stronger than needed |
| Order of quantifiers | alphabet, dimension, coordinates, machine and polynomial are fields of `BinaryGapReduction ε δ`, so they are fixed before the input (read) | confirmed |
| Errors in (0, 1/2) | the conjecture is monotone in ε and δ; `ugHard` derives every positive pair from (min ε 1/4, min δ 1/4) | confirmed (proved) |
| Machine model | Mathlib's `TM2ComputableInPolyTime id gameBits construct`: a `FinTM2` reading the raw input bits writes `gameBits (construct x)` within `p(|x|)` steps (read). Mathlib's `FinTM2` asks finiteness of the input alphabet only (`Γk₀Fin`, read at `380f2aa`); a machine with an infinite work alphabet could store unbounded data per cell. The statement closes this with its own field `finiteAlphabet : ∀ k, Finite (Γ k)` (read) | confirmed; the guard is load-bearing |
| Output encoding | `gameBits` writes every number in unary; that only lengthens the output a polynomial-time machine must write, so it strengthens the requirement (inferred). The bits determine the instance: `gameBits_injective`, proved (`UGBlueprint/Encoding.lean`), so the machine's output fixes the game the gap is claimed for | confirmed (proved) |
| Time measured on raw bits | `ea = id` on `List Bool`, so time is polynomial in the input length including sparse binary names (read) | confirmed |

**Verdict on `theorem11`'s statement: confirmed** as a faithful polynomial-time gap reduction from 3SAT to Unique Games with a fixed alphabet, in Mathlib's TM2 model with finite tape alphabets.

## From the theorem to the conjecture

`UGBlueprint/Hardness.lean` states the conjecture as `UGHard ε δ`: one alphabet size such that every NP language reduces in polynomial time to the gap on general permutation games. NP is defined in the verifier form over the same machine model (`InNP`: a polynomial witness bound and a TM2 verifier with finite alphabets, polynomial in instance plus witness). `ugHard : ∀ ε δ > 0, UGHard ε δ` is proved from `theorem11` and two floors stated with `sorry`:

| Floor | Statement | Hard step | Status |
|---|---|---|---|
| `cookLevin` | `NPHard BinaryLanguage.language` | encoding a polynomial-time TM2 verifier's run as a 3-CNF under openai/math's codec | stated (liability) |
| `polyComputable_comp` | polynomial-time computations with finite alphabets compose | running two `FinTM2` machines in sequence, the time bound p(q(n)) plus copying | stated (liability) |

`#print axioms` shows `sorryAx` in `ugHard` and in the two floors only; `theorem11` and `gameBits_injective` rest on the three standard axioms (read). Crux records are in the file's header. Mathlib at `380f2aa` has no NP, no Cook-Levin and no composition lemma for `TM2ComputableInPolyTime` (read: `Mathlib/Computability/` lists none; `Computable.lean` defines the predicates, the identity machine and nothing that composes).

This replaces the review's two informal premises (Philosophy `reviews/MM-DR-002-REVIEW.md`; Math_Map D8-X09) with Lean statements. The review's second premise, that Mathlib's TM2 polynomial time is the usual one, becomes a fidelity point about `InNP` and `PolyComputable` rather than a theorem: they are the textbook verifier and many-one definitions read in this model (inferred).

**Verdict on the conjecture: plausible, with the gap located.** Proved in Lean from `theorem11` and two stated floors. Paying `polyComputable_comp` is routine machine engineering; paying `cookLevin` is the real work, a formal Cook-Levin over Mathlib's TM2 (Isabelle has one, Balbach 2023, recalled; Lean has none at this Mathlib, read).

## Owed

- nanoda's verdict on the solution (above): a larger machine, or the declaration it recurses on.

- A non-degeneracy check for `InNP`: a language shown to be in NP (for example the empty language, by a machine that clears its input and writes `false`), so that `UGHard` is not vacuous through an empty NP. Without it, `UGHard` would hold trivially if `InNP` held of nothing.
- The two floors above.
- Math_Map D8-X09's conditions can cite this report for the premises now stated in Lean; that is a change to the public map, proposed, not made.
