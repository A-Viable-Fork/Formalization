# Formalization

Formalization is the Lean side of a typed map of mathematics. It formalizes as much of the map as it can on the way to the map's targets, including the papers the map rests on, with every layer compiled and every remaining gap carried as a named liability. It owns the Lean toolchain (`lean-toolchain`) that projects drawing on it pin to.

<!-- layers:begin -->
## Where this fits

Formalization is a Lean library and checking pipeline for any project that wants its mathematical claims proved rather than asserted. It records everything a proof trusts, keeps closed results apart from owed ones, and admits a theorem only through a pipeline that its author cannot fool. Other projects can pin its Lean toolchain so their proofs check against the same one.
<!-- layers:end -->

The machinery is general. What it formalizes is data: the results a map or a course rests on, the sources landed to receipt them, and the nodes of the trusted base. The layers, the statuses, the contract for what a claim means and the gold-standard pipeline that checks it stay the same whatever is formalized.

What is built, and what is owed, is in [`STATUS.md`](STATUS.md). What each status means, and what a claim binds to, is in [`CONTRACT.md`](CONTRACT.md).

## Layers

**1. Trusted base** (`trusted-base/`, rendered to `TRUSTED-BASE.md`). Everything a Lean theorem here relies on, from the logic's consistency down to the kernel, the runtime and the build pipeline. Each part is a node with a status (proved, redundant, receipted, assumed, open), the receipts behind it, and what it still assumes. A bug ledger records known kernel and runtime bugs, which checkers caught each, and the line at the pinned commit showing its fix. Everything else sits on this layer, so it comes first.

A kernel claim is made on a mirror: a Lean mirror of the kernel's C++ is proved against a declarative specification, a differential test runs the mirror against the compiled kernel, and non-degeneracy examples show that wrong mirrors fail.

**2. Libraries.** External Lean libraries, Mathlib first, held by subsumption: pinned and imported in a Lake workspace of their own (`Bridges/`), so their closure stays out of the kernel proofs, then audited for trust surface, definitions and non-degeneracy, and re-checked by this pipeline.

**3. Bridges and blueprints.** Decompositions of the map's results and of the papers behind them, compiled layer by layer. Closed results go in `Formalization/`, the default target: no `sorry`, only the three standard axioms, passing `lake check --paranoid` and the gold standard. Results that need a library go in `Bridges/`, held to the same floor and to a gold standard of their own (`Bridges/challenges/`, `scripts/bridges-gold.sh`). Stated-but-owed results go in `Blueprint/`, whose sorries `scripts/sorries.lean` lists as the ledger's liabilities, each naming its floor (CONTRACT.md, Floors). A result moves from the blueprint to the closed library when its last floor is paid; a blueprint statement found false is proved in corrected form and says so.

**4. Ledger.** The claim statuses of CONTRACT.md for every node, generated from the libraries and the receipts.

**Teaching** (`Teaching/`, its own library). Proofs written to be read by a learner: each theorem is the fact a practice topic of a course rests on, proved step by step with each step a named lemma and a comment saying what it does, then by one automatic tactic for comparison, with a crux record per theorem. It is held to the closed library's floor: no `sorry`, only the three standard axioms (`tests/TeachingAxioms.lean`). A course links each topic to its theorems and shows the proofs; it never runs Lean itself. A course's answer key is checked here too: sampled problems with the answers its generators computed are copied in with their hash (`tests/teaching-answer-key/`), and `scripts/teaching-answer-key.mjs` states each answer's defining property in Lean and closes it by a decision procedure.

**Audits** (`audits/`). Formalizations made elsewhere, each a Lean package of its own on this repository's toolchain, judged by the gold standard and graded for statement fidelity under CONTRACT.md. `audits/unique-games/` holds openai/math's 3SAT to Unique Games reduction (`theorem11`), its hand-written challenge, two negative controls, and a blueprint (`UGBlueprint/`) taking the theorem to the NP-hardness form of the conjecture's gap problem modulo two floors, Cook-Levin and the composition of polynomial-time TM2 computations (reports/2026-10-13-unique-games-audit.md). Audit packages are outside the default target and its axiom floor; their sorries are the audit's own liabilities.

## Two worked examples

**A proof written to be read.** From `Teaching/Foundations/Number.lean`, the fact that subtracting a negative adds, proved one named step at a time and then by one tactic:

```lean
theorem sub_neg_eq_add (a b : Int) : a - (-b) = a + b := by
  rw [Int.sub_eq_add_neg]   -- subtracting -b is adding the opposite of -b: a + -(-b)
  rw [Int.neg_neg]          -- the opposite of the opposite of b is b: a + b

/-- The same fact by one tactic: `omega` decides linear integer arithmetic outright. -/
example (a b : Int) : a - (-b) = a + b := by omega
```

`lake build Teaching` compiles it in a few seconds with core Lean alone.

**What a proof rests on, and what is refused.** A scratch file that imports the library, asks what two of its theorems depend on, tries a false variant, and states one with `sorry`:

```lean
import Teaching
open Teaching.Foundations

#print axioms sub_neg_eq_add
#print axioms neg_mul_neg'

theorem wrong (a b : Int) : a - (-b) = a - b := by omega

theorem owed (a b : Int) : a - (-b) = a - b := by sorry
#print axioms owed
```

```
$ lake env lean Demo.lean
'Teaching.Foundations.sub_neg_eq_add' does not depend on any axioms
'Teaching.Foundations.neg_mul_neg'' depends on axioms: [propext]
Demo.lean:7:51: error: omega could not prove the goal:
a possible counterexample may satisfy the constraints
  c ≤ -1
where
 c := b
Demo.lean:9:8: warning: declaration uses `sorry`
'owed' depends on axioms: [sorryAx]
```

The first proof uses no axioms at all and the second only a standard one. The false variant is refused with a counterexample (any negative `b`). The `sorry` version compiles, but its axiom list carries `sorryAx`, so the closed library's floor (standard axioms only) and the gold standard both reject it. That is what keeps an owed result in `Blueprint/` until it is paid.

## The gold standard

A theorem counts when the pipeline that admits it cannot be fooled by the theorem's author. `challenges/` holds hand-written challenge statements with no definition holes; `scripts/gold.sh` exports them from an isolated copy and runs `lake comparator --challenge-from-export --paranoid` against the closed library. Negative controls (`tests/negative/`) require the same commands to reject a `sorry`, a custom axiom, `native_decide`, a changed statement and a sorry under the comparator, and record which adversarial cases against the comparator it rejects. `tests/KernelExposure.lean` fails if a closed proof's closure reaches kernel features it is meant to avoid.

## Layout

| Path | Holds |
|---|---|
| `trusted-base/` | the nodes, receipts, bugs and landed sources, each source with its metadata and verbatim excerpts |
| `Formalization/` | the closed library |
| `Blueprint/` | stated-but-owed results |
| `Teaching/` | proofs for learners |
| `Bridges/` | results of the map that need Mathlib, in a Lake workspace of its own that pins it |
| `challenges/` | the gold-standard challenges and comparator configurations |
| `tests/` | differential tests of the mirrors, probes, the exposure test, the negative controls |
| `scripts/` | the map check, source landing, receipts, coverage, the gold standard, the local CI runner; `scripts/README.md` lists each with the tests |
| `reports/` | dated reports (`YYYY-MM-DD-topic.md`) and their working files |

`CONTRACT.md` says what each status means, the crux record, statement fidelity, subsumption and sublation, and accountability. `DISCLOSURE.md` lists the tools and computational resources used. `OUTBOUND.md` holds findings that may go upstream, each held until signed off. `TRUSTED-BASE.md` and `REPO-MAP.md` are generated; never edit them by hand.

## Running it

With Lean from `elan` on `PATH` (the version in `lean-toolchain`):

    lake build Formalization Blueprint Teaching
    lake env lean scripts/sorries.lean     # the sorry inventory
    lake check --paranoid
    GOLD_REV=WORKTREE scripts/gold.sh      # the gold standard on the working tree (needs bubblewrap)

The `Bridges/` workspace pins Mathlib and builds apart from the root:

    cd Bridges && lake exe cache get && lake build   # Mathlib's cache oleans, about 7 GB
    GOLD_REV=WORKTREE scripts/bridges-gold.sh        # the gold standard on Bridges (needs bubblewrap)

Sources land with `python3 scripts/land-source.py spec.json`, receipts with `node scripts/receipt.mjs spec.json`, at exact offsets in the landed excerpts.

## Checks

    node .infra/run.mjs          # before every commit
    node scripts/ci-local.mjs    # before every push

The first runs the shared kit in `.infra/` (configured by `infra.json`) and the local map check, which verifies receipts, nodes, bugs and pins, that every proved node names theorems in the closed library, and that `TRUSTED-BASE.md` is current. The second runs every step of `.github/workflows/check.yml` on this machine, read from the workflow itself: both builds, the sorry inventory, every differential test, `lake check --paranoid`, the negative controls and the gold standard. The gold standard on `Bridges/` is outside that workflow and is run by hand with `scripts/bridges-gold.sh` before a push that touches `Bridges/`; its challenge and solution share Mathlib's packages, so it rests on the provenance of Mathlib's cache oleans (STATUS.md, Map results). Agents start from `CLAUDE.md` (or `AGENTS.md`).

## Licence

Apache License 2.0 (`LICENSE`). Excerpts of other works in `trusted-base/sources/` keep their own licences, listed in `THIRD_PARTY.md`.
