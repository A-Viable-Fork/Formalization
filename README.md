# Formalization

The Lean side of the map. This repository owns the toolchain (`lean-toolchain`); Math_Map will pin to it once repointed. The goal is to formalize as much of the map as possible on the way to its targets, including the papers the map rests on, with every layer compiled and every remaining gap carried as a named liability.

## Layers

**1. Trusted base** (`trusted-base/`, rendered to `TRUSTED-BASE.md`). Everything a Lean theorem here relies on, from the logic's consistency down to the runtime and the build pipeline. Each part has a status, the receipts behind it, and what it still assumes. A bug ledger records the kernel and runtime bugs in the two 2026 FRO postmortems and CVE-2026-72711, which checkers caught each, and the line at the pinned commit showing its fix. Everything else sits on this layer, so it comes first.

**2. Libraries** (planned; scoped in `reports/2026-10-03-layer2-scoping.md`: Mathlib at the map's pin 380f2aa first, in a library target of its own so its `Lean.Syntax` closure stays out of `Formalization/Kernel/`). External Lean libraries held by subsumption. They are pinned and imported, then audited for trust surface, definitions and non-degeneracy, and re-checked by our pipeline.

**3. Bridges and blueprints.** Decompositions of the map's results and of the papers behind them, compiled layer by layer. Closed results go in `Formalization/`, the default target, which must pass `lake check --paranoid`; it holds proofs that two kernel universe-level predicates are exact (`Formalization/Kernel/Level.lean`), that the kernel's universe comparison `is_geq` is sound (`Formalization/Kernel/LevelGeq.lean`), that level normalization and `is_equivalent` are sound (`Formalization/Kernel/LevelNormalize.lean`), that universe instantiation preserves meaning (`Formalization/Kernel/LevelInst.lean`), that `is_prop` is exact given inference and `whnf` (`Formalization/Kernel/IsProp.lean`), that cached level data is exact and level equality structural (`LevelData.lean`), that cached term data is exact and the CVE-2026-72711 closure check passes exactly on closed terms (`ExprData.lean`), that the universe gates and uniform-occurrence check of `inductive.cpp` decide their criteria (`InductiveElim.lean`, `InductiveUniform.lean`), that the kernel's Nat literal reduction agrees with the Prelude above GMP (`NatLit.lean`), that recursor reduction applies the right rule to the right arguments (`RecReduce.lean`), that strict positivity, constructor shape and the mutual-block checks of `inductive.cpp` decide their declarative criteria (`InductivePositivity.lean`), that nested-inductive elimination is undone exactly by restoration on constructor types (`InductiveNested.lean`), that fresh free variables are fresh and the caches do not change answers within one checker (`FVarCache.lean`), that the de Bruijn operations compute substitution with the right lifting (`DeBruijn.lean`), that weak head normalization, delta and quotient reduction apply only their documented rules (`Whnf.lean`), that type inference returns the documented type for each rule and infer-only mode only skips checks (`Infer.lean`), that `is_def_eq` answers true only through its documented rules (`DefEq.lean`), that `environment::add` admits a declaration exactly when it meets the documented per-kind checks and only extends the environment, and `add_quot` installs Quot once (`Env.lean`), and that the #14806 and #14616 fixes do what they claim (`DefEqCache.lean`, `NestedGuard.lean`, over the term mirror `Expr.lean`). Stated-but-owed results go in `Blueprint/`, whose sorries `scripts/sorries.lean` lists as the ledger's liabilities (CONTRACT.md, Floors). The `is_geq` proof went through the blueprint as five floors and moved to the closed library when the last was paid. The completeness of level equivalence went the same way and now sits in the closed library (`Formalization/Kernel/LevelEquivDecide.lean`). The two proved `inductive.cpp` checks went the same way, and so did the nested round trip (`InductiveNested.lean`), whose blueprint statement turned out false and was proved in corrected form; the blueprint now owes nothing.

**4. Ledger** (planned). The claim statuses of CONTRACT.md for every node, generated from the libraries and the receipts.

**Teaching** (`Teaching/`, its own library). Proofs written to be read by a learner: each theorem is the fact one of Tutor's practice topics rests on (A-Viable-Fork/Tutor, `courses/math-foundations`), proved step by step with each step a named core lemma and a comment saying what it does, then by one automatic tactic for comparison, with a crux record per theorem. Not part of the trusted-base work, and held to the same floor: no `sorry`, only the three standard axioms (`tests/TeachingAxioms.lean`). Core Lean only until Mathlib arrives with layer 2. Tutor links each topic to its theorems (its `blueprint.json`) and shows the proofs in its tutorials; it never runs Lean itself. Tutor's answer key is checked here too: `tests/teaching-answer-key/samples.json` holds problems with the answers its Java generators computed (copied from Tutor, sha256 in `SOURCE.json`), and `scripts/teaching-answer-key.mjs` states each answer's defining property in Lean (an equation's only solution, roots as a factorisation, the same solution set for an inequality, Teaching's own `Dual` arithmetic for dual numbers), every one closed by `grind` in CI.

**Audits** (`audits/`). Formalizations made elsewhere, each a Lean package of its own on this repository's toolchain, judged by the gold standard and graded for statement fidelity under CONTRACT.md. `audits/unique-games/` holds openai/math's 3SAT to Unique Games reduction (`theorem11`), its hand-written challenge, two negative controls, and a blueprint (`UGBlueprint/`) taking the theorem to the NP-hardness form of the conjecture's gap problem modulo two floors, Cook-Levin and the composition of polynomial-time TM2 computations (reports/2026-10-13-unique-games-audit.md). Audit packages are outside the default target and its axiom floor; their sorries are the audit's own liabilities.

## Documents

- `CONTRACT.md`: what each status means, the crux record, statement fidelity, subsumption and sublation, accountability.
- `DISCLOSURE.md`: tools and computational resources.
- `TRUSTED-BASE.md`: generated; do not edit.
- `OUTBOUND.md`: findings that may go upstream, held until signed off.
- `reports/`: dated reports, starting with the pipeline smoke test.

## Scripts

| Script | Does |
|---|---|
| `scripts/land-source.py spec.json` | fetches a PDF, HTML page or text file, hashes it, writes an excerpt around each quote, emits a receipt spec |
| `scripts/receipt.mjs spec.json` | appends receipts at exact offsets in landed excerpts |
| `scripts/arena-summary.py results.json id` | derives a deterministic summary of a Lean Kernel Arena round |
| `scripts/check.mjs [--check]` | verifies receipts, nodes, bugs and pins, and that every proved node names theorems in the closed library; renders `TRUSTED-BASE.md` |
| `scripts/coverage.py [--check] [--trace]` | regenerates `trusted-base/coverage.json`, the per-function kernel coverage map and ranked proof targets (`reports/2026-10-03-kernel-coverage.md`); `--trace` re-profiles the closed library under callgrind |
| `scripts/sorries.lean` | lists every declaration in either library that uses an axiom beyond the standard three |
| `scripts/kernel-trace/` | gdb tracers for an export replay through the official kernel: level-function arguments and branches (stratification), entry counts for 36 kernel functions, rule outcomes at function exit, and GMP call attribution (feature profile) |
| `scripts/gmp-version.py` | identifies the GMP linked into the installed toolchain by matching its code against the shipped archive, checks sticky reference counts, and flags bundled kernels on an older runtime (`con-leche`) |
| `tests/LevelNormalizeDiff.lean` | differential test of the `is_equivalent` mirror against the compiled kernel, through direct `Sort` conversions |
| `tests/LevelNormalizeComplete.lean` | searches level pairs exhaustively for equal-but-rejected cases against a semantic oracle, probes each counterexample class in the compiled kernel, and checks the proposed `normalize` patch |
| `tests/LevelInstDiff.lean` | differential test of the universe-instantiation mirror against the kernel's inferred types of constant instances |
| `tests/IsPropDiff.lean` | differential test of the `is_prop` mirror, run on the kernel's own inference and `whnf`, against theorem acceptance and proof irrelevance |
| `tests/NestedGuardDiff.lean` | differential test of the `check_no_nested_aux` mirror against the kernel's reserved-prefix rejections |
| `tests/LevelDataDiff.lean` | differential test of the cached level data word, its accessors and `operator==` against the compiled runtime |
| `tests/ExprDataDiff.lean` | differential test of the cached term data word, term equality and the closure check against the compiled kernel |
| `tests/InductiveGateDiff.lean` | differential test of the inductive universe gates (field universe, large elimination, K) against the kernel |
| `tests/level-patched-kernel.sh <lean>` | runs the #12747 probes, the patched-mirror differential and the `is_geq` comparison against any `lean` binary (a from-source build with the patch; not in CI) |
| `tests/NatLitDiff.lean` | differential test of the Nat literal reduction mirror against kernel-only `rfl` checks, run at the default and a tiny `LEAN_NAT_MAX_SIZE` |
| `tests/RecReduceDiff.lean` | differential test of the recursor-reduction mirror, run on the kernel's own `whnf`, over 532 recursors and 8281 cases |
| `tests/FVarCacheDiff.lean` | observes the kernel's fresh free-variable names through type errors over 4572 declarations and compares them with the name-generator mirror |
| `tests/DeBruijnDiff.lean` | differential test of instantiation, abstraction, lifting, lowering and the `whnf_core` beta step against the compiled kernel |
| `tests/WhnfDiff.lean` | differential test of the `whnf`/`whnf_core`/delta/quotient mirror against `Kernel.whnf` |
| `tests/InferDiff.lean` | differential test of the `infer_type_core` mirror, both modes, against `Kernel.check` and proof irrelevance |
| `tests/DefEqDiff.lean` | differential test of the `is_def_eq` mirror against `Kernel.isDefEq`, every rule reached; `DEFEQ_FULL=1` for the full sample |
| `tests/EnvDiff.lean` | differential test of the `environment::add` and `add_quot` mirror against `Kernel.Environment.addDecl` |
| `tests/InductivePositivityDiff.lean` | differential test of the positivity, constructor and mutual-block mirror against `Kernel.Environment.addDecl` |
| `tests/InductiveNestedDiff.lean` | round trip of nested-inductive elimination and restoration against the constructor types `Kernel.Environment.addDecl` stores, with the two kernel probes behind the corrected statement |
| `tests/KernelExposure.lean` | fails if any theorem in the closed library regains `omega`'s kernel exposure (GMP via `Nat.gcd`, nested inductives via `Lean.Syntax`) in its closure |
| `tests/LevelPredDiff.lean` | differential test of the `normalizes_to_zero` and `is_not_zero` mirrors against the compiled kernel |
| `tests/negative/comparator-attacks.sh` | adversarial cases against `lake comparator`: thirteen statement-match attacks rejected or correctly accepted, and the trust-boundary attacks B1 and B2 asserted as accepted, with the `--challenge-from-export` mitigation rejecting B1 |
| `scripts/gold.sh [export\|judge] [dir]` | the gold standard on our own theorems: exports the hand-written challenges in `challenges/` from an isolated copy, then runs `lake comparator --challenge-from-export --paranoid` against the closed library, plus two stronger challenges that must be rejected (CI jobs `challenge` and `gold`) |
| `tests/negative/run.sh` | seven controls: the gold-standard commands must accept a correct proof and reject a sorry, a custom axiom, `native_decide`, a changed statement, and a sorry under comparator |

Run `node scripts/check.mjs --check` before every commit. CI (`.github/workflows/check.yml`) runs the map check, both builds, the sorry inventory, `lake check --paranoid` and the negative controls on every push.
