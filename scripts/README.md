# Scripts and tests

What each script and the main tests do. The design they serve is in `README.md`; the order to run them in is in `CLAUDE.md`.

| Script | Does |
|---|---|
| `node .infra/run.mjs` | the commit gate: the kit's checks (`infra.json`) and the local map check |
| `scripts/map-check.mjs` | the kit's local check: runs `node scripts/check.mjs --check` and passes its exit code on |
| `scripts/ci-local.mjs [--job map\|lean\|gold] [--list]` | runs every step of `.github/workflows/check.yml` on this machine, read from the workflow itself |
| `scripts/lean-audit.mjs` | writes `trusted-base/lean-audit.json`, the axiom audit of every theorem a trusted-base node names (needs the closed library built) |
| `scripts/html2text.py` | HTML to plain text for `land-source.py` |
| `scripts/teaching-answer-key.mjs` | states each sampled answer's defining property in Lean and closes it with `grind` |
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
| `tests/RecBuildDiff.lean` | differential test of the recursor-construction mirror against the recursors and rules `Kernel.Environment.addDecl` installs |
| `tests/RecBuildAnnotProbe.lean` | probe: a recursor built through a non-identity `outParam` is rejected by `check_recursors` at the pin |
| `tests/KernelExposure.lean` | fails if any theorem in the closed library regains `omega`'s kernel exposure (GMP via `Nat.gcd`, nested inductives via `Lean.Syntax`) in its closure |
| `tests/LevelPredDiff.lean` | differential test of the `normalizes_to_zero` and `is_not_zero` mirrors against the compiled kernel |
| `tests/negative/comparator-attacks.sh` | adversarial cases against `lake comparator`: thirteen statement-match attacks rejected or correctly accepted, and the trust-boundary attacks B1 and B2 asserted as accepted, with the `--challenge-from-export` mitigation rejecting B1 |
| `scripts/gold.sh [export\|judge] [dir]` | the gold standard on our own theorems: exports the hand-written challenges in `challenges/` from an isolated copy, then runs `lake comparator --challenge-from-export --paranoid` against the closed library, plus two stronger challenges that must be rejected (CI jobs `challenge` and `gold`) |
| `scripts/bridges-gold.sh [dir]` | the gold standard on `Bridges/`: exports the challenges in `Bridges/challenges/` from an isolated copy (sharing only Mathlib's packages), then runs `lake comparator --challenge-from-export --paranoid` against Bridges, plus two negative controls that must be rejected; run locally, not yet a CI step |
| `tests/negative/run.sh` | seven controls: the gold-standard commands must accept a correct proof and reject a sorry, a custom axiom, `native_decide`, a changed statement, and a sorry under comparator |

CI (`.github/workflows/check.yml`) runs the map check, both builds, the sorry inventory, `lake check --paranoid` and the negative controls.
