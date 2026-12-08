# Status

What is built against the design in `README.md` and `CONTRACT.md`, as of 2026-12-08 (read at the merge of `claude/gifted-gates-3blhch` at `ec4d139` into main at `a707161`, which brings `Bridges/` and the work of `reports/2026-11-06-map-intake-stress.md` to main). Update this file when the state changes; the README stays as the design. Counts for the trusted base are regenerated in `TRUSTED-BASE.md` by `node scripts/check.mjs`.

## Toolchain

`leanprover/lean4:v4.35.0-rc3`, kernel source read at commit `470d5ce`. A-Viable-Fork/Math_Map will pin to this toolchain once repointed.

## Layers

| Layer | State |
|---|---|
| 1. Trusted base | built: 41 nodes (proved 23, redundant 6, receipted 7, assumed 0, open 5), 535 receipts from 56 sources, 13 bugs in the ledger, from the two 2026 FRO postmortems and CVE-2026-72711 |
| 2. Libraries | begun: Mathlib at Math_Map's pin `380f2aa`, scoped in `reports/2026-10-03-layer2-scoping.md`, is required by `Bridges/`, a Lake workspace of its own, so its `Lean.Syntax` closure stays out of the root workspace (whose `lakefile.toml` has no `require`). Its oleans come from the cache; the scoping's audit steps 2 to 7 (source build, census, per-declaration checks) are owed |
| 3. Bridges and blueprints | the closed library holds the kernel proofs below; `Bridges/` holds the Laplace transform for the map's D6-086, D6-073 and D2-028; `Blueprint/` holds no `sorry` and owes nothing |
| 4. Ledger | planned, not built |
| Teaching | five files under `Teaching/Foundations/` (Algebra, Functions, Geometry, Logic, Number), for A-Viable-Fork/Tutor's `courses/math-foundations`; core Lean only until Mathlib arrives with layer 2 |

The kit's axiom audit (`trusted-base/lean-audit.json`) covers 409 declarations named by trusted-base nodes: 409 proved, 0 stated.

## Closed proofs

In `Formalization/Kernel/`, over Lean mirrors of the kernel's C++, most with a differential test against the compiled kernel (`scripts/README.md`):

- `Level.lean`: two universe-level predicates are exact. `LevelGeq.lean`: the universe comparison `is_geq` is sound. `LevelNormalize.lean`: level normalization and `is_equivalent` are sound. `LevelEquivDecide.lean`: the completeness of level equivalence. `LevelInst.lean`: universe instantiation preserves meaning. `LevelData.lean`: cached level data is exact and level equality structural.
- `IsProp.lean`: `is_prop` is exact given inference and `whnf`.
- `ExprData.lean`: cached term data is exact, and the CVE-2026-72711 closure check passes exactly on closed terms.
- `InductiveElim.lean`, `InductiveUniform.lean`: the universe gates and uniform-occurrence check of `inductive.cpp` decide their criteria. `InductivePositivity.lean`: strict positivity, constructor shape and the mutual-block checks decide their declarative criteria. `InductiveNested.lean`: nested-inductive elimination is undone exactly by restoration on constructor types (its blueprint statement was false and was proved in corrected form).
- `NatLit.lean`: Nat literal reduction agrees with the Prelude above GMP. `RecReduce.lean`: recursor reduction applies the right rule to the right arguments. `RecBuild.lean`, `RecBuildProof.lean`: recursor construction installs exactly the textbook eliminator on non-nested blocks.
- `FVarCache.lean`: fresh free variables are fresh, and the caches do not change answers within one checker. `DeBruijn.lean`: the de Bruijn operations compute substitution with the right lifting.
- `Whnf.lean`: weak head normalization, delta and quotient reduction apply only their documented rules. `Infer.lean`: type inference returns the documented type for each rule, and infer-only mode only skips checks. `DefEq.lean`: `is_def_eq` answers true only through its documented rules.
- `Env.lean`: `environment::add` admits a declaration exactly when it meets the documented per-kind checks and only extends the environment, and `add_quot` installs Quot once.
- `DefEqCache.lean`, `NestedGuard.lean`: the #14806 and #14616 fixes do what they claim, over the term mirror `Expr.lean`.

The `is_geq` proof, the completeness of level equivalence, the two `inductive.cpp` checks and the nested round trip each went through the blueprint as floors and moved to the closed library when the last was paid.

## Map results

In `Bridges/Bridges/Laplace.lean`, over Mathlib `380f2aa`: the one-sided and two-sided Laplace transforms from the Mellin transform, with half-plane convergence under an exponential bound, linearity, convolution to product, the derivative rule, the initial and final value theorems (and a counterexample to the final value theorem's converse) and Bromwich inversion. 35 theorems on the standard axioms, each statement with a non-degeneracy instance; the closure accepted by all six kernels of `lake check --from-export --paranoid` (`reports/2026-11-06-map-intake-stress.md`, section 8). The 23 theorems the map's claims rest on pass the gold standard (`scripts/bridges-gold.sh` over `Bridges/challenges/`, both negative controls rejected), so they are proved in the ledger's sense, over Mathlib's cache oleans. That is the limit of the check: the challenge package is built from a copy of `Bridges/challenges/` alone, but it reads Mathlib through the same packages as the solution (a link to `Bridges/.lake/packages`), so the challenge and the solution share Mathlib's oleans, and where those oleans came from is unsettled until the layer-2 scoping's step 2 compares a source build against the cache. Readings: run once on 2026-11-06 (`reports/intake/bridges-gold.txt`); run again on 2026-12-08 at the merge commit `ec8c8fd` (`GOLD_REV=HEAD`): the same verdicts, gold accepted by all six kernels in 359 s, both negative controls rejected, 457 s in all, on a fresh cache fetch and a machine shared with `ci-local.mjs`.

## Owed

- The five open trusted-base nodes: TB-ROOT, TB-K-LEVELEQ (level equivalence is incomplete in the kernel), TB-RUNTIME (reference counting, memory, GMP), TB-VERIFIED (a verified kernel) and TB-STATEMENT (statement fidelity, open by nature).
- Layer 2: the scoping's audit steps for Mathlib (a source build against the cache, the census, per-declaration closures); a CI step for `scripts/bridges-gold.sh` (it needs Mathlib's cache on the runner); a ruling on how a theorem here becomes a formal link in Math_Map (draft note `reports/intake/to-math-map.md`). Layer 4, the ledger.
- Findings held in `OUTBOUND.md` until the operator signs off.

## CI

GitHub Actions minutes are held [ruling: operator, 2026-10-10]; the local gate (`node .infra/run.mjs`) and `node scripts/ci-local.mjs` are the checks of record until it is lifted. `scripts/bridges-gold.sh` is not among the steps `ci-local.mjs` runs, since it reads the workflow and the workflow has no Bridges job; it is run by hand before a push that touches `Bridges/`, after `cd Bridges && lake exe cache get` (about 7 GB) and with `bubblewrap` installed.
