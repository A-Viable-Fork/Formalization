# Status

What is built against the design in `README.md` and `CONTRACT.md`, as of 2026-10-23 (read at the merge of main into PR #8, branch head 97d2ece). Update this file when the state changes; the README stays as the design. Counts for the trusted base are regenerated in `TRUSTED-BASE.md` by `node scripts/check.mjs`.

## Toolchain

`leanprover/lean4:v4.35.0-rc3`, kernel source read at commit `470d5ce`. A-Viable-Fork/Math_Map will pin to this toolchain once repointed.

## Layers

| Layer | State |
|---|---|
| 1. Trusted base | built: 41 nodes (proved 23, redundant 6, receipted 7, assumed 0, open 5), 535 receipts from 56 sources, 13 bugs in the ledger, from the two 2026 FRO postmortems and CVE-2026-72711 |
| 2. Libraries | planned, scoped in `reports/2026-10-03-layer2-scoping.md`: Mathlib at Math_Map's pin `380f2aa` first, in a library target of its own so its `Lean.Syntax` closure stays out of `Formalization/Kernel/`. No library is imported yet (`lakefile.toml` has no `require`) |
| 3. Bridges and blueprints | the closed library holds the kernel proofs below; `Blueprint/` holds no `sorry` and owes nothing |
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

## Owed

- The five open trusted-base nodes: TB-ROOT, TB-K-LEVELEQ (level equivalence is incomplete in the kernel), TB-RUNTIME (reference counting, memory, GMP), TB-VERIFIED (a verified kernel) and TB-STATEMENT (statement fidelity, open by nature).
- Layer 2, starting with Mathlib; layer 4, the ledger.
- Findings held in `OUTBOUND.md` until the operator signs off.

## CI

GitHub Actions minutes are held [ruling: operator, 2026-10-10]; the local gate (`node .infra/run.mjs`) and `node scripts/ci-local.mjs` are the checks of record until it is lifted.
