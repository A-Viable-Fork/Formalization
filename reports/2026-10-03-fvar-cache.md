# Fresh free variables and the kernel caches: the other half of the cache invariant

Date: 2026-10-03. Target: "free-variable inference and its cache" (unit 5, `fvar-inference`, CVE-2026-72711) of `reports/2026-10-03-kernel-coverage.md`, and the residual of TB-K-DEFEQ: every kernel cache is sound only if free variables are globally unique with fixed types. TB-K-EXPRDATA proved the free-variable half (after the closure check, the checker meets only free variables it introduced). This report covers the other half, fresh names being fresh.

Files: `Formalization/Kernel/FVarCache.lean` (798 lines, 48 theorems), `challenges/Challenges/Kernel/FVarCache.lean` (18 claims added to `challenges/comparator.json`, no definition holes, no derived instances), `tests/FVarCacheDiff.lean` (added to CI), staged receipts `reports/fvarcache/receipts-pending.json` (K360 to K389, landed by `reports/fvarcache/land.py`).

## Sources

type_checker.cpp, type_checker.h, local_ctx.cpp, local_ctx.h, environment.cpp, inductive.cpp, expr_maps.h and expr_eq_fn.h were fetched at 470d5ce. Every git blob hash matches `trusted-base/kernel-inventory.json`. util/name_generator.h and util/name_generator.cpp are outside the inventory (it covers src/kernel, src/runtime and lean.h); their sha256 are `eb5cb15b…0858` and `2f007016…b987`, recorded in the new sources `lean4-470d5ce-name_generator_h` and `lean4-470d5ce-name_generator`. New excerpts: `excerpt-fvarcache.txt` of type_checker, type_checker_h, environment and inductive, and new sources local_ctx_h, expr_maps_h and expr_eq_fn_h.

## What the C++ does

**Name generation.** A `name_generator` holds a prefix and an `unsigned` index that starts at 0 (K376). `next()` returns `prefix.idx` and increments the index. When the index reaches `UINT_MAX`, the prefix becomes `prefix.UINT_MAX` and the index restarts at 0 (K377). The header states the contract: names are unique if the prefix is independent of all other names (K380). Prefixes are registered once at initialization: `_uniq`, `_kernel_fresh` (K361, K362), `_ind_fresh` and `_nested_fresh` (K386, K387). Uniqueness of registration is only a `lean_assert` (K378), so release builds do not check it, but the four prefixes are distinct string literals.

**Seeding and lifetime.** Every `type_checker::state` is constructed with `m_ngen(*g_kernel_fresh)` (K360). So every checker draws `_kernel_fresh.0`, `.1`, ... and names are predictable across checkers. The state owns the generator and every cache: `m_infer_type[2]`, `m_whnf_core`, `m_whnf`, `m_success`, `m_failure` and `m_unfold` (K371). The local context belongs to the `type_checker` object (K372). A checker built from an environment allocates a new state (K370). The only constructor that shares a state is marked as used only by the old compiler (K373). Lifetimes on the kernel paths:

- A safe definition, an opaque or a theorem uses one checker for both type and value (K381, K383).
- An unsafe definition uses a second checker for the value (K382), whose names restart at 0.
- A theorem also runs `is_prop` on its type. That call infers with `infer_only`, which goes through the second inference cache and draws names again.
- `add_mutual` uses one checker for all headers and one for all values.
- inductive.cpp builds a new checker for every call (`tc()`, K384). Its initial local context holds the module's `_ind_fresh` parameters (K385).

**Free variables.** These enter only through `mk_local_decl(g, ...)`, which names the variable `g.next()` (K374, K375). Its callers are `infer_lambda`, `infer_pi`, `infer_let`, `is_def_eq_binding` and `eta_expand` (K364 to K366, K368, K369). Each saves the local context with `flet<local_ctx>` and restores it on exit. So the context is a stack: it is not append-only, and it forgets names that the caches still remember.

**Inference cache.** `infer_type_core` looks up `(infer_only, e)` before it dispatches (K080), so `infer_fvar`'s context check (K363) runs only on a miss. The cache is written with the answer computed in the current context (K367) and nothing is stored on an exception. Keys compare with `operator==` (K388), which is `is_equal` (K389): equality up to binder names and binder information.

**The exploit.** CVE-2026-72711 used exactly this shape. A local of type `False` was introduced, discarded, and its predictable name was reused by a free variable in an `add_opaque` value that skipped the closure check. The cache answered `False`.

## The model

The model is a run of one checker (`Op`, `St`, `step`), a trace of three kinds of event:
- `push d` draws the next name `σ next` and declares it;
- `restore n` drops the `n` newest declarations, which over-approximates the `flet` restore (always to a suffix);
- `query k` is a cached call.

The cached function is an oracle `F : LCtx → κ → Option ν`, the uncached computation in the current context. `none` is an exception, after which nothing is stored. Any cache fits: inference (`κ = Bool × Expr`), `whnf_core`, `whnf`, and the definitional-equality sets (a pair key, a Boolean value). `run` is the cached checker and `runNC` the uncached one. Two ghost fields are added: a log of every declaration, and for each cache entry the context it was computed in. Lookups read only keys.

Two hypotheses carry the checker's behaviour:
- `Scoped`: a declaration or a query mentions only declared free variables.
- `Local`: `F` depends only on the declarations of a dependency-closed set of names that holds the key's free variables.

## Theorems (namespace `Formalization.Kernel.FVarCache`)

| Claim | Theorem | Status |
|---|---|---|
| (a) one generator's names are pairwise distinct, for every bound `M > 0`, across the rollover | `nameAt_injective` | **proved** |
| (a) every drawn name properly extends the prefix, so a name that does not begin with the prefix is never drawn | `nameAt_prefix`, `nameAt_ne_of_not_prefix` | **proved** |
| (a) generators with distinct one-component roots never meet; the checker's names never meet `_ind_fresh` or `_nested_fresh` names | `nameAt_disjoint`, `kernel_ne_ind`, `kernel_ne_nested` | **proved** |
| (b) no drawn name occurs in an input scoped in the initial context | `gen_not_input` | **proved** |
| (b) an input that passes `check_no_metavar_no_fvar` has no free variable; after opening binders with declared variables, the opened term is scoped | `scoped_input`, `scoped_open` (from `check_instantiateRevFV`, TB-K-EXPRDATA) | **proved** |
| (c) in a scoped run, a name has the same declaration in every context that holds it | `decl_fixed` | **proved** |
| (c) "valid": every cache entry was computed by `F` in a context that holds the key's free variables and agrees with the current context on every name both hold | `cache_valid` | **proved** |
| (c) with `Local`, the cached run answers every query exactly as the uncached run | `run_eq_runNC`; with the `_kernel_fresh` supply and an initial context free of that prefix, `kernel_run_eq_runNC` | **proved** |
| non-degeneracy: the fvar-type oracle is local and not constant | `findType_local` | **proved** |
| non-degeneracy: two scoped runs sharing one cache, with the generator restarted as every new state restarts it, answer differently from the uncached run | `restart_stale` | **proved** |
| non-degeneracy: an out-of-scope query is answered from the cache where the uncached check throws (the CVE shape) | `unscoped_stale` | **proved** |
| the mirror's first name is `_kernel_fresh.0` | `kernelName_first` | **proved** |

**Crux record.**
- Hard step: freshness across restores. The context forgets names that the caches remember. Disposition: proved, through the ghost log. Every context and every cache entry's context is a sub-map of the log, the log grows only by names it does not hold, and contexts are telescopes (`Inv`, `inv_step`).
- Second step: distinctness across the `UINT_MAX` rollover. Disposition: proved, by a lexicographic order on (rollovers, index) that strictly separates each drawn name from every later state (`Le2`, `not_le2_succ2_emit`).
- The checker's own scope discipline is not proved. It is the hypothesis `Scoped`, discharged only for the input and the opened input.

**Axioms and exposure.** At most propext and Quot.sound. `tests/KernelExposure.lean` reports checked 1534, exposed 0.

## Observational test

The caches are private to a checker, so no entry point shows them. The names do show. A type error raised under binders carries the checker's local context (`KernelException.appTypeMismatch`), and its free variables are the names `next()` returned.

`tests/FVarCacheDiff.lean` (in CI, about 2 s) builds 4572 declarations:
- four kinds: safe definition, unsafe definition, opaque, theorem;
- 0 to 2 type binders;
- value chains of 1 to 4 binders over `Prop`, `(fun y : Type => y) Prop`, `let z : Prop := True` and `(fun y : Prop => y) x_j`;
- each value fails on `Nat.succ x`.

A predictor, written from the reading above, gives every binder's name. The safe definition and the opaque start after the type's names, the unsafe definition starts at 0, and the theorem starts at twice the type's names. An inner lambda draws one name that is restored and never reused, and draws nothing when the cache already holds it.

| Check | Result |
|---|---|
| declarations observed | 4572 of 4572 |
| predicted against observed names | **0 disagreements** |
| distinct names observed | 10 (`_kernel_fresh.0` to `.9`: every checker reuses the same names) |
| wrong predictors caught | names reused after a scope closes 4212; no cache 1860; one start for every kind 1524; one generator for all declarations 4571 |
| inductive declarations (1 to 3 parameters, a bad constructor field) | 9 contexts, each holding `_ind_fresh` and `_kernel_fresh` names, 0 with a repeated name |

One correction came from the test. The first predictor keyed the cache on the whole domain `(fun y : Prop => y) x_j` and disagreed 324 times. The kernel draws the name while inferring the inner lambda, a closed subterm, so the second such domain hits the cache whatever `x_j` is. That is what the predictor now encodes.

Not reached:
- the `UINT_MAX` rollover (4·10^9 draws);
- mutual blocks;
- `eta_expand` and `is_def_eq_binding`;
- whether a cache hit is the right answer. The test sees names, not cache contents.

## Verdicts

- **Fresh names from one generator are pairwise distinct and stay under their prefix: proved (mirror), observed (kernel).** The test sees the sequence, the restart per checker, and no reuse after a scope closes.
- **Generated free variables never collide with input free variables: proved given the closure check.** Inputs have none (TB-K-EXPRDATA). In inductive.cpp the initial context's `_ind_fresh` names are disjoint by prefix.
- **Within one checker, every cache answer is what the uncached computation gives in the current context: proved, under `Scoped` and `Local`.** This is the remaining half of TB-K-DEFEQ's invariant, now proved for the mirror. It is not proved for the C++.
- **Across checkers, names are not unique: confirmed.** Every checker draws `_kernel_fresh.0` onward. That is safe only because no two checkers share a state, and `restart_stale` shows that sharing a state would break transparency.
- **Cache keys up to binder names and information: read, not tested.** A cached type may carry the binder names or information of a different term with the same erasure. This does not change any definitional-equality answer as far as I read (`is_def_eq_binding` ignores both), but it is outside the model.

## What is still assumed

1. **Scope discipline (`Scoped`).** The checker queries and declares only terms whose free variables are in its current context. In particular, no term mentioning a variable escapes the `flet` scope that declared it: results are abstracted by `mk_pi` and `mk_lambda` on exit. Proved only for the input and the opened input (`scoped_input`, `scoped_open`). For the rest of the checker this is the central unproved line.
2. **Locality (`Local`).** Each cached computation depends only on the declarations it can reach from the key. The real inference also draws names internally, and its results are taken up to those names.
3. **The context is a telescope.** It is not append-only, and the model does not need it to be. Any restore to a suffix is allowed. The initial context (`_ind_fresh` parameters) is assumed well-formed (`WS`).
4. **No shared state.** No two checkers share a state. The `state &` constructor is not used on the kernel paths read here, and `restart_stale` shows why it matters.
5. **C++ aliasing.** The model assumes no aliasing or mutation of the state, the context or the cached objects behind its back. `flet` restores by value, and `m_lctx` is a persistent object.
6. **Key equality.** The model compares cache keys by equality. The C++ uses `is_equal`, and the mirror's terms carry no binder names or information.

## Checks run

- `lake build Formalization Blueprint`: ok.
- `node scripts/check.mjs --check`: ok.
- `GOLD_REV=HEAD scripts/gold.sh`: gold accepted with `--paranoid`, both negative controls rejected.
- `lake env lean tests/KernelExposure.lean`: exposed 0.
- `lake env lean tests/FVarCacheDiff.lean`: 0 disagreements.
- `node scripts/receipt.mjs reports/fvarcache/receipts-pending.json` lands all 30. I then restored `trusted-base/receipts.js`. Until a node cites them, check.mjs flags them as uncited.
- `trusted-base/coverage.json` is not regenerated. Once the node lands, `fvar-inference` should read proved for the mirror and observed for the names.

## Draft node text (not applied)

New child of TB-K-DEFEQ:

```js
{
  id: "TB-K-FVARCACHE", parent: "TB-K-DEFEQ", status: "proved",
  title: "Fresh free variables are fresh; within one checker the caches do not change answers",
  claim: "The names a name_generator draws are pairwise distinct and extend its prefix, so the type checker's _kernel_fresh names never meet input or _ind_fresh names; within one checker, a free variable keeps one declaration, and every cached answer equals the uncached computation in the current context, given the scope discipline and locality.",
  residual: "Proved for a Lean mirror (Formalization/Kernel/FVarCache.lean) of name_generator::next with its UINT_MAX rollover, the state seeding m_ngen(*g_kernel_fresh), mk_local_decl, the flet restores of the local context, and a cache-first query as in infer_type_core (any cache: inference, whnf_core, whnf, the defeq sets). nameAt_injective, nameAt_prefix, nameAt_ne_of_not_prefix, kernel_ne_ind, kernel_ne_nested: drawn names are distinct and under their prefix. scoped_input, scoped_open, gen_not_input: with the closure check, inputs have no free variable and opened inputs are scoped (TB-K-EXPRDATA). decl_fixed, cache_valid, run_eq_runNC, kernel_run_eq_runNC: in a run whose events mention only declared variables (Scoped) and whose cached functions read only the declarations reachable from the key (Local), a name keeps its declaration, every cache entry was computed in a context agreeing with the current one, and the cached checker answers every query as the uncached one. The context is a stack, not append-only; freshness survives restores through a ghost log. Non-degeneracy: findType_local; restart_stale (two checkers sharing a cache, generator restarted, answer wrongly); unscoped_stale (the CVE-2026-72711 shape). Names are not unique across checkers: every state starts at _kernel_fresh.0, and nothing shares a state on the kernel paths. Assumed: Scoped beyond the opened input, Local, no shared state, no aliasing behind the model, keys compared by equality (the C++ uses is_equal, up to binder names and information). Observed: tests/FVarCacheDiff.lean (in CI) reads the checker's names from type errors in 4572 declarations against a predictor (per-kind start, cache hits draw nothing, no reuse after a scope closes): 0 disagreements; wrong predictors caught 1524 to 4571 times; 9 inductive contexts hold _ind_fresh and _kernel_fresh names, none repeated. The proofs avoid omega (tests/KernelExposure.lean). Report: reports/2026-10-03-fvar-cache.md.",
  receipts: ["K360", "K361", "K362", "K363", "K364", "K365", "K366", "K367", "K368", "K369", "K370", "K371", "K372", "K373", "K374", "K375", "K376", "K377", "K378", "K379", "K380", "K381", "K382", "K383", "K384", "K385", "K386", "K387", "K388", "K389", "K080", "K049", "K061"],
  lean: ["Formalization.Kernel.FVarCache.nameAt_injective", "Formalization.Kernel.FVarCache.nameAt_prefix", "Formalization.Kernel.FVarCache.nameAt_ne_of_not_prefix", "Formalization.Kernel.FVarCache.nameAt_disjoint", "Formalization.Kernel.FVarCache.kernel_ne_ind", "Formalization.Kernel.FVarCache.kernel_ne_nested", "Formalization.Kernel.FVarCache.kernelName_first", "Formalization.Kernel.FVarCache.gen_not_input", "Formalization.Kernel.FVarCache.scoped_input", "Formalization.Kernel.FVarCache.scoped_open", "Formalization.Kernel.FVarCache.decl_fixed", "Formalization.Kernel.FVarCache.cache_valid", "Formalization.Kernel.FVarCache.run_eq_runNC", "Formalization.Kernel.FVarCache.kernel_run_eq_runNC", "Formalization.Kernel.FVarCache.findType_local", "Formalization.Kernel.FVarCache.restart_stale", "Formalization.Kernel.FVarCache.unscoped_stale"],
},
```

The receipt numbers follow the order of `reports/fvarcache/land.py`:

| Receipts | Source | Covers |
|---|---|---|
| K360 to K370 | type_checker.cpp | state seeding, prefix, registration, infer_fvar, the five push sites, the cache insert, the owning constructor |
| K371 to K373 | type_checker.h | the state's fields, `m_lctx`, the shared-state constructor |
| K374, K375 | local_ctx.h | `mk_local_decl` |
| K376 to K379 | name_generator.cpp | constructor, `next`, registration assert, `_uniq` |
| K380 | name_generator.h | the uniqueness contract |
| K381 to K383 | environment.cpp | checker lifetimes |
| K384 to K387 | inductive.cpp | `tc()`, `_ind_fresh` seeding and the two prefixes |
| K388, K389 | expr_maps.h, expr_eq_fn.h | cache key equality |

The prose above cites receipts by content in the same order. If K360 to K389 collide at merge, renumber in the JSON; offsets and hashes do not depend on ids.

**TB-K-DEFEQ, exact sentence to replace.** Old:

> Its free-variable half is proved for the mirror: after the entry check, the checker meets only free variables it introduced (TB-K-EXPRDATA, check_instantiateRevFV); fresh-name uniqueness is not.

New:

> Its free-variable half is proved for the mirror: after the entry check, the checker meets only free variables it introduced (TB-K-EXPRDATA, check_instantiateRevFV). The other half is proved for the mirror too: one checker's fresh names are pairwise distinct and never meet input or _ind_fresh names, and within one checker every cached answer equals the uncached one, given that the checker queries only declared variables and that each cached function reads only the declarations it reaches (TB-K-FVARCACHE). Names repeat across checkers, which is safe because no two checkers share a state.

Also add K360 and K371 to TB-K-DEFEQ's receipts (seeding and state layout). README.md: the closed-library list should name `FVarCache.lean`, and the scripts table should list `tests/FVarCacheDiff.lean`.
