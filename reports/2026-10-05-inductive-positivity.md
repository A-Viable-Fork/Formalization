# Positivity, constructor shape and the mutual block, proved on a mirror

Date: 2026-10-05. Target: the declaration-time checks of inductive.cpp not yet mirrored: `check_inductive_types` (254-317), `is_valid_ind_app` (381-410), `is_ind_occ` and `has_ind_occ` (412-422), `is_rec_argument` (424-433), `check_positivity` (435-454), `check_constructors` (456-500), at 470d5ce. Items 4, 5 and 6 of reports/2026-10-03-inductive-blueprint.md. Lean: `Formalization/Kernel/InductivePositivity.lean` (89 theorems, 22 challenged). Test: `tests/InductivePositivityDiff.lean` (in CI, about 10 s of cases, 13 s with loading). Challenge: `challenges/Challenges/Kernel/InductivePositivity.lean` (22 names appended to `challenges/comparator.json`; no definition holes, no derived instances; drafted by `reports/inductive-positivity/make-challenge.py` and read by hand). Pending receipts: `reports/inductive-positivity/receipts-pending.json` (K600 to K620).

## Sources

Fetched from GitHub raw at 470d5ce. Git blob hashes match `trusted-base/kernel-inventory.json`: inductive.cpp 438f92d (sha256 ad549d9a, the landed original), type_checker.h 0625c7c, type_checker.cpp a735a6e, expr.cpp f87e72a, environment.cpp 04f78f9. New excerpts: `excerpt-positivity.txt` of `lean4-470d5ce-inductive` and `lean4-470d5ce-type_checker_h`. For history, inductive.cpp at v4.32.0 (8c9756b, the landed `lean4-v4.32.0-inductive` original, sha256 483fd791) was diffed against the pin over `check_inductive_types` to `declare_constructors`.

## What is mirrored

| C++ | Lean |
|---|---|
| `mk_local_decl_for` | `mkLocal` over `Oracles.fresh`, `Oracles.annot` (`consume_type_annotations`) |
| `check_inductive_types` | `checkType`, `typeLoop`, `restTypes`, `checkInductiveTypes` |
| `is_valid_ind_app(t, i)`, `is_valid_ind_app(t)` | `validIndAppAt`, `validIndApp`, `findIdx` |
| `is_ind_occ`, `has_ind_occ` | `hasIndOcc` |
| `is_rec_argument` | `isRecArg` |
| `check_positivity` | `checkPos` |
| `check_constructors` | `ctorLoop`, `checkCtor`, `ctorsLoop`, `checkConstructors` |
| `ensure_sort`, `ensure_type` (type_checker.cpp 62-71, 374-376; type_checker.h 166) | `ensureSort`, `ensureType` |
| `operator()` order: types, declare, constructors | `checkDecl` |
| field-universe gate | TB-K-INDELIM's `fieldLevelOk` |
| `is_equivalent` | TB-K-LEVELNORM's `isEquivalentK` |
| `instantiate` | TB-K-DEBRUIJN's `instantiate` |

Interface: `whnf`, `infer` and `is_def_eq` at a local context, `tc().check` of a closed type, `check_name`, `consume_type_annotations`, the name generator and the `is_geq` fuel are fields of `Oracles`, unconstrained. `Oracles.ofWhnf` puts TB-K-WHNF's mirror in the `whnf` slot. The local context is threaded functionally (each loop sees the parameters and its own telescope; no later term mentions the dead locals `m_lctx` keeps). Every loop has fuel; a throw is an `Err` with its class. Expression equality in `is_valid_ind_app` is written out (`isConstAt`, `isFVarId`); list indexing is `lget`, since the core `l[i]?` lemmas reach `LawfulGetElem`.

## Results

| Claim | Lean | Verdict |
|---|---|---|
| `has_ind_occ` is the occurrence relation `OccAt` (paths into the term) | `hasIndOcc_iff` | **proved** |
| `is_valid_ind_app` decides `ValidIndAppAt`: the type's constant at the declaration's levels applied to the parameter free variables and `nindices` indices free of the block | `validIndAppAt_iff`, `validIndApp_some_iff` | **proved** |
| (a) `check_positivity` accepts exactly the `StrictlyPositive` field types: the textbook definition (no occurrence; a Pi with an occurrence-free domain and a strictly positive opened body; a valid application), conversion read as the `whnf` oracle | `checkPos_iff`, `checkPos_mono` | **proved**; close to the code by construction, as the blueprint expected |
| (a) Without reduction, acceptance is a property of positions: every occurrence lies on a path of Pi codomains then application functions, at the head of a valid application (`PositivePositions`) | `checkPos_stable_iff`, through `occAt_subst`, `validAt_subst` | **proved**, given fresh locals are not parameters |
| (a) With TB-K-WHNF's mirror, `whnf` decides cases: `K T` (unfolds to `Nat`) accepted, `Neg T` (unfolds to `T → Nat`) non-positive | `checkPos_whnf_matters` | **proved** on a concrete environment |
| `is_rec_argument` answers the type whose valid application ends the `whnf` telescope, unique when the type names are distinct | `isRecArg_sound`, `validIndAppAt_unique` | **proved** |
| (b) An accepted constructor: exactly `nparams` leading binders, each `is_def_eq` to the parameter's type and replaced by the parameter (`ParamsTele`); fields in the inductive's universe under every assignment, or the inductive a predicate, and strictly positive unless unsafe (`FieldsTele`); the end a valid application of the constructor's own type to the parameters and block-free indices | `checkCtor_sound` | **proved**, given distinct parameter identifiers |
| (c) An accepted block: the first type's leading binders after `whnf` create the parameters (`ParamsMade`), every later type's are `is_def_eq` to them (`ParamsMatch`), every type ends in a sort after an index telescope (`Indices`), and every level equals the first's under every assignment | `checkInductiveTypes_sound` (with `isEquivalentK_sound`) | **proved** |
| Non-degeneracy: `(T → Nat) → T` rejected as non-positive by the mirror and by the constructor check, `(Nat → T) → T` accepted; positivity ignoring domains accepts `T → Nat`; positivity without `whnf` rejects `K T` and misreports `Neg T`; wrong parameter, wrong result, `T (T Nat)` as an index, `Type` against `Prop` rejected, `max u 0` against `u` accepted; without the free-variable check a constructor with no binders passes | `negCtor_rejected`, `ignoreDomains_refuted`, `noWhnf_refuted`, `wrongParam_rejected`, `wrongResult_rejected`, `indexOcc_rejected`, `mutualSorts_rejected`, `mutualEquiv_accepted`, `noFVarCheck_refuted` | **proved** by evaluation |
| The mirror matches the compiled kernel | `tests/InductivePositivityDiff.lean` | **tested**: 0 disagreements in 1876 declarations |
| An accepted declaration has a model | none | **not addressed**: needs a typing judgment for inductive declarations |

Crux record. Hard step: (a), that a check run on `whnf`-normalized, freshly opened bodies decides a property of the original term. Disposition: proved for the reduction-free case (`checkPos_stable_iff`): opening with a fresh local is a substitution sending bound variables to bound variables or to one non-parameter free variable, which moves no occurrence path and changes no `is_valid_ind_app` answer (`occAt_subst`, `validIndAppAt_subst`, `codAt_subst`). With reduction the statement is the textbook definition modulo `whnf` (`checkPos_iff`); nothing syntactic says more. Second: (b)'s "exactly the parameters". Disposition: proved, and it rests on `check_no_metavar_no_fvar`: if the constructor type could contain a parameter's free variable, a constructor with fewer binders would pass `is_valid_ind_app` (`noFVarCheck_refuted`).

## Differential test

`tests/InductivePositivityDiff.lean`. Generated declarations go to `Kernel.Environment.addDecl`; the kernel's error is classified by message. The mirror runs `checkInductiveTypes` in the starting environment and `checkConstructors` in one with the block's types as axioms (what `declare_inductive_types` provides), on `Kernel.whnf`, `Kernel.check` (for `infer` and `tc().check`), `Kernel.isDefEq`, `consumeTypeAnnotations`, and fresh identifiers by context length. A second run puts TB-K-WHNF's mirror (fuel 4096) in the `whnf` slot.

Declarations: `T` alone or mutual with `U`; zero or one parameter `(α : Type)`; `U : Type`, `Prop`, `Sort (max 1 0)`, `PTy := Type` or `PArr := Type → Type` (telescope behind delta), parameter at `Prop`, or `PTy` under one parameter (too few after `whnf`); `T.mk` with up to two fields from 14 shapes (none, recursive, `Nat → T`, `Nat → Nat → T`, `T → Nat`, `(T → Nat) → Nat`, `PK T`, `PNeg T`, `PPos T`, `PNeg2 T`, two beta redexes, `POpq T` with `POpq` opaque, `Type`); result `T α`, `Nat`, `PId (T α)` or `U α`; a constructor parameter at `PTy`; an index family returning `T 0` or `T (PCnt T)`; every declaration also unsafe.

| Count | Value |
|---|---|
| declarations | 1876 |
| accepted | 312 |
| non-positive, non-valid | 306, 50 |
| invalid return type | 638 |
| mutual universe, parameter mismatch, parameter count | 240, 120, 120 |
| field universe | 90 |
| rejected by a check not mirrored | 0 |
| disagreements (kernel `whnf`; TB-K-WHNF's mirror) | **0**; **0** |
| wrong mirrors caught | ignoring Pi domains 306, without `whnf` 342 |

Per single field, the kernel accepts `Nat`, `T`, `Nat → T`, `Nat → Nat → T`, `PK T`, `PPos T`, `(fun _ => Nat) T`; rejects as non-positive `T → Nat`, `(T → Nat) → Nat`, `PNeg T`, `PNeg2 T`, `(fun X => X → Nat) T`; as non-valid `POpq T`; `Type` as too big; results `Nat` and `PId (T α)` as invalid. Not reached: a well-typed constructor parameter that is not definitionally equal to the block's (the occurrence `T α` forces the type), duplicate constructor names, metavariables.

## Found

- **The constructor's result is not `whnf`-ed.** `check_constructors` loops on syntactic Pis and calls `is_valid_ind_app` on the end as it is, so `T.mk : PId (T α)` is rejected though `PId (T α)` unfolds to `T α` (tested). Field domains go through `whnf` (positivity), the type telescope through `whnf` (`check_inductive_types`), the constructor's own binders and result do not. Incompleteness, safe.
- **Parameters are read syntactically first.** `get_params` (elimination of nested types, run before `add_inductive_fn`) counts the first type's Pis without `whnf`, so `T : PArr1` with one parameter is rejected ("incorrect number of parameters") while `check_inductive_types` would accept it; with zero parameters the same type is accepted with one index (probe, not in CI). Later types are read through `whnf` (tested with `U : PArr`). Incompleteness, safe.
- **`whnf` in `check_positivity` only adds completeness.** It can erase an occurrence (`PK T`, `(fun _ => Nat) T` accepted) but never create one, since the block's types are not yet in the environment (the comment on `check_uniform_ind_occs`, receipt K258). Erased occurrences still make `is_rec` true (a syntactic `find` over binder domains): `T.mk : PK T → T` gives `isRec = true` with no induction hypothesis in `T.rec` (probe). `is_rec` only gates structure eta, so this is incompleteness too.
- **Positivity is skipped for unsafe declarations** (mirrored; the test sends every declaration unsafe as well).
- **`is_valid_ind_app` compares levels and parameters by expression equality**, not `is_def_eq`; `is_ind_occ` compares names only, levels ignored.

## History (2026)

None of the 2026 soundness bugs was in these functions. Between v4.32.0 and the pin, the range from `check_inductive_types` to `declare_constructors` changed in one line, the field-universe gate's `is_zero` to `normalizes_to_zero` (#14615, BUG-14615, TB-K-INDELIM). The postmortems' inductive bugs lived next door: #14576 (BUG-14576) let a non-uniform occurrence escape because positivity and the later phases work modulo `whnf`, which is the `noOcc` case of `StrictlyPositive`; the fix, `check_uniform_ind_occs` (TB-K-INDUNIFORM), checks the syntactic occurrences first. #14607 (BUG-14607) added `check_no_metavar_no_fvar` calls elsewhere in inductive.cpp; the one in `check_constructors` predates v4.32.0, and `noFVarCheck_refuted` shows (b) depends on it. #14616 (BUG-14616) is TB-K-NESTEDGUARD's. The index test cites lean4#2125 (2023), not a 2026 bug.

## Kernel exposure and the gold standard

`tests/KernelExposure.lean`: checked 2436, exposed 0 (a first version exposed 17 theorems through `l[i]?` lemmas reaching `LawfulGetElem`; replaced by `lget`). `GOLD_REV=WORKTREE scripts/gold.sh`: gold accepted with `--paranoid` (55 s), both negative controls rejected. `lake build Formalization Blueprint` and `node scripts/check.mjs --check` pass (no receipt landed). The examples are proved by `decide`, with `unseal` for the well-founded `is_geq` and `normalize`.

## Receipts (pending)

21 receipts, K600 to K620, in `reports/inductive-positivity/receipts-pending.json`: K600 to K619 inductive.cpp (`excerpt-positivity.txt`), K620 type_checker.h. `node scripts/receipt.mjs reports/inductive-positivity/receipts-pending.json` lands all 21; `check.mjs` then fails only because no node cites them (tried, `trusted-base/receipts.js` restored). The node also cites K255 (field-universe gate), K258 (`check_uniform_ind_occs` and its `whnf` comment), K152 (`ensure_sort_core`), K062 and K031 (history). `reports/inductive-positivity/land.py` re-lands from the fetched originals.

## Verdicts

- **Strict positivity: proved** against the textbook definition modulo `whnf`, and **proved** against occurrence positions when nothing reduces; **tested**.
- **Constructor shape: proved, tested.** Exactly the parameters, then fields, then `I params indices`; depends on the free-variable check.
- **Mutual block: proved, tested.** Shared parameters up to `is_def_eq`, one level under every assignment.
- **`is_rec_argument`: proved** on the mirror, not separately tested.
- **Models: not addressed.** TB-K-INDUCTIVE's claim is unchanged.

## Draft node text (not applied)

New child of TB-K-INDUCTIVE:

```js
{
  id: "TB-K-INDPOS", parent: "TB-K-INDUCTIVE", status: "proved",
  title: "Positivity, constructor shape and the mutual block are checked as documented",
  claim: "check_positivity accepts a field type exactly when it is strictly positive (no occurrence of a block type after whnf; or a Pi whose domain has none and whose opened body is strictly positive; or a valid application of a block type), and when nothing reduces, exactly when every occurrence is on a path of Pi codomains at the head of a valid application; an accepted constructor takes exactly the block's parameters first, each is_def_eq to the declared one, has fields in the inductive's universe and strictly positive, and returns its own type applied to the parameters and indices free of the block; an accepted mutual block shares its parameters up to is_def_eq and one result level under every universe assignment.",
  residual: "Proved for a Lean mirror (Formalization/Kernel/InductivePositivity.lean) of check_inductive_types, is_valid_ind_app, is_ind_occ, has_ind_occ, is_rec_argument, check_positivity and check_constructors (inductive.cpp 254-500), with ensure_sort and ensure_type over the whnf and infer oracles; whnf, infer, is_def_eq, tc().check, check_name and the name generator are unconstrained, the field-universe gate is TB-K-INDELIM's and is_equivalent TB-K-LEVELNORM's. hasIndOcc_iff, validIndAppAt_iff: the tests decide the declarative occurrence relation and ValidIndAppAt. checkPos_iff: positivity is the textbook StrictlyPositive with conversion read as whnf; checkPos_stable_iff: without reduction, acceptance is PositivePositions, proved through invariance of occurrence paths and valid applications under opening (occAt_subst, validAt_subst). isRecArg_sound, validIndAppAt_unique: is_rec_argument answers the unique type whose valid application ends the whnf telescope. checkCtor_sound: exactly the parameters first (ParamsTele), then fields (FieldsTele), then a valid application of the constructor's own type; it depends on check_no_metavar_no_fvar (noFVarCheck_refuted). checkInductiveTypes_sound: parameters made by the first type and matched by the others, one level under every assignment. Non-degeneracy: (T → Nat) → T rejected (negCtor_rejected); positivity ignoring Pi domains or skipping whnf refuted (ignoreDomains_refuted, noWhnf_refuted, checkPos_whnf_matters, on TB-K-WHNF's mirror); wrong parameter, wrong result, an index mentioning the block (lean4#2125), mutual Type and Prop rejected. Tested: tests/InductivePositivityDiff.lean (in CI) sends 1876 generated declarations (positive, negative and hidden occurrences, wrong parameters and results, mutual blocks with mismatched sorts, unsafe variants) to addDecl and runs the mirror on the kernel's whnf, inference and is_def_eq, and again on TB-K-WHNF's mirror: 0 disagreements either way; the two wrong positivity checks are caught 306 and 342 times. Found: the constructor's result is not whnf-ed (PId (T a) is rejected); get_params reads the first type's parameters without whnf; an occurrence erased by whnf still sets is_rec. All incompleteness. Not covered: that an accepted declaration has a model. The proofs avoid omega (tests/KernelExposure.lean). Report: reports/2026-10-05-inductive-positivity.md.",
  receipts: ["K600", "K601", "K602", "K603", "K604", "K605", "K606", "K607", "K608", "K609", "K610", "K611", "K612", "K613", "K614", "K615", "K616", "K617", "K618", "K619", "K620", "K255", "K258", "K152", "K062", "K031"],
  lean: ["Formalization.Kernel.InductivePositivity.hasIndOcc_iff", "Formalization.Kernel.InductivePositivity.validIndAppAt_iff", "Formalization.Kernel.InductivePositivity.validIndApp_some_iff", "Formalization.Kernel.InductivePositivity.checkPos_mono", "Formalization.Kernel.InductivePositivity.checkPos_iff", "Formalization.Kernel.InductivePositivity.occAt_subst", "Formalization.Kernel.InductivePositivity.validAt_subst", "Formalization.Kernel.InductivePositivity.checkPos_stable_iff", "Formalization.Kernel.InductivePositivity.validIndAppAt_unique", "Formalization.Kernel.InductivePositivity.isRecArg_sound", "Formalization.Kernel.InductivePositivity.checkCtor_sound", "Formalization.Kernel.InductivePositivity.checkInductiveTypes_sound", "Formalization.Kernel.InductivePositivity.negCtor_rejected", "Formalization.Kernel.InductivePositivity.ignoreDomains_refuted", "Formalization.Kernel.InductivePositivity.checkPos_whnf_matters", "Formalization.Kernel.InductivePositivity.noWhnf_refuted", "Formalization.Kernel.InductivePositivity.wrongParam_rejected", "Formalization.Kernel.InductivePositivity.wrongResult_rejected", "Formalization.Kernel.InductivePositivity.indexOcc_rejected", "Formalization.Kernel.InductivePositivity.noFVarCheck_refuted", "Formalization.Kernel.InductivePositivity.mutualSorts_rejected", "Formalization.Kernel.InductivePositivity.mutualEquiv_accepted"],
},
```

TB-K-INDUCTIVE: status should stay **redundant**. Its claim, that inductive.cpp admits only declarations with a model, is still stated nowhere; this work turns positivity, constructor shape and the mutual block from "checked only by the C++ and by ind-models" into proved syntactic properties, which are premises of a future `VInductDecl.WF`, not the claim. Parent edit: replace "Positivity is checked only by the C++ and by ind-models." with "Positivity, constructor shape and the mutual block are proved against declarative specifications and differentially tested (TB-K-INDPOS); that they imply a model is not stated." README.md's closed-library list could add InductivePositivity and its scripts table `tests/InductivePositivityDiff.lean`.

## Limits

The proofs cover the mirror. Faithfulness rests on 21 receipted ranges and the test, whose generator avoids nested occurrences and non-uniform ones (rejected earlier, by TB-K-INDUNIFORM's check and nested elimination) and cannot produce a well-typed constructor parameter that differs from the block's. The oracles are unconstrained: a wrong `whnf` or `is_def_eq` misleads the mirror and the kernel alike. `checkPos_stable_iff` assumes `whnf` is the identity; with reduction the specification is only as declarative as "converts to".
