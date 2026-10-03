# Recursor (iota) reduction, proved on a mirror

Date: 2026-10-03. Target: unit 6, recursor-reduction (TB-K-INDUCTIVE, 149 C++ lines) of reports/2026-10-03-kernel-coverage.md. Lean: `Formalization/Kernel/RecReduce.lean` (45 theorems). Test: `tests/RecReduceDiff.lean` (in CI). Challenge: `challenges/Challenges/Kernel/RecReduce.lean` (26 names appended to `challenges/comparator.json`, no definition holes, no derived instances). Pending receipts: `reports/recreduce/receipts-pending.json` (K330 to K352).

## Sources

Fetched from GitHub raw at 470d5ce; every git blob hash matches `trusted-base/kernel-inventory.json`: inductive.h 2be0f9c, inductive.cpp 438f92d, type_checker.cpp a735a6e, declaration.h 09d9850, declaration.cpp 492d394, src/runtime/buffer.h f5b1370, expr.cpp f87e72a, instantiate.cpp b845eda. New excerpts: `excerpt-recreduce.txt` of inductive_h, inductive, type_checker and expr; new sources `lean4-470d5ce-declaration_h`, `lean4-470d5ce-declaration`, `lean4-470d5ce-buffer_h`.

## What is mirrored

| C++ | Lines | Lean |
|---|---|---|
| `inductive_reduce_rec` | inductive.h 76-121 | `reduceRec` |
| `to_cnstr_when_K`, `mk_nullary_cnstr` | inductive.h 30-50, inductive.cpp 88-97 | `toCnstrWhenK`, `mkNullaryCnstr`, `kStep` |
| `to_cnstr_when_structure`, `expand_eta_struct`, `is_constructor_app`, `is_non_rec_structure` | inductive.h 62-74, inductive.cpp 28-33, 53-60, 99-112 | `toCnstrWhenStructure`, `expandEtaStruct`, `projs`, `isConstructorApp`, `Env.nonRecStruct` |
| `get_rec_rule_for` | inductive.cpp 114-122 | `getRecRuleFor`, `findRule` |
| `nat_lit_to_constructor` | inductive.cpp 1359-1366 | NatLit.lean's `natLitToConstructor` |
| `instantiate_lparams` | instantiate.cpp 232-245 | `instLParams` over LevelInst's `instantiateK` |
| `get_major_idx`, `get_major_induct` | declaration.h 382, declaration.cpp 145-154 | `RecVal.majorIdx`, field `majorInduct` |
| `buffer::shrink`, `mk_app(f, n, args)` | buffer.h 200-206, expr.cpp 198-203 | `List.take`, `mkAppN` |

`reduce_recursor` (type_checker.cpp 399-403) passes four closures: `whnf` (or `whnf_core` when cheap), `infer`, `is_def_eq`, `is_prop`. They are the fields of `Oracles`, unconstrained. The environment is read through `Env`.

Modelling: no metavariables (the `has_expr_mvar` exit of `to_cnstr_when_K` cannot fire); literals are naturals, so the string-literal branch is not mirrored; oracle exceptions are not modelled (they abort the check); `instantiate_lparams` is mirrored without its `has_param_univ` exits, which are identities (`instLParams_of_noParam`). The brief's "mk_rev_app of the remaining args" is `mk_app` at the pin: all three applications are left to right over `rec_args` and `major_args`; `mk_rev_app` is in `whnf_core`'s beta step.

## Results

| Claim | Lean | Verdict |
|---|---|---|
| (a) It fires iff the head is a recursor, the major sits at `nparams + nmotives + nminors + nindices`, the converted major has a rule, `nfields` fits and the level count matches; the result is the rule's right-hand side at the recursor's levels applied to the first `nparams + nmotives + nminors` arguments, the last `nfields` arguments of the converted major, and every argument after the major | `reduceRec_eq_some_iff`, `reduceRec_of` | **proved** |
| (a) Index arithmetic: for a major `c ps fs` with `nfields = \|fs\|`, the fields are `fs` whatever `\|ps\|` (nested auxiliary recursors have fewer parameters than the constructor) | `fieldsOf_append`, `reduceRec_ctorApp` | **proved** |
| (a) Literal, structure-eta and K instances: `0` takes the `Nat.zero` rule with no field, `v + 1` the `Nat.succ` rule with the field `v`; eta fields are the projections `w.0 … w.(n-1)`; the K path applies no field | `reduceRec_lit_zero`, `reduceRec_lit_succ`, `reduceRec_structEta`, `reduceRec_K` | **proved** |
| (b) It fires only on a converted major headed by a rule's constructor (the first rule for that name), which is the `whnf` of the K-converted premise, the constructor form of a literal, or the eta expansion under its conditions (non-recursive structure, premise not a constructor application, type headed by the structure, not a proposition) | `reduceRec_fires`, `prepMajor_cases`, `getRecRuleFor_eq_some_iff`, `findRule_eq_some_iff` | **proved** |
| (b) The K conversion either leaves the premise or, under `is_k()`, replaces it by the first constructor at the type's first `nparams` arguments after `is_def_eq` accepted its type | `kStep_spec` | **proved** |
| (c) The K step changes the premise only under `is_k()`; with `k = kTarget s` (inductive.cpp 817) that means `KTarget s`: one type, a predicate, one constructor, no field | `kStep_ne`, `kStep_gate` | **proved** |
| Universe instantiation is TB-K-LEVELINST's mirror; its early exits are identities | `instLParams_of_noParam` | **proved** |
| Non-degeneracy: four wrong mirrors refuted on concrete recursors (fields read after the recursor's parameters, on a nested auxiliary recursor; extra arguments starting at the major; the first rule regardless of the constructor; the major index without the indices, on an indexed family); the right mirror computes the expected terms | `recParams_refuted`, `extrasOff_refuted`, `firstRule_refuted`, `noIndices_refuted`, `examples` | **proved** |
| The mirror matches the compiled kernel | `tests/RecReduceDiff.lean` | **tested**: 0 disagreements in 8281 cases |
| The rule's right-hand side is the right one (the recursor is sound) | none | **out of scope**: rules are data built by `mk_rec_rules`, re-checked by `check_recursors` (TB-K-INDUCTIVE) |

Crux record. Hard step: the argument arithmetic, especially that the fields are the last `nfields` arguments of the major, counted from the end. Disposition: proved (`fieldsOf_append`, through own list lemmas: `length_append'`, `drop_append_length`, `take_length_self`). The meaning of the rule (that iota is sound for the inductive) is pre-empted by choice of object: rules are data. Second: the K gate. Disposition: cited, from TB-K-INDELIM (`kTarget_iff`), through the one line that stores `m_K_target` as `k`.

`reduceRec_K` assumes `nfields = 0`; the kernel does not check it on the K path. It holds for recursors the kernel builds: `mk_rec_rules` sets `nfields` to the constructor's non-parameter binder count (K345), which `KTarget` makes zero. That link is not stated in Lean.

## Differential test

`tests/RecReduceDiff.lean`, about 6 s, in CI. Inductives: 504 generated families sent to the kernel by `addDecl` (zero or one parameter `α : Type`, zero or one `Nat` index, result `Type` or `Prop`, zero to two constructors with up to two fields from `α`, `Nat`, `True` and a recursive occurrence; all accepted), plus `Nat`, `Prod`, `PProd`, `PUnit`, `Bool`, `Option`, `List`, `Eq`, `HEq`, `True`, `And`, `Sigma`, `Subtype`, `Fin`, `Acc`, five structures (one with no field, one in `Prop`, one universe-polymorphic), an indexed nullary predicate, a mutual pair of indexed predicates, a mutual pair of types, and a nested type whose auxiliary recursors `rec_1` and `rec_2` reduce `List` and `Option` constructors. 532 recursors in all.

Cases: each rule's constructor application on free-variable fields, also under a beta redex and a `let`; a free variable of the constructor's result type (K, structure eta, or nothing); the constructor application missing its last argument; zero or two extra arguments; universe levels rotating over `1`, `w`, `max w 1`, `v+1`, `0`, `imax 1 w`; for `Nat.rec`, literals 0, 1, 7 and 2^70, `Nat.succ 4`, `OfNat.ofNat Nat 3 _`, `Nat.add 2 3` and `Nat.mul 0 3`; controls with one universe level too many and without the major premise. The mirror runs on the kernel's own `Kernel.whnf`, `Kernel.check` and `Kernel.isDefEq`, with `is_prop` as `normalizes_to_zero` of the inferred sort, and on the environment's `RecursorVal`s. Minor premises are free variables, so the kernel stops one step after iota and the result is compared exactly: mirror `none` against the kernel returning the input, mirror `some r` against the kernel's `whnf` of `r`.

| Count | Value |
|---|---|
| cases | 8281 |
| mirror fires | 4446: constructor 4195, literal 16, structure eta 165, K 70 |
| kernel errors | 0 |
| disagreements | **0** |
| wrong mirrors caught | fields after the recursor's parameters 446, extras off by one 4446, first rule 1859, major index without indices 1970 |

Not reached: string literals; the cheap `whnf_core` oracle (`Kernel.whnf` runs the full `whnf`); oracle exceptions; metavariables.

## Found on reading and testing

- **Constructor arity is not checked.** The only guard is `nfields <= size(major_args)`, which prevents the unsigned subtraction from wrapping. A constructor application missing its last argument still reduces when the constructor has parameters, and a parameter is read as a field: the kernel does this in 487 of the test's cases, and the mirror agrees. Such a major is ill-typed, and the kernel reduces only subterms of terms it has typed, so this is not a soundness finding. It shows that the fields are located by counting from the end, not by matching the constructor's arity.
- **The rule is chosen by constructor name only.** `get_rec_rule_for` compares names; the major constructor's universe levels and parameters are never compared with the recursor's, and the right-hand side is instantiated at the recursor's levels. On typed terms these agree by typing; the mirror says only what is compared.
- **Nested auxiliary recursors are why the fields count from the end** (the comment at inductive.h 109-111). A mirror reading fields after the recursor's parameters is refuted in Lean and caught 446 times in the test.

## Kernel exposure and the gold standard

`tests/KernelExposure.lean`: checked 1402, exposed 0. `GOLD_REV=WORKTREE scripts/gold.sh`: gold accepted with `--paranoid` (34 s), both negative controls rejected. `lake build Formalization Blueprint` and `node scripts/check.mjs --check` pass (213 receipts, none added). The non-degeneracy theorems are proved by `decide`, which evaluates the derived `DecidableEq` of the existing `Expr` mirror in the proof only; no statement mentions it.

## Receipts (pending)

23 receipts, K330 to K352, in `reports/recreduce/receipts-pending.json`: K330 to K339 inductive.h, K340 to K346 inductive.cpp, K347 and K348 type_checker.cpp, K349 declaration.h, K350 declaration.cpp, K351 buffer.h, K352 expr.cpp. `node scripts/receipt.mjs reports/recreduce/receipts-pending.json` lands all 23; `check.mjs` then fails only because no node cites them yet. I tried it and restored `trusted-base/receipts.js`. The node also cites K147, K148 (`instantiate_lparams`), K159 (eta skipped on propositions), K257 (`init_K_target`) and K287 (`nat_lit_to_constructor`, still pending in reports/natlit). If K330 onward is taken, renumber in the JSON. `trusted-base/coverage.json` is not regenerated; after the node lands, `recursor-reduction` should read proved.

## Verdicts

- **Result shape and index arithmetic: proved (mirror), tested (fidelity).** No off-by-one: fields from the end, extras after the major, prefix of `nparams + nmotives + nminors`.
- **Firing conditions: proved.** Constructor of a rule, literal, or structure eta under the stated conditions; K only under `is_k()`.
- **K gate: proved, by citation of TB-K-INDELIM** through the line storing `m_K_target`.
- **Soundness of iota: not addressed.** It needs the recursor rules to be correct, which is metatheory and the `check_recursors` re-check.

## Draft node text (not applied)

New child of TB-K-INDUCTIVE:

```js
{
  id: "TB-K-RECREDUCE", parent: "TB-K-INDUCTIVE", status: "proved",
  title: "Recursor reduction applies the major constructor's rule with the right arguments",
  claim: "inductive_reduce_rec fires only when the major premise, after the K step, whnf and the literal or structure-eta conversion, is headed by the constructor of one of the recursor's rules, and then returns that rule's right-hand side at the recursor's universe levels applied to the parameters, motives and minor premises, the constructor's last nfields arguments, and the arguments after the major; the K step runs only for kTarget inductives.",
  residual: "Proved for a Lean mirror (Formalization/Kernel/RecReduce.lean) of inductive_reduce_rec, to_cnstr_when_K, mk_nullary_cnstr, to_cnstr_when_structure, expand_eta_struct, get_rec_rule_for and instantiate_lparams (inductive.h 30-121, inductive.cpp 28-122, instantiate.cpp 232-245), with whnf, infer, is_def_eq and is_prop as unconstrained oracles. reduceRec_eq_some_iff gives the result exactly; fieldsOf_append and reduceRec_ctorApp: the fields are the last nfields arguments of the major, whatever the number of constructor parameters (nested auxiliary recursors); reduceRec_lit_zero, reduceRec_lit_succ, reduceRec_structEta and reduceRec_K give the literal, eta and K instances. reduceRec_fires and prepMajor_cases: it fires only on a rule's constructor reached through whnf, a Nat literal, or structure eta on a non-recursive, non-Prop structure. kStep_gate: the K step changes the premise only when the recursor's k flag is set, which declare_recursors takes from init_K_target, so only on KTarget inductives (TB-K-INDELIM). Universe instantiation is TB-K-LEVELINST's mirror. Non-degeneracy: four wrong mirrors are refuted on concrete recursors (fields after the recursor's parameters, extras off by one, first rule, major index without indices). Tested: tests/RecReduceDiff.lean (in CI) compares the mirror, run on the kernel's own whnf, inference and is_def_eq, with Kernel.whnf on 8281 recursor applications over 532 recursors (generated families, structures, K targets, mutual and nested types, Nat literals): 0 disagreements; 4446 fire (165 by structure eta, 70 by K, 16 on literals); the wrong mirrors are caught 446 to 4446 times. Found: constructor arity is not checked (only nfields against the argument count), so an ill-typed partial constructor application reduces with a parameter read as a field (487 test cases); the rule is chosen by constructor name alone. Not covered: the string-literal branch, metavariables, and the soundness of the rules themselves, which mk_rec_rules builds and check_recursors re-checks. The proofs avoid omega (tests/KernelExposure.lean). Report: reports/2026-10-03-rec-reduce.md.",
  receipts: ["K330", "K331", "K332", "K333", "K334", "K335", "K336", "K337", "K338", "K339", "K340", "K341", "K342", "K343", "K344", "K345", "K346", "K347", "K348", "K349", "K350", "K351", "K352", "K147", "K148", "K159", "K257", "K287"],
  lean: ["Formalization.Kernel.RecReduce.reduceRec_eq_some_iff", "Formalization.Kernel.RecReduce.fieldsOf_append", "Formalization.Kernel.RecReduce.reduceRec_ctorApp", "Formalization.Kernel.RecReduce.reduceRec_lit_zero", "Formalization.Kernel.RecReduce.reduceRec_lit_succ", "Formalization.Kernel.RecReduce.reduceRec_structEta", "Formalization.Kernel.RecReduce.reduceRec_K", "Formalization.Kernel.RecReduce.reduceRec_fires", "Formalization.Kernel.RecReduce.prepMajor_cases", "Formalization.Kernel.RecReduce.kStep_spec", "Formalization.Kernel.RecReduce.kStep_gate", "Formalization.Kernel.RecReduce.instLParams_of_noParam", "Formalization.Kernel.RecReduce.recParams_refuted", "Formalization.Kernel.RecReduce.extrasOff_refuted", "Formalization.Kernel.RecReduce.firstRule_refuted", "Formalization.Kernel.RecReduce.noIndices_refuted"],
},
```

K287 must land before this node (it is staged with the Nat literal set). Parent edit, TB-K-INDUCTIVE, after "Recursor construction stays trusted code, re-checked at this pin by check_recursors with the type checker (TB-K-DEFEQ).": "Recursor reduction, given the rules, is proved on a mirror and tested against the kernel (TB-K-RECREDUCE)." README.md's closed-library list could add RecReduce and its scripts table `tests/RecReduceDiff.lean`.

## Limits

The proof covers the mirror. Faithfulness rests on reading 23 receipted ranges and on the test, which reaches `inductive_reduce_rec` only through `Kernel.whnf` with the full `whnf` oracle. The oracles are unconstrained: a `whnf` that returns a wrong constructor makes the mirror, and the kernel, pick that constructor's rule.
