# Universe instantiation and is_prop, proved on the level model

Date: 2026-10-03. Targets #10 (level-instantiate) and #4 (is-prop) of `reports/2026-10-03-kernel-coverage.md`. Both build on the existing level model and reuse its proved lemmas. Neither needs an `Expr` mirror.

Files: `Formalization/Kernel/LevelInst.lean`, `Formalization/Kernel/IsProp.lean` (closed library), `challenges/Challenges/Kernel/LevelInst.lean`, `challenges/Challenges/Kernel/IsProp.lean`, `tests/LevelInstDiff.lean`, `tests/IsPropDiff.lean` (both in CI), staged receipts `reports/instantiate-isprop/receipts-pending.json` (K140 to K159).

## Source

level.cpp, instantiate.cpp, type_checker.cpp, environment.cpp and inductive.h were fetched at 470d5ce. Each git blob hash matches `trusted-base/kernel-inventory.json`; each sha256 matches the existing `meta.json` where one exists. New excerpts: `lean4-470d5ce-level/excerpt-4.txt`, `lean4-470d5ce-type_checker/excerpt-3.txt`, `lean4-470d5ce-environment/excerpt-3.txt`, and two new sources, `lean4-470d5ce-instantiate` and `lean4-470d5ce-inductive_h`.

## 1. Universe instantiation

**What the C++ does.** `instantiate(l, ps, ls)` (K140) is a `replace` over the level (K145). A level without parameters is returned as is (K141). A parameter takes the level paired with the first occurrence of its name, walking `ps` and `ls` together and stopping at the end of either (K142). Every other node is rebuilt by `update_succ` and `update_max` (K143, K144). These return the old node when the children are pointer-equal, and otherwise call `mk_succ`, `mk_max` (K146) or `mk_imax` (K092). Every `Sort` and every constant's level list goes through it (K147, K148), including the type of every constant instance (K151).

**Mirror.** `instantiate hp eqp ps ls` takes the cached `has_param` flag and pointer equality as oracles. `HpSound` says the flag is never false on a level with a parameter. `EqpSound` says `eqp` is true only on equal levels. The kernel's flag and `is_eqp` are both of that kind. `instantiateK` fixes the oracles to the C++ pointer behaviour (a node is rebuilt exactly when a parameter below it was replaced) for the differential test.

**Theorems** (namespace `Formalization.Kernel.LevelInst`):

```lean
theorem eval_instantiate {hp : Level → Bool} {eqp : Level → Level → Bool} (hs : HpSound hp)
    (he : EqpSound eqp) (σ : Nat → Nat) (ps : List Nat) (ls : List Level) :
    ∀ l, eval σ (instantiate hp eqp ps ls l) = eval (substAssign σ ps ls) l
theorem eval_instantiateK (σ : Nat → Nat) (ps : List Nat) (ls : List Level) (l : Level) :
    eval σ (instantiateK ps ls l) = eval (substAssign σ ps ls) l
theorem substAssign_of_not_mem (σ) {ps} (ls) {n} (h : n ∉ ps) : substAssign σ ps ls n = σ n
theorem substAssign_of_mem_zip (σ) {ps ls p v} (hnd : ps.Nodup) (h : (p, v) ∈ ps.zip ls) :
    substAssign σ ps ls p = eval σ v
theorem exists_mem_zip {p} : ∀ {ps ls}, ps.length = ls.length → p ∈ ps → ∃ v, (p, v) ∈ ps.zip ls
theorem normalizesToZero_instantiate (hs) (he) ps ls {l} (h : normalizesToZero l = true) :
    normalizesToZero (instantiate hp eqp ps ls l) = true
theorem isNotZero_instantiate (hs) (he) ps ls {l} (h : isNotZero l = true) :
    isNotZero (instantiate hp eqp ps ls l) = true
theorem isGeq_instantiate (hs) (he) {sort} (hsort : SortSpec sort) n ps ls {l1 l2}
    (h : isGeq sort n l1 l2 = true) (σ) :
    eval σ (instantiate hp eqp ps ls l2) ≤ eval σ (instantiate hp eqp ps ls l1)
theorem isEquivalentK_instantiate (hs) (he) ps ls {l1 l2} (h : isEquivalentK l1 l2 = true) (σ) :
    eval σ (instantiate hp eqp ps ls l1) = eval σ (instantiate hp eqp ps ls l2)
theorem hasParam_sound : HpSound hasParam
theorem beq_sound : EqpSound (fun a b => a == b)
```

`substAssign σ ps ls n` is `eval σ v` for the first `v` paired with `n`, else `σ n`.

**Side conditions.** The substitution lemma needs none: `substAssign` reads the C++ lookup as it is, first match and shorter list included. The conditions come in when `substAssign` is read as "σ updated at each `ps[i]` by `ls[i]`". That reading needs no duplicate in `ps` (`substAssign_of_mem_zip`; with `ps = [0, 0]` the pair `(0, 1)` is in the zip, but 0 takes the value 0) and equal lengths (`exists_mem_zip`; with `ls` shorter, a name in `ps` is left unsubstituted). Both examples are in the file. The kernel enforces both before instantiating, not in `instantiate`, which only asserts the length in debug builds (K140). Duplicates are rejected on every declaration path (K156, K157; `inductive.cpp` line 869 calls the same check). Lengths are checked in `infer_constant` (K150), guarded in recursor reduction (`inductive.h` line 105), and turned into a panic in `instantiate_type_lparams` and `instantiate_value_lparams` (K149). A panic aborts, so a mismatch reaching those is a crash, not a wrong answer.

**Corollaries.** A level that is zero, or nonzero, under every assignment stays so under every instantiation: a Prop stays a Prop, and an inductive predicate stays one. An `is_geq` or `is_equivalent` answer on uninstantiated levels holds for every instance. So for these level judgments, checking a polymorphic declaration once covers all its instances.

**Crux.** Hard step: the smart constructors change the result's shape, so the lemma is not syntactic. Disposition: proved, reusing `eval_mkMax2` and `eval_mkImax`. Second hard step: the `has_param` and pointer shortcuts. Disposition: pre-empted by choice of object. They are oracles constrained only by soundness, so the lemma covers every pointer behaviour.

**Differential** (`tests/LevelInstDiff.lean`). For a random level L over u0..u2, the test declares `axiom C.{u0,u1,u2} : Sort L` and asks `Kernel.check` for the type of `C.{A0,A1,A2}` with random A's over u3, u4. Over 1508 instances (8 hand-picked, 1500 random), the kernel's `Sort X` equals `Sort (instantiateK [0,1,2] [A0,A1,A2] L)` structurally every time (0 disagreements). X also evaluates as the lemma says under 4 assignments each (0 failures). Two wrong mirrors are caught: plain substitution without smart constructors (1479 of 1508), and the oracle mirror with `has_param` always true and pointer equality always false (440 of 1508). So the test sees both the smart constructors and the shortcuts. Runtime 2 s.

**Verdict.** Proved for the mirror, for every sound flag and pointer behaviour. The structural mirror is tested against the compiled kernel with no disagreement. The side conditions are enforced at the entry points, read from source and receipted, not proved. Confidence that the mirror is the C++: high.

## 2. is_prop

**What the C++ does.** `is_prop(e)` infers the type of `e`, makes it a sort with `ensure_sort`, and tests its level with `normalizes_to_zero` (K057, K058). `ensure_sort` returns the type if it is a sort, else its `whnf` if that is a sort, else throws (K152).

**Mirror.** Terms are an abstract type `E`. Inference, `whnf` and the sort test are an `Oracle`, and a thrown exception is `none`. `isProp O e` is the C++ body.

**Theorems** (namespace `Formalization.Kernel.IsProp`):

```lean
theorem ensureSort_eq_some_iff (O : Oracle E) (t : E) (l : Level) :
    ensureSort O t = some l ↔
      O.sortLevel t = some l ∨ (O.sortLevel t = none ∧ ∃ t', O.whnf t = some t' ∧ O.sortLevel t' = some l)
theorem isProp_eq_some_iff (O : Oracle E) (e : E) (b : Bool) :
    isProp O e = some b ↔ ∃ t l, O.infer e = some t ∧ ensureSort O t = some l ∧ normalizesToZero l = b
theorem isProp_true_iff {O e t l} (ht : O.infer e = some t) (hl : ensureSort O t = some l) :
    isProp O e = some true ↔ ∀ σ, eval σ l = 0
theorem isProp_false_iff {O e t l} (ht : O.infer e = some t) (hl : ensureSort O t = some l) :
    isProp O e = some false ↔ ∃ σ, eval σ l ≠ 0
theorem isProp_none_of_not_sort {O e t} (ht : O.infer e = some t) (h1 : O.sortLevel t = none)
    (h2 : ∀ t', O.whnf t = some t' → O.sortLevel t' = none) : isProp O e = none
theorem normalizesToZero_congr {l l'} (h : ∀ σ, eval σ l = eval σ l') :
    normalizesToZero l = normalizesToZero l'
theorem isProp_congr_equiv {l l'} (h : isEquivalentK l l' = true) :
    normalizesToZero l = normalizesToZero l'
theorem bug14613_shape :
    ∃ (O : Oracle Level) (e : Level), isProp O e = some true ∧ isPropSyntactic O e = some false
theorem bug14807_shape :
    ∃ (O : Oracle (Option Level)) (e : Option Level), isProp O e = some true ∧ isPropNoSort O e = some false
```

**What it covers.** Given the sort `ensure_sort` returns, `is_prop` answers true exactly when the sort's level is zero under every assignment, and false exactly when some assignment makes it nonzero. Both directions matter. A false positive identifies proofs of a non-proposition (K155, K158). A false negative lets `infer_proj` (K154) and structure eta (K159) take data out of a proof, which is the danger the source itself names (K153). On a type that neither is nor reduces to a sort, `is_prop` throws rather than answering. The answer depends only on the level's value, so it is the same for any level the reduction could produce that `is_equivalent` identifies with it.

**What it does not cover.** Whether inference returns the type of `e`. Whether `whnf` preserves meaning and exposes a sort whenever one is reachable. Both are hypotheses of the model and belong to TB-K-DEFEQ. A `whnf` that misses a sort makes `is_prop` throw, which rejects. A `whnf` that returns a wrong sort makes `is_prop` answer about the wrong level, and nothing here rules that out. The callers' use of the answer is not covered either. Found on reading: every caller passes a type (K154, K155, K158, K159), so with correct inference the throw branch is unreachable. It is defensive.

**Crux.** Hard step: Prop up to universe normalization, the `imax 1 0` case. Disposition: cited, from `normalizesToZero_iff` (TB-K-LEVEL). Second hard step: whether the type is a sort at all. Disposition: pre-empted by choice of object. With `whnf` an oracle, what remains is the case split of `ensure_sort`, which is proved, and the semantic question moves to `whnf`.

**Differential** (`tests/IsPropDiff.lean`). The test takes 510 levels (10 hand-picked, 500 random) over u0..u2 and builds three shapes of a type P whose type is `Sort L` only up to reduction: directly, through a beta redex, and through a definition that `whnf` unfolds. That gives 1530 types. Per type the kernel answers two questions that turn on `is_prop(P)`: `add_theorem` of `theorem t : P := p`, and `Kernel.isDefEq p q` for two axioms `p q : P` (proof irrelevance). The mirror `isProp` runs on an oracle made of the kernel's own `Kernel.check`, `Kernel.whnf` and `Sort` test. All four agree on all 1530: theorem acceptance, proof irrelevance, the mirror, and `normalizesToZero L`. 423 are Prop. The control `def d : P := p` is accepted every time. The bug shapes run on the same oracle and are caught: syntactic zero 39 times (the 13 non-syntactic-zero levels, in each of 3 shapes), no `ensure_sort` 282 times (every Prop in the beta and delta shapes). Runtime 2 s.

**Verdict.** Proved for the mirror, conditional on the oracles. Tested with the kernel as oracle, no disagreement. The claim of TB-K-PROP, "decides propositionhood up to universe normalization and only on sorts", is now proved for the function body and stays redundant for the whole, because inference and `whnf` are not proved.

## Where the 2026 Prop bugs lived

Both bugs were in `is_prop`'s own body, the part these theorems cover. Neither was in `normalizes_to_zero`, and neither was in the oracles.

| Bug | Ledger description | Part of is_prop | Direction | Theorem that fails on the shape |
|---|---|---|---|---|
| #14613 | sorts recognized as Prop only syntactically | the level test on the sort (last line, K058) | false negative on `imax 1 0` | `isProp_true_iff`; witness `bug14613_shape` |
| #14807, #14843 | is_prop did not require a sort | the step from inferred type to sort (`ensure_sort`, K057, K152); #14843 the copy in inductive.h | false negative on a type whose sort appears only after `whnf` | `isProp_true_iff` via `ensureSort_eq_some_iff`; witness `bug14807_shape` |

Both were false negatives, so both were exploitable through projections and structure eta, not through proof irrelevance. At the pin the inductive.h copy is gone: `to_cnstr_when_structure` calls the shared `is_prop` (K159), so one proof covers both sites. Caveat, graduated: the pre-fix C++ is not receipted here. `isPropSyntactic` and `isPropNoSort` model the ledger's one-line descriptions, not transcriptions. "The proof would have failed on each bug" holds for those shapes, and is likely but unverified for the historical code. Receipting the two fix diffs would close this.

## Checks run

- `lake build Formalization Blueprint`: passes. No `sorry`, no `omega`. `tests/KernelExposure.lean`: checked 222, exposed 0.
- `scripts/gold.sh` (working tree): challenge build 2 s. Gold accepted under `--paranoid` by all six kernels (19 s). Both negatives rejected.
- `node scripts/check.mjs --check`: ok, with the receipts staged, not appended. With them appended, `scripts/receipt.mjs` lands all 20 and `check.mjs` then fails only because no node cites them yet.
- `tests/LevelInstDiff.lean`, `tests/IsPropDiff.lean`: as above, wired into `.github/workflows/check.yml`.

## Draft node text

**New node TB-K-LEVELINST** (parent TB-K-PROP, status proved).

Title: "Universe instantiation preserves meaning"

Claim: "Evaluating instantiate(l, ps, ls) under an assignment equals evaluating l under that assignment with each name in ps replaced by the value of the level paired with it; with no duplicate in ps and equal lengths, which the kernel enforces at its entry points, that is the update of each ps[i] by ls[i]."

Residual: "Proved for a Lean mirror of instantiate, update_succ, update_max and replace (Formalization/Kernel/LevelInst.lean), on the mk_max and mk_imax mirrors of LevelGeq.lean. The has_param flag and pointer equality are oracles constrained only by soundness, so the lemma covers every pointer behaviour; the smart constructors make the result's shape differ from plain substitution (max u u with u := v gives v). The substitution lemma itself needs no side condition, because the mirror reads the C++ lookup as it is: first occurrence wins, the walk stops at the shorter list. The intended reading needs no duplicates and equal lengths. instantiate only asserts the length; the kernel rejects duplicate universe parameters on every declaration path, checks the count in infer_constant, guards it in recursor reduction and panics in instantiate_type_lparams. Corollaries: a Prop stays a Prop, and is_geq and is_equivalent answers on a polymorphic declaration hold for every instance. Faithfulness is tested, not proved: tests/LevelInstDiff.lean (in CI) compares the kernel's inferred type of 1508 constant instances with the mirror structurally, with 0 disagreements; plain substitution would be caught 1479 times and a mirror without the shortcuts 440 times. The proof avoids omega (tests/KernelExposure.lean). Report: reports/2026-10-03-instantiate-isprop.md."

Receipts: K140, K141, K142, K143, K144, K145, K146, K147, K148, K149, K150, K151, K156, K157, K092.

Lean: `Formalization.Kernel.LevelInst.eval_instantiate`, `Formalization.Kernel.LevelInst.eval_instantiateK`, `Formalization.Kernel.LevelInst.substAssign_of_not_mem`, `Formalization.Kernel.LevelInst.substAssign_of_mem_zip`, `Formalization.Kernel.LevelInst.exists_mem_zip`, `Formalization.Kernel.LevelInst.normalizesToZero_instantiate`, `Formalization.Kernel.LevelInst.isNotZero_instantiate`, `Formalization.Kernel.LevelInst.isGeq_instantiate`, `Formalization.Kernel.LevelInst.isEquivalentK_instantiate`, `Formalization.Kernel.LevelInst.hasParam_sound`, `Formalization.Kernel.LevelInst.beq_sound`.

**New node TB-K-ISPROP** (parent TB-K-PROP, status proved).

Title: "is_prop is exact given inference and whnf"

Claim: "Given the sort that ensure_sort returns for the inferred type, is_prop answers true exactly when the sort's level is zero under every assignment and false exactly when it is not; on a type that neither is nor reduces to a sort it throws."

Residual: "Proved for a Lean mirror of is_prop and ensure_sort (Formalization/Kernel/IsProp.lean) over abstract terms, with inference, whnf and the sort test as an oracle. The level step is cited from TB-K-LEVEL. Not covered: that inference is correct and that whnf preserves meaning and exposes a reachable sort (TB-K-DEFEQ); a whnf that misses a sort makes is_prop throw, a whnf that returns a wrong sort is not ruled out. Both 2026 Prop bugs were false negatives in this function's body: #14613 in the level test (syntactic zero), #14807 and #14843 in the step from type to sort (no ensure_sort). The two shapes, as the ledger describes them, are shown not exact in the model (bug14613_shape, bug14807_shape); the pre-fix code is not receipted. At the pin the inductive.h copy calls the shared is_prop, so one proof covers both sites. Every caller passes a type, so the throw branch is defensive. Faithfulness is tested, not proved: tests/IsPropDiff.lean (in CI) runs the mirror on the kernel's own inference and whnf over 1530 types in three shapes (sort, beta redex, delta), and it agrees with add_theorem and with proof irrelevance every time (423 Prop); the syntactic-zero shape would be caught 39 times and the no-ensure_sort shape 282 times. Report: reports/2026-10-03-instantiate-isprop.md."

Receipts: K057, K058, K152, K153, K154, K155, K158, K159, K016, K017, K025.

Lean: `Formalization.Kernel.IsProp.ensureSort_eq_some_iff`, `Formalization.Kernel.IsProp.isProp_eq_some_iff`, `Formalization.Kernel.IsProp.isProp_true_iff`, `Formalization.Kernel.IsProp.isProp_false_iff`, `Formalization.Kernel.IsProp.isProp_none_of_not_sort`, `Formalization.Kernel.IsProp.normalizesToZero_congr`, `Formalization.Kernel.IsProp.isProp_congr_equiv`, `Formalization.Kernel.IsProp.bug14613_shape`, `Formalization.Kernel.IsProp.bug14807_shape`.

**TB-K-PROP residual, sentence to append:** "The function body is proved exact given its oracles (TB-K-ISPROP), and universe instantiation preserves Prop (TB-K-LEVELINST); the node stays redundant because inference and whnf are not proved."

## For the coordinator

- Append `reports/instantiate-isprop/receipts-pending.json` with `node scripts/receipt.mjs` in the same commit as the nodes that cite it. K140 to K159 are all cited by the drafts above.
- README: add `tests/LevelInstDiff.lean` and `tests/IsPropDiff.lean` to the script table, and the two files to the closed-library sentence.
- TB-PIPELINE residual lists the CI tests; add the two new ones.
- `coverage.json` is not regenerated. Once the nodes land, units level-instantiate (88 lines) and is-prop (20 lines; inference and whnf excluded) should move to proved.
- No parallel-worker area (Expr, #14806, #14616) was touched.
