// Role: the trusted-base map. Each node is one thing a Lean theorem in this repository relies on.
// Contract: exports NODES. Checked and rendered by scripts/check.mjs into TRUSTED-BASE.md.
// Status vocabulary (CONTRACT.md): proved, redundant, receipted, assumed, open.
//   proved     a machine-checked proof covers it;
//   redundant  independent implementations check it, so a failure needs a bug shared by all of them;
//   receipted  established by sources quoted at hashed offsets, not re-derived here;
//   assumed    trusted with no check this repository can run;
//   open       a known gap, with what would close it.
"use strict";

const NODES = [
  {
    id: "TB-ROOT", parent: null, status: "open",
    title: "A theorem here means what its statement says",
    claim: "A Lean theorem in this repository is true of the mathematical objects its statement names.",
    residual: "Splits into a logic that is consistent (TB-LOGIC), axioms in use that are the standard three (TB-AXIOMS), a checker that accepts only well-typed terms (TB-KERNEL, TB-RUNTIME, TB-INDEP), a pipeline that feeds the checker what was written (TB-ELAB, TB-OLEAN, TB-COMPARATOR), and a statement that says what is meant (TB-STATEMENT). The last is open by nature: no checker reaches it.",
    receipts: ["K043"],
  },
  {
    id: "TB-THREAT", parent: "TB-ROOT", status: "receipted",
    title: "Threat model: everything produced here is in the malicious class",
    claim: "The reference manual classes un-reviewed AI-generated proofs as malicious, and the FRO treats AI-generated proofs as a potential source of malicious proofs.",
    residual: "This repository's proofs are AI-generated. Policy: they are checked as if adversarial, whatever the intent, which means the gold standard (TB-PIPELINE), not the blue check marks or lake build.",
    receipts: ["K035", "K012", "K011"],
  },
  {
    id: "TB-LOGIC", parent: "TB-ROOT", status: "receipted",
    title: "Consistency of Lean's type theory",
    claim: "Lean's logic is consistent relative to ZFC with n inaccessible cardinals for every finite n (Carneiro's thesis).",
    residual: "The thesis proof does not cover nested inductive types or structure eta, both in Lean 4. Unique typing and definitional inversion were downgraded to conjectures after an error in a technical lemma; consistency survives by a route that avoids them. The relative consistency proof is not yet formalized. The bug-hunt postmortem reports that ind-models derives inductive types from first principles and that the soundness bugs were implementation mistakes.",
    receipts: ["K050", "K051", "K052", "K053", "K054", "K056", "K022"],
  },
  {
    id: "TB-AXIOMS", parent: "TB-ROOT", status: "receipted",
    title: "Axioms in use: propext, Classical.choice, Quot.sound",
    claim: "#print axioms on every exported theorem lists only the three standard axioms.",
    residual: "Native computation introduces a dedicated axiom per computation (since 4.29; Lean.trustCompiler removed in 4.35.0) and external checkers cannot check it. Policy here: no native_decide, no bv_decide, no custom axioms outside named, receipted floors; enforced by an axiom audit in CI (not yet built).",
    receipts: ["K036", "K037", "K045", "K044"],
  },
  {
    id: "TB-KERNEL", parent: "TB-ROOT", status: "redundant",
    title: "The official kernel accepts only well-typed declarations",
    claim: "The C++ kernel at the pinned commit (8048 lines in src/kernel, trusted-base/kernel-inventory.json) rejects every ill-typed declaration.",
    residual: "The ledger holds six kernel soundness bugs, all fixed by v4.33.1 (2026-08-21). #14576 and the hunt bugs were reachable only through metaprogramming, and the CVE exploit through a metaprogram on the ordinary checked path; submitting declarations directly is exactly what an adversarial proof does. The kernel is redundant, not proved: its guarantee is that other checkers would also have to fail. Groups hunting with publicly available models reported no bugs, so the hunt measures one strong searcher, not the space.",
    receipts: ["K003", "K076", "K004", "K048", "K024", "K069"],
  },
  {
    id: "TB-K-INDUCTIVE", parent: "TB-KERNEL", status: "redundant",
    title: "Inductive types: nested, mutual, auxiliary declarations",
    claim: "inductive.cpp admits only inductive declarations with a model.",
    residual: "The densest bug site: #14576, #14582, #14616, #14607, #14615. Nested occurrences are compiled to auxiliary types and restored, and both bugs here lived in that translation. ind-models checks this layer independently by constructing models. In the closed proofs' closure the only nested inductive is Lean.Syntax. It is reached only because omega's proofs use LawfulGetElem, whose auto-param field mentions Syntax, so the nested-inductive code enters these proofs' trust through one declaration (14 restorations). Acc is the only reflexive inductive. Proof style controls this exposure. Since the closed library was rewritten without omega, its closure has no nested inductive, and the kernel runs no nested restoration while checking it (0, down from 14). Acc remains, because LevelGeq's definitions use well-founded recursion (reports/2026-10-02-omega-free-test.md, addendum; guarded in CI by tests/KernelExposure.lean). Blueprint (reports/2026-10-03-inductive-blueprint.md): three pieces of inductive.cpp are mirrored in Lean (Blueprint/Kernel/Inductive*.lean over the closed Expr mirror, Formalization/Kernel/Expr.lean, full file read at 470d5ce, sha256 matching the receipt; the mirrored line ranges are not yet receipted). The universe gates (large elimination, K target, field universe) decide exactly their documented criteria under every universe assignment (proved). check_uniform_ind_occs, the structural fix after #14576, accepts only declarations whose every occurrence is applied to the parameters, and keeps that property once the parameters are free variables (proved). Nested elimination is undone exactly by restoration on constructor types, given the #14607 and #14616 checks; the #14616 shape is shown to break the identity (stated; one sorry, restore_eliminateCtor). These are syntactic, about the mirrors, and not yet differentially tested. The node's claim, that an accepted declaration has a model, is stated nowhere: it needs a typing judgment for inductive declarations, which lean4lean also leaves as sorry (VInductDecl.WF, VEnv.addInduct at 8223d22). Recursor construction stays trusted code, re-checked at this pin by check_recursors with the type checker (TB-K-DEFEQ). Positivity is checked only by the C++ and by ind-models. Found on reading: nested elimination renames auxiliary constructors with replace_prefix, which leaves a constructor outside its type's namespace unchanged; check_name then rejects the declaration, so the gap is incompleteness, and restoration relies on it. The #14616 guard itself is proved exact and differentially tested (TB-K-NESTEDGUARD).",
    receipts: ["K001", "K002", "K062", "K063", "K022"],
  },
  {
    id: "TB-K-NESTEDGUARD", parent: "TB-K-INDUCTIVE", status: "proved",
    title: "No accepted inductive declaration mentions a _nested name",
    claim: "add_inductive passes check_no_nested_aux iff no type or constructor type of the declaration has a constant or projection whose name is _nested or under it (#14616).",
    residual: "Proved for a Lean mirror (Formalization/Kernel/NestedGuard.lean) of inductive.cpp:1222-1247 against an independent subterm specification: checkNoNestedAux_iff, guardDecl_iff. guardDecl_restore_hyp discharges the hypothesis IND-NESTED-1 (Blueprint/Kernel/InductiveNested.lean) takes from this check. Non-degeneracy: v4.32.0 had no guard and accepts the #14616 shape (preFix_accepts); a constants-only guard misses a projection (constOnly_misses). Differentially tested (tests/NestedGuardDiff.lean, in CI): over 2,416 declarations the kernel's reserved-prefix rejections (856) agree with the mirror every time, and two wrong guards are caught 260 and 376 times. The guard reads names in terms, not declared names. A type or constructor named under _nested is accepted, but nothing can then refer to it from an inductive declaration. A mutual block that declares the very name its nested occurrence would get is rejected as a duplicate (probe, not proof). Syntactic, about the mirror; says nothing about models. The Expr mirror it uses moved to the closed library (Formalization/Kernel/Expr.lean).",
    receipts: ["K063", "K026", "K168", "K169", "K170", "K171", "K172", "K178"],
    lean: ["Formalization.Kernel.NestedGuard.checkNoNestedAux_iff", "Formalization.Kernel.NestedGuard.guardDecl_iff", "Formalization.Kernel.NestedGuard.guardDecl_restore_hyp", "Formalization.Kernel.NestedGuard.preFix_accepts", "Formalization.Kernel.NestedGuard.constOnly_misses"],
  },
  {
    id: "TB-K-PROP", parent: "TB-KERNEL", status: "redundant",
    title: "Propositions, sorts, universe normalization",
    claim: "is_prop decides propositionhood up to universe normalization and only on sorts.",
    residual: "#14613 and #14807 both broke proof irrelevance by misjudging what is a Prop. #14807 is the one hunt bug nanoda also accepted. In the feature profile, proof irrelevance made 21 positive decisions in the first 6128 of its 33047 calls: in the trusted base of the closed proofs, but rarely. The function body is proved exact given its oracles (TB-K-ISPROP), and universe instantiation preserves Prop (TB-K-LEVELINST); the node stays redundant because inference and whnf are not proved.",
    receipts: ["K057", "K058", "K016", "K017"],
  },
  {
    id: "TB-K-LEVELINST", parent: "TB-K-PROP", status: "proved",
    title: "Universe instantiation preserves meaning",
    claim: "Evaluating instantiate(l, ps, ls) under an assignment equals evaluating l under that assignment with each name in ps replaced by the value of the level paired with it; with no duplicate in ps and equal lengths, which the kernel enforces at its entry points, that is the update of each ps[i] by ls[i].",
    residual: "Proved for a Lean mirror of instantiate, update_succ, update_max and replace (Formalization/Kernel/LevelInst.lean), on the mk_max and mk_imax mirrors of LevelGeq.lean. The has_param flag and pointer equality are oracles constrained only by soundness, so the lemma covers every pointer behaviour; the smart constructors make the result's shape differ from plain substitution (max u u with u := v gives v). The substitution lemma itself needs no side condition, because the mirror reads the C++ lookup as it is: first occurrence wins, the walk stops at the shorter list. The intended reading needs no duplicates and equal lengths. instantiate only asserts the length; the kernel rejects duplicate universe parameters on every declaration path, checks the count in infer_constant, guards it in recursor reduction and panics in instantiate_type_lparams. Corollaries: a Prop stays a Prop, and is_geq and is_equivalent answers on a polymorphic declaration hold for every instance. Faithfulness is tested, not proved: tests/LevelInstDiff.lean (in CI) compares the kernel's inferred type of 1508 constant instances with the mirror structurally, with 0 disagreements; plain substitution would be caught 1479 times and a mirror without the shortcuts 440 times. The proof avoids omega (tests/KernelExposure.lean). Report: reports/2026-10-03-instantiate-isprop.md.",
    receipts: ["K140", "K141", "K142", "K143", "K144", "K145", "K146", "K147", "K148", "K149", "K150", "K151", "K156", "K157", "K092"],
    lean: ["Formalization.Kernel.LevelInst.eval_instantiate", "Formalization.Kernel.LevelInst.eval_instantiateK", "Formalization.Kernel.LevelInst.substAssign_of_not_mem", "Formalization.Kernel.LevelInst.substAssign_of_mem_zip", "Formalization.Kernel.LevelInst.exists_mem_zip", "Formalization.Kernel.LevelInst.normalizesToZero_instantiate", "Formalization.Kernel.LevelInst.isNotZero_instantiate", "Formalization.Kernel.LevelInst.isGeq_instantiate", "Formalization.Kernel.LevelInst.isEquivalentK_instantiate", "Formalization.Kernel.LevelInst.hasParam_sound", "Formalization.Kernel.LevelInst.beq_sound"],
  },
  {
    id: "TB-K-ISPROP", parent: "TB-K-PROP", status: "proved",
    title: "is_prop is exact given inference and whnf",
    claim: "Given the sort that ensure_sort returns for the inferred type, is_prop answers true exactly when the sort's level is zero under every assignment and false exactly when it is not; on a type that neither is nor reduces to a sort it throws.",
    residual: "Proved for a Lean mirror of is_prop and ensure_sort (Formalization/Kernel/IsProp.lean) over abstract terms, with inference, whnf and the sort test as an oracle. The level step is cited from TB-K-LEVEL. Not covered: that inference is correct and that whnf preserves meaning and exposes a reachable sort (TB-K-DEFEQ); a whnf that misses a sort makes is_prop throw, a whnf that returns a wrong sort is not ruled out. Both 2026 Prop bugs were false negatives in this function's body: #14613 in the level test (syntactic zero), #14807 and #14843 in the step from type to sort (no ensure_sort). The two shapes, as the ledger describes them, are shown not exact in the model (bug14613_shape, bug14807_shape); the pre-fix code is not receipted. At the pin the inductive.h copy calls the shared is_prop, so one proof covers both sites. Every caller passes a type, so the throw branch is defensive. Faithfulness is tested, not proved: tests/IsPropDiff.lean (in CI) runs the mirror on the kernel's own inference and whnf over 1530 types in three shapes (sort, beta redex, delta), and it agrees with add_theorem and with proof irrelevance every time (423 Prop); the syntactic-zero shape would be caught 39 times and the no-ensure_sort shape 282 times. Report: reports/2026-10-03-instantiate-isprop.md.",
    receipts: ["K057", "K058", "K152", "K153", "K154", "K155", "K158", "K159", "K016", "K017", "K025"],
    lean: ["Formalization.Kernel.IsProp.ensureSort_eq_some_iff", "Formalization.Kernel.IsProp.isProp_eq_some_iff", "Formalization.Kernel.IsProp.isProp_true_iff", "Formalization.Kernel.IsProp.isProp_false_iff", "Formalization.Kernel.IsProp.isProp_none_of_not_sort", "Formalization.Kernel.IsProp.normalizesToZero_congr", "Formalization.Kernel.IsProp.isProp_congr_equiv", "Formalization.Kernel.IsProp.bug14613_shape", "Formalization.Kernel.IsProp.bug14807_shape"],
  },
  {
    id: "TB-K-LEVEL", parent: "TB-K-PROP", status: "proved",
    title: "Level-zero predicates are exact",
    claim: "normalizes_to_zero decides 'zero under every assignment' and is_not_zero decides 'nonzero under every assignment', exactly.",
    residual: "Proved for a Lean mirror of the two C++ functions (Formalization/Kernel/Level.lean), against the imax semantics of Lean's own Nat.imax. The proof covers the mirror, not the C++. That the mirror matches the C++ rests on reading the receipted source, now backed by a differential test against the compiled kernel (tests/LevelPredDiff.lean, in CI): over 1,514 levels the kernel's theorem check and its recursor's elimination universe agree with both mirrors every time, and two deliberately wrong mirrors (syntactic zero; imax read on both sides) are caught 58 times in 314. A test, not a proof: the C++ still runs on the runtime. Every Prop decision in the kernel goes through normalizes_to_zero (is_prop, inductive.cpp, the structure-eta helper in inductive.h), so the 2026 Prop bugs were in what reached these predicates, not in the predicates. The next predicate on this path, is_geq, is proved sound in TB-K-LEVELGEQ. Stratification (reports/2026-10-02-stratification-pilot.md): replaying the closure of every closed-library proof through the official kernel under trace, normalizes_to_zero answered true only on a literal zero (1396 of 35860 calls). The non-syntactic case behind #14613 never arose, so the proof of the hard direction was checked without using it. The proofs avoid omega, so their kernel trust excludes GMP and the nested-inductive module (reports/2026-10-02-omega-free-test.md).",
    receipts: ["K077", "K078", "K079", "K058", "K102"],
    lean: ["Formalization.Kernel.Level.normalizesToZero_iff", "Formalization.Kernel.Level.isNotZero_iff"],
  },
  {
    id: "TB-K-LEVELGEQ", parent: "TB-K-INDUCTIVE", status: "proved",
    title: "Universe comparison is_geq is sound",
    claim: "If is_geq(l1, l2) answers true, then l1 is at least l2 under every assignment of universe parameters. It gates the universe of every constructor field of an inductive type.",
    residual: "Proved for a Lean mirror (Formalization/Kernel/LevelGeq.lean) of is_geq, is_geq_core, normalize, is_norm_lt, mk_max and mk_imax. There are three parts. is_norm_lt is a strict total order, so std::sort is well defined on it. normalize preserves meaning for any sort meeting std::sort's postcondition. is_geq is sound. Sortedness is load-bearing: normalize keeps only the last leading explicit universe, and with the sort removed a property test finds 1821 violations (max 3 (max 1 u) becomes max 1 u). Modelling: std::sort is abstracted by its postcondition; the mutual recursion takes fuel and answers false when it runs out, which covers every terminating run; parameter names are Nat, standing in for name::operator<. The proof covers the mirror. Its faithfulness is tested, not proved: tests/LevelGeqDiff.lean sends 1611 random inductive declarations straight to the compiled kernel, where acceptance turns on is_geq for the constructor field. The mirror agrees with the kernel on every one that reached the is_geq check (630 accepted, 896 rejected as too big). The other 85 were rejected earlier for a different reason (TB-K-LEVELEQ). Prior art: lean4lean proves the same kind of soundness, with the same architecture (sort used only through permutation and sortedness), for the Lean standard library's level operations. Those differ from the C++ the kernel runs, so this node is the C++ counterpart of an existing result, not a first. Stratification: in the traced replay of every closed proof, normalize never saw two or more explicit universes in one max, the only case where sort order matters for soundness, and never saw an imax. So checking this proof used only the order-insensitive fragment of the function it is about. The proof avoids omega, including in its termination proofs, so its kernel trust excludes GMP and the nested-inductive module (reports/2026-10-02-omega-free-test.md, addendum).",
    receipts: ["K087", "K088", "K089", "K090", "K091", "K092", "K093", "K098", "K099", "K100", "K101"],
    lean: ["Formalization.Kernel.LevelGeq.normLt_irrefl", "Formalization.Kernel.LevelGeq.normLt_trans", "Formalization.Kernel.LevelGeq.normLt_total", "Formalization.Kernel.LevelGeq.eval_normalize", "Formalization.Kernel.LevelGeq.isGeq_sound"],
  },
  {
    id: "TB-K-DEFEQ", parent: "TB-KERNEL", status: "redundant",
    title: "Definitional equality, reduction, caches",
    claim: "is_def_eq and whnf agree with the typing judgment, and their caches do not change answers.",
    residual: "Two exploits went through caches: #14806 (order-dependent success cache) and CVE-2026-72711 (inference cache answering before a context check). The #14806 fix is proved on a mirror: the cache now answers only stored pairs (TB-K-DEFEQCACHE). Every kernel cache (two inference caches, whnf_core, whnf, the definitional-equality success and failure sets, unfold) is sound only under one invariant: free variables are globally unique with fixed types. The inference cache still answers before the context check, and fresh names are predictable (every checker starts the same _kernel_fresh sequence). Both are safe only because every declaration path rejects free variables before checking (TB-K-ENV). That precondition is the load-bearing line, and it is enforced at the entry points rather than in the checker. Reading: reports/2026-10-01-kernel-variant-reading.md. Feature profile of the closed proofs (reports/2026-10-02-kernel-feature-profile.md): structure eta (398 tries) and unit-like eta (199) made no positive decision, function eta made 9 of 412, projection reduction succeeds about half the time, and the caches hold 300k entries. Trust in these proofs rests on delta, projections and the caches, not on the eta rules.",
    receipts: ["K059", "K027", "K047", "K082", "K080", "K081"],
  },
  {
    id: "TB-K-DEFEQCACHE", parent: "TB-K-DEFEQ", status: "proved",
    title: "Definitional-equality cache keys answer only stored pairs",
    claim: "succeeded_before and failed_before answer a pair iff it, or its swap, was stored by cache_success or cache_failure; so with a symmetric uncached check, cached is_def_eq answers do not depend on evaluation order (#14806).",
    residual: "Proved for a Lean mirror (Formalization/Kernel/DefEqCache.lean) of type_checker.cpp:802-804, 908-944 and 1209-1214, over any term type and any hash. lookup_storeAll: after any sequence of stores, a lookup is true iff the pair was stored in either order. lookup_symm, lookup_storeAll_congr: lookups are symmetric and depend only on the set stored. runDefEq_eq: with the rest of is_def_eq as a symmetric oracle D, every query in every sequence is answered t == s || D t s. Non-degeneracy: a mirror of the pre-fix equiv_manager (v4.33.0, a union-find) answers a never-stored pair that D rejects and answers the same query differently in two orders (preFix_closure, preFix_order); the fixed cache does not (fixed_order). The fix replaced a transitive closure, not an argument-order dependence: the union-find was symmetric. Scope: the cache layer only. Nothing here says D agrees with the typing judgment or covers the free-variable uniqueness that makes sharing the cache sound (TB-K-DEFEQ, CVE-2026-72711). Not differentially tested: no kernel entry point exposes a type checker's cache across calls, and the only known non-transitive triples are exploit-grade and also need #14807 (reports/2026-10-03-fix-sites.md). The proofs avoid omega (tests/KernelExposure.lean).",
    receipts: ["K059", "K027", "K160", "K161", "K162", "K163", "K164", "K165", "K166", "K167", "K173", "K174", "K175", "K176", "K177"],
    lean: ["Formalization.Kernel.DefEqCache.lookup_storeAll", "Formalization.Kernel.DefEqCache.lookup_symm", "Formalization.Kernel.DefEqCache.lookup_storeAll_congr", "Formalization.Kernel.DefEqCache.runDefEq_eq", "Formalization.Kernel.DefEqCache.preFix_closure", "Formalization.Kernel.DefEqCache.preFix_order", "Formalization.Kernel.DefEqCache.fixed_order", "Formalization.Kernel.DefEqCache.exD_symm"],
  },
  {
    id: "TB-K-LEVELEQ", parent: "TB-K-DEFEQ", status: "open",
    title: "Level equivalence is incomplete",
    claim: "Sort l1 and Sort l2 are definitionally equal whenever l1 and l2 are equal under every assignment.",
    residual: "False at the pin, in the safe direction. is_equivalent compares normal forms structurally, and two independent gaps make it incomplete. (1) normalize's imax case returns mk_imax's result without normalizing it again. So imax u 3 normalizes to max u 3 but max u 3 to max 3 u. The same cause leaves a nested max unflattened, an explicit universe unsubsumed and an offset undistributed, and makes normalize non-idempotent (80,161 levels over one parameter). This is leanprover/lean4#12747 (open, P-low, code unchanged on master e70fdc7), plus one case the issue's reading misses: (imax 1 (max u v))+1 against (max u v)+1. (2) No structural rule handles an imax whose right side can be zero. imax (max u 1) u and u are equal and are rejected, as are five more families (reports/2026-10-02-normalize-completeness.md). The compiled kernel rejects one probe from every class (tests/LevelNormalizeComplete.lean, in CI); a differential over 756 equal pairs agrees with the mirror, and tests/LevelNormalizeDiff.lean finds 58 of 2014 random pairs equal on every assignment of 0..3 rejected by both. All of this is incompleteness, not unsoundness: is_equivalent is sound (TB-K-LEVELNORM). The elaborator simplifies imax before the kernel sees it, and Pi types reach class (2) from surface syntax but the elaborator rejects those terms first, so only directly built terms reach the gap; lean4lean, nanoda, con-leche and con-ron accept the original gap term (reports/2026-10-01-level-equivalence-gap.md). A proposed patch (renormalize a max returned by mk_imax; reports/normalize/normalize.patch, tested on the mirror, not compiled) closes (1) by exhaustive search to size 8 to 11 and on 900,000 random levels, and leaves (2). A zero-pattern case split over the patched normalizer is complete on every level searched. Blueprint/Kernel/LevelNormalizeComplete.lean states both results, with floors 1 and 3 paid and canonicity of imax-free normal forms owed. lean4lean decides equivalence completely with Géran's canonical form (read, not yet receipted), which fits its acceptance of the gap term.",
    receipts: ["K094", "K095", "K096", "K097", "K079"],
  },
  {
    id: "TB-K-LEVELNORM", parent: "TB-K-DEFEQ", status: "proved",
    title: "Level normalization and is_equivalent are sound",
    claim: "If is_equivalent(l1, l2) answers true, l1 and l2 are equal under every assignment of universe parameters; normalize preserves meaning.",
    residual: "Proved for a Lean mirror (Formalization/Kernel/LevelNormalize.lean, on the normalize mirror of LevelGeq.lean). normalize preserves meaning for every level and assignment, and is_equivalent is sound. std::sort is abstracted by its postcondition, and the abstraction is closed: an insertion sort meets it, and every sort that meets it gives the same normal form, because sorted permutations under the strict total order is_norm_lt are unique. So the mirror computes the kernel's normal form whatever std::sort returns. Level equality is structural, as the C++ operator== is. Parameter names are Nat; metavariables are omitted. Faithfulness is tested, not proved: tests/LevelNormalizeDiff.lean (in CI) sends 2014 conversions Sort B =?= Sort A straight to the compiled kernel; the mirror agrees on all of them (1480 accepted), and no accepted pair differs on any assignment of 0..3. The converse is false (TB-K-LEVELEQ): 58 pairs equal on every small assignment were rejected by both, all through normalize's imax case. The proof avoids omega (tests/KernelExposure.lean). Report: reports/2026-10-02-normalize-soundness.md.",
    receipts: ["K094", "K089", "K090"],
    lean: ["Formalization.Kernel.LevelNormalize.isort_spec", "Formalization.Kernel.LevelNormalize.normalize_sort_indep", "Formalization.Kernel.LevelNormalize.eval_normalizeK", "Formalization.Kernel.LevelNormalize.isEquivalent_sound", "Formalization.Kernel.LevelNormalize.isEquivalentK_sound"],
  },
  {
    id: "TB-K-ENV", parent: "TB-KERNEL", status: "redundant",
    title: "Declaration paths: definitions, theorems, opaques, axioms",
    claim: "Every add_* path in environment.cpp performs the same closure and type checks.",
    residual: "CVE-2026-72711: add_opaque lacked the closure check the other paths had; the exploit left #print axioms clean. At the pin every path (axiom, definition safe and unsafe, theorem, opaque, mutual, inductive types and constructors) checks for free variables before the checker sees the term; add_mutual shares one checker across its block and checks each value first. The fix author notes the comparator export format cannot express free variables, so the gold standard was never exposed to this class; it is reachable only by a metaprogram in the same process.",
    receipts: ["K046", "K048", "K049", "K061", "K083", "K084", "K085", "K086"],
  },
  {
    id: "TB-K-NAT", parent: "TB-KERNEL", status: "receipted",
    title: "Nat and String literal extensions",
    claim: "Kernel arithmetic on literals agrees with the unary definitions.",
    residual: "Computed by GMP, outside the type theory. Numerals are now bounded (#14849) to stay where GMP is well exercised; the FRO cannot rule out other GMP 6.3.0 exploits. A verified arithmetic package is planned, not shipped. In the feature profile, string-literal expansion never decided (398 tries) and Nat.shiftLeft never ran. Nat literal arithmetic and offset definitional equality decide a few percent of their calls. No literal in the closed proofs' closure reaches 2^63, but the kernel still enters GMP 11819 times: Nat.gcd on literals (11780, from omega) and Nat.pow 2 32 (39, also from omega's closure). Since the closed library was rewritten without omega, checking it needs no kernel GMP call at all (0, down from 11819), and reduce_nat runs 16624 times instead of 244627 (reports/2026-10-02-omega-free-test.md, addendum).",
    receipts: ["K060", "K030", "K019"],
  },
  {
    id: "TB-RUNTIME", parent: "TB-ROOT", status: "open",
    title: "Runtime: reference counting, memory, GMP",
    claim: "The runtime the kernel runs on does not corrupt the kernel's state.",
    residual: "Two proofs of False went through the runtime: reference-count overflow (#14838) and GMP 6.1.2 (#14833). Both fixes are present at the pin (sticky counts; the build requires GMP 6.3.0 unless FORCE_GMP is set) and in the installed binary, which is the official v4.35.0-rc3 tarball file for file. libleanshared.so, which the lean, leanchecker and the default and paranoid kernels run on, links GMP statically and carries no version string, but all 506 of its GMP functions match the shipped 6.3.0 archive byte for byte outside relocations, where the v4.33.0 (6.1.2) archive differs; its exported sticky-count paths freeze an overflowing count in a C test (scripts/gmp-version.py, in CI; reports/2026-10-02-gmp-binary.md). FORCE_GMP leaves no marker, so it is checked by code, not by flag. One bundled paranoid kernel, con-leche, is built on the v4.33.0 runtime: GMP 6.1.2 and no sticky counts. It cannot weaken an acceptance, since the gate needs all six kernels, but it is not an independent witness against these two classes (TB-INDEP). Open: the shipped archive is trusted to be GMP 6.3.0 (not rebuilt from source), the inline count paths are not tested in the binary, and the tarball digest was not compared with a published one. Checkers outside the Lean runtime (nanoda) catch this class. GMP is in the closed proofs' trusted base: 11819 kernel-side GMP calls, all on the small-number path (Nat.gcd and 2^32), plus 28683 in export parsing and 757 at startup (reports/2026-10-02-kernel-feature-profile.md). The kernel-side calls all came from omega. Since the closed library was rewritten without it, the kernel makes none while checking it; export parsing still makes 19430 (reports/2026-10-02-omega-free-test.md, addendum).",
    receipts: ["K013", "K014", "K028", "K029", "K064", "K065", "K066", "K018", "K023"],
  },
  {
    id: "TB-ELAB", parent: "TB-ROOT", status: "receipted",
    title: "Elaborator, tactics, metaprograms: untrusted by design",
    claim: "Nothing outside the kernel is trusted for soundness.",
    residual: "A metaprogram can send any declaration to the kernel and run arbitrary code at build time. lake build is not an adversarial check.",
    receipts: ["K008", "K011"],
  },
  {
    id: "TB-OLEAN", parent: "TB-ROOT", status: "receipted",
    title: "Build artifacts: .olean files and export",
    claim: "What the checker replays is what was built.",
    residual: "lean4checker trusts the .olean structure. comparator exports inside the sandbox and validates the format outside it (reports/2026-10-03-comparator-audit.md). Two hunt exploits (#14607, #14609) were caught at export.",
    receipts: ["K038", "K039", "K031", "K033"],
  },
  {
    id: "TB-INDEP", parent: "TB-ROOT", status: "redundant",
    title: "Independent checkers: no bug shared by all",
    claim: "No ill-typed declaration is accepted by every checker in use.",
    residual: "The gold standard's own residual. Correlation is real: lean4lean ported the reference kernel's inductive handling and shared #14576; the #14576 exploit was built to also pass an old nanoda; nanoda accepted #14807. In the current arena round the official kernel, nanoda, ind-models and lean4lean each reject all 71 invalid tests. The arena measures the tests it has, so this bounds known bug classes only. con-leche, one of the six kernels the paranoid gate runs, is bundled built on the v4.33.0 runtime (GMP 6.1.2, no sticky counts; reports/2026-10-02-gmp-binary.md), so against the #14833 and #14838 classes the gate's independence rests on the other five.",
    receipts: ["K042", "K005", "K006", "K016", "K017", "K067", "K068", "K069", "K070", "K071", "K072", "K073", "K074", "K075"],
  },
  {
    id: "TB-COMPARATOR", parent: "TB-ROOT", status: "receipted",
    title: "Comparator plumbing and sandbox",
    claim: "Given a challenge export built from a trusted checkout (--challenge-from-export), lake comparator accepts only a solution whose named theorems state the challenge's statements over the challenge's full transitive definitional closure, use only permitted axioms, and are accepted by every checker run; its sandbox confines the solution's build and export.",
    residual: "Read at 470d5ce (comparator is built into Lake at this toolchain; the nine files fetched from the tag are byte-identical to the installed ones) and attacked in tests/negative/comparator-attacks.sh (in CI; reports/2026-10-03-comparator-audit.md). The statement match is structural over the whole closure of the challenge statement, values and hints included, with the kernel's primitives bound to the challenge's; the axiom walk covers values and imports; leanchecker shares the matcher's parser and replays every safe constant. Eleven attacks were rejected (redefinition, auxiliary change, universe rename and specialisation, notation, instance priority and body, axiom in a dependency, implemented_by with native_decide, private names copied and forged). Accepted: when the challenge is built from the project, as lake comparator does by default, the project's lakefile (srcDir) or its shipped .lake (forged trace) chooses the statement, even with Challenge.lean, the lakefile and comparator.json byte-identical to the trusted ones; all six kernels certify the weakened statement under --paranoid, since it is genuinely proved. Only a challenge export built outside the solver's project closes this, which is why the claim is narrowed to it. Dependency resolution runs the untrusted lakefile with network access and leaves /run and /var readable, which the build step masks; reachability of host sockets through it is untested. Universe parameter names must match exactly and private names only match when forged; both fail conservatively. In a definitions-only configuration unsafe and partial constants are skipped by replay (read, not tested). Receipted, not redundant: there is one matcher and one axiom check.",
    receipts: ["K040", "K041", "K010", "K103", "K104", "K105", "K106", "K107", "K108", "K109", "K110", "K111", "K112", "K113", "K114", "K115", "K116", "K117", "K118", "K119", "K120", "K121", "K122", "K123", "K124"],
  },
  {
    id: "TB-VERIFIED", parent: "TB-ROOT", status: "open",
    title: "A verified kernel",
    claim: "A kernel proved correct against a formal specification of Lean's type theory.",
    residual: "lean4lean defines the typing judgment and verifies representative functions; the remainder is future work, and its consistency proof did not cover inductive types as of August 2026. When it lands, TB-KERNEL can move from redundant to proved for the parts covered, still on top of TB-RUNTIME.",
    receipts: ["K055", "K007", "K023"],
  },
  {
    id: "TB-PIPELINE", parent: "TB-ROOT", status: "redundant",
    title: "This repository's checking pipeline",
    claim: "Every theorem published here passes the gold standard: comparator against a trusted challenge file, with external checkers, plus lake check --paranoid and the axiom audit.",
    residual: "Built and green on GitHub: runs 1 to 4 (commits 424cb5d, f40ce58, 86bc383, add983d) all passed. On every push CI runs the map check, both library builds, the sorry inventory (the closed library must have none), the is_geq property and differential tests, the differential test of normalizes_to_zero and is_not_zero (tests/LevelPredDiff.lean), the differential test of is_equivalent (tests/LevelNormalizeDiff.lean), the level-equivalence completeness probes (tests/LevelNormalizeComplete.lean), the instantiation and is_prop differential tests (tests/LevelInstDiff.lean, tests/IsPropDiff.lean), the nested-guard differential test (tests/NestedGuardDiff.lean), the kernel-exposure guard (tests/KernelExposure.lean), the level-equivalence gap assertion, lake check --paranoid over six kernels, and seven negative controls (a correct proof accepted; a sorry, a custom axiom, native_decide, a changed statement and a sorry under comparator rejected). Redundant, not proved: the controls test the pipeline, not the kernels, and the comparator sandbox remains an assumption (TB-COMPARATOR). One known false-negative path: a term containing a raw imax u k with k a nonzero literal would fail the official kernel and so fail paranoid (TB-K-LEVELEQ; the failure is conservative). The comparator audit (reports/2026-10-03-comparator-audit.md) found CI ran comparator only in the negative controls, never on this repository's own theorems; that is fixed (reports/2026-10-03-gold-standard-ci.md), green on GitHub in run 18 (commit a1dc0c8, all four jobs): every theorem a proved node names has a hand-written challenge in challenges/, with the definitions its statement mentions written in full and none declared a definition hole, so comparator compares each definition's whole closure (scripts/check.mjs fails if a proved-node theorem has no challenge). A CI job builds and exports challenges/ from a sparse checkout holding no solution source, lakefile or .lake, on its own runner; the gold job checks the export's hash and runs lake comparator --challenge-from-export --paranoid against the project, and all six kernels accept (about 25 s). Two stronger challenges go through the same path and are rejected: completeness of is_equivalent (statement mismatch) and normalizes_to_zero with imax read as max (definition mismatch). The challenges/ tree at the judged commit is trusted, so a change there is a change to the claim.",
    receipts: ["K020", "K021", "K039", "K124"],
  },
  {
    id: "TB-STATEMENT", parent: "TB-ROOT", status: "open",
    title: "Statement fidelity",
    claim: "The formal statement says what the informal statement means.",
    residual: "No checker reaches this. It is the ledger's job (CONTRACT.md): every published statement carries its informal source, its definitions traced to receipts, and a non-degeneracy check.",
    receipts: ["K043"],
  },
];

module.exports = { NODES };
