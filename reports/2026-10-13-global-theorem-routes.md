# Consistency of the closed library, and routes to a theorem about the official kernel

Date 2026-10-13. Evidence marks: **read**, **secondary**, **inferred**, **recalled**, **unknown**. Verdicts: confirmed, marginal, plausible, needs refinement, dead. Working files in `reports/global-theorem/`.

## Question

Thomas Hales's guest post on Terence Tao's blog (2026-10-09, "What mathematicians should know about the Lean Theorem Prover: questions of reliability and AI") reports that no complete public relative-consistency proof covers Lean's type theory, and that con-leche (Breitner, Lean FRO) proves its own checker consistent relative to set theory with inaccessibles (**secondary**). Two questions follow for this repository. What does con-leche give the closed library today? And which route leads to a theorem about the official kernel, the one TB-KERNEL and TB-VERIFIED are about?

## Result 1: the closed library is consistent relative to set theory (confirmed)

The chain, each link read or run:

1. The pinned toolchain (v4.35.0-rc3, commit 470d5ce) bundles con-leche at b46cb0e (K908, **read**).
2. At b46cb0e, `no_proof_of_False` states that for any `V` with `[SetTheory V]`, an environment `checkDecls .verified` accepts holds no constant whose type is `False` (K900, **read**). `False` is installed from the checker's own pin, and a stream that redeclares it is rejected (K902, **read**).
3. `.verified` is the default mode (K911, **read**), and `lake check --paranoid` runs con-leche with no mode flag (K910, **read**).
4. The proof rests on the three standard axioms, by its own statement (K901, **read**) and by building `ConLecheTests.Axioms` at b46cb0e with the v4.33.0 toolchain its `lean-toolchain` names (**run**: 438 jobs, exit 0; its `#guard_msgs in #print axioms ConLeche.no_proof_of_False` pins `[propext, Classical.choice, Quot.sound]`).
5. `lake check --paranoid` passes over the closed library in CI-local and requires all six kernels to accept (TB-PIPELINE, **read**).

So the environment the closed library builds contains no proof of `False`, relative to the consistency of the set theory `SetTheory V` axiomatises (ZF with inaccessibles, K905 and the README, **read**). The proof needs none of the metatheory that Carneiro's thesis downgraded to conjecture: it builds a model of what the checker accepts and never states "accepted implies derivable" (K907, **read**). Nested inductives are inside it.

What this rests on, each now named in TB-LOGIC: the compiled con-leche binary matching the proved `checkDecls` (the Lean compiler and the v4.33.0 runtime it was built on, TB-RUNTIME); the export it reads (TB-OLEAN); and con-leche's proof itself, which is AI-generated under supervision (K904), so TB-THREAT applies to it as it does to this repository. The theorem is about con-leche and says nothing about the official kernel.

## Result 2: con-leche rejects what the official kernel accepts (confirmed)

The universal implication "the official kernel accepts, so con-leche accepts" is dead. Witness (`global-theorem/Opacity.lean`, from a reproducer ChatGPT produced and re-run here):

```lean
structure AuditProofBox : Prop where proof : True
theorem audit_box : AuditProofBox := ⟨True.intro⟩
noncomputable def audit_out : Nat := AuditProofBox.rec (motive := fun _ => Nat) (fun _ => 0) audit_box
-- audit_out_zero : audit_out = 0 := Eq.refl 0, sent straight to the kernel with Lean.addDecl
```

The official kernel unfolds the theorem `audit_box` to reduce the recursor; con-leche keeps theorem bodies opaque by design (K903). Results at our pin, rc3 (**run**): `lean` exit 0 with `audit_out_zero` depending on no axioms, `leanchecker` and `leanchecker-paranoid` exit 0 on the export, con-leche b46cb0e exit 1, "invalid: type mismatch in theorem audit_out_zero [...] (--verified)", and the bundled con-ron also rejects it. On the v4.35.0 release (con-leche 67f0463) the same holds: lean, leanchecker and leanchecker-paranoid accept, con-leche and con-ron reject with "type mismatch in theorem audit_out_zero" (**run**). The declaration is sound (`audit_out` is 0), so this is a completeness divergence, and con-leche's own REFERENCES says completeness is measured, not proved (K906). The paranoid gate would reject such a declaration, so it stays conservative.

## Routes to a theorem about the official kernel

Three external reports were read as leads (Argon, its deep-research mode, and ChatGPT, prompted with `/mnt/project-files/prompts/2026-10-13-global-kernel-theorem*.md`), each checked against source before anything here rests on it.

**A. Target con-leche's semantic `Model` directly from the official algorithm, carrying PropWhen as ghost state: plausible.** A theorem and a definition with the same body have the same denotation, so opacity is a checker choice rather than a limit of the model, and the witness class disappears without restricting the input. The cost is re-proving con-leche's preservation lemmas over the official algorithm's terms, a second consistency proof shaped to the C++, not glue. The mirrors already proved here (infer, whnf, is_def_eq given oracles, NatLit, recursor construction on PR #8 as TB-K-RECBUILD) are its inputs.

**B. Logical relations over a lean4lean-style judgment: needs refinement.** It would give a statement about Lean's type theory, not about one model, but it meets the open metatheory (Pi-injectivity, subject reduction for the untyped whnf the kernel runs before `infer_only`). One report's shortcut, an axiomatised `whnf_preserve` rule, is dead as stated: it builds subject reduction into the judgment and makes the theorem sorry-free by moving the conjecture into the definition. It is acceptable only as a named floor (CONTRACT.md).

**C. Per-run certificates: plausible, narrow.** A strict mode of the mirror whose trace guards exclude what con-leche refuses (no unfolding of theorem bodies, among others) would reduce "the official kernel accepted this run" to "con-leche accepts this environment" for runs that meet the guards. It needs no universal theorem, only replay tooling this repository already has, and it certifies runs, not the kernel.

Proposed ranking [ruling: operator, 2026-10-13]: Result 1 recorded now; A as the main line; B as the research bet; C only if A stalls.

## Other findings

- The recursor-synthesis gap both reports flagged is closed on PR #8 (TB-K-RECBUILD: the mirror of inductive.cpp 579 to 819 equals the textbook eliminator for non-nested, whnf-normal blocks; 3803 recursors and 5482 rules, 0 disagreements). What remains at that layer is its composition with TB-K-NESTED.
- OB-1, the bundled con-leche on the v4.33.0 runtime, is fixed upstream: v4.35.0 bundles con-leche 67f0463 (K909, **read**), and `scripts/gmp-version.py` on the v4.35.0 tarball reads GMP 6.3.0 and sticky counts for it (**run**). The kernel, runtime and `lean.h` sources are byte-identical between rc3 and v4.35.0 (**read**), so a toolchain bump closes OB-1 at little cost. Recommendation: close OB-1 and bump.
- Hales's post contests the route Carneiro's thesis takes around the downgraded lemmas (K053). It is held as secondary in TB-LOGIC; its rights are unstated, so it is cited, not landed.
