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
    residual: "The densest bug site: #14576, #14582, #14616, #14607, #14615. Nested occurrences are compiled to auxiliary types and restored, and both bugs here lived in that translation. ind-models checks this layer independently by constructing models.",
    receipts: ["K001", "K002", "K062", "K063", "K022"],
  },
  {
    id: "TB-K-PROP", parent: "TB-KERNEL", status: "redundant",
    title: "Propositions, sorts, universe normalization",
    claim: "is_prop decides propositionhood up to universe normalization and only on sorts.",
    residual: "#14613 and #14807 both broke proof irrelevance by misjudging what is a Prop. #14807 is the one hunt bug nanoda also accepted.",
    receipts: ["K057", "K058", "K016", "K017"],
  },
  {
    id: "TB-K-DEFEQ", parent: "TB-KERNEL", status: "redundant",
    title: "Definitional equality, reduction, caches",
    claim: "is_def_eq and whnf agree with the typing judgment, and their caches do not change answers.",
    residual: "Two exploits went through caches: #14806 (order-dependent success cache) and CVE-2026-72711 (inference cache answering before a context check). Caches are a recurring trust surface.",
    receipts: ["K059", "K027", "K047"],
  },
  {
    id: "TB-K-ENV", parent: "TB-KERNEL", status: "redundant",
    title: "Declaration paths: definitions, theorems, opaques, axioms",
    claim: "Every add_* path in environment.cpp performs the same closure and type checks.",
    residual: "CVE-2026-72711: add_opaque lacked the closure check the other paths had; the exploit left #print axioms clean.",
    receipts: ["K046", "K048", "K049", "K061"],
  },
  {
    id: "TB-K-NAT", parent: "TB-KERNEL", status: "receipted",
    title: "Nat and String literal extensions",
    claim: "Kernel arithmetic on literals agrees with the unary definitions.",
    residual: "Computed by GMP, outside the type theory. Numerals are now bounded (#14849) to stay where GMP is well exercised; the FRO cannot rule out other GMP 6.3.0 exploits. A verified arithmetic package is planned, not shipped.",
    receipts: ["K060", "K030", "K019"],
  },
  {
    id: "TB-RUNTIME", parent: "TB-ROOT", status: "open",
    title: "Runtime: reference counting, memory, GMP",
    claim: "The runtime the kernel runs on does not corrupt the kernel's state.",
    residual: "Two proofs of False went through the runtime: reference-count overflow (#14838) and GMP 6.1.2 (#14833). Both fixes are present at the pin (sticky counts; the build requires GMP 6.3.0 unless FORCE_GMP is set). Open: the installed binary does not expose its GMP version, so the build requirement is receipted but the binary is not checked. Checkers outside the Lean runtime (nanoda) catch this class.",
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
    residual: "lean4checker trusts the .olean structure. comparator exports outside the sandbox and validates the format. Two hunt exploits (#14607, #14609) were caught at export.",
    receipts: ["K038", "K039", "K031", "K033"],
  },
  {
    id: "TB-INDEP", parent: "TB-ROOT", status: "redundant",
    title: "Independent checkers: no bug shared by all",
    claim: "No ill-typed declaration is accepted by every checker in use.",
    residual: "The gold standard's own residual. Correlation is real: lean4lean ported the reference kernel's inductive handling and shared #14576; the #14576 exploit was built to also pass an old nanoda; nanoda accepted #14807. In the current arena round the official kernel, nanoda, ind-models and lean4lean each reject all 71 invalid tests. The arena measures the tests it has, so this bounds known bug classes only.",
    receipts: ["K042", "K005", "K006", "K016", "K017", "K067", "K068", "K069", "K070", "K071", "K072", "K073", "K074", "K075"],
  },
  {
    id: "TB-COMPARATOR", parent: "TB-ROOT", status: "assumed",
    title: "Comparator plumbing and sandbox",
    claim: "comparator builds in a secure sandbox and its export, replay and statement match are correct.",
    residual: "Named by the manual as remaining assumptions of the gold standard. Not audited here.",
    receipts: ["K040", "K041", "K010"],
  },
  {
    id: "TB-VERIFIED", parent: "TB-ROOT", status: "open",
    title: "A verified kernel",
    claim: "A kernel proved correct against a formal specification of Lean's type theory.",
    residual: "lean4lean defines the typing judgment and verifies representative functions; the remainder is future work, and its consistency proof did not cover inductive types as of August 2026. When it lands, TB-KERNEL can move from redundant to proved for the parts covered, still on top of TB-RUNTIME.",
    receipts: ["K055", "K007", "K023"],
  },
  {
    id: "TB-PIPELINE", parent: "TB-ROOT", status: "open",
    title: "This repository's checking pipeline",
    claim: "Every theorem published here passes the gold standard: comparator against a trusted challenge file, with external checkers, plus lake check --paranoid and the axiom audit.",
    residual: "Smoke-tested, not yet in CI (reports/2026-10-01-pipeline-smoke.md). lake check --paranoid and lake comparator --paranoid ran six kernels (Lean paranoid, lean4lean, nanoda, con-leche, con-ron, default) and accepted a correct proof; lake check rejected a sorry and comparator rejected a changed statement. Both need bubblewrap. Open until CI runs them on every push.",
    receipts: ["K020", "K021", "K039"],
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
