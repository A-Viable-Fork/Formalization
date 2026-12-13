// Role: receipts for the trusted-base map. Each binds a quote at UTF-16 offsets in a hashed landed source.
// Contract: exports RECEIPTS. Written by scripts/receipt.mjs; checked by scripts/check.mjs.
"use strict";

const RECEIPTS = [
  {
    "id": "K001",
    "source": "demoura-2026-08-01-postmortem-14576",
    "file": "trusted-base/sources/demoura-2026-08-01-postmortem-14576/excerpt.txt",
    "sha256": "437395f69e16229cb9d8d080d7089a98f6ed754fe801f68a5bd8408b8ab491d7",
    "start": 220,
    "end": 321,
    "quote": "It is not a valid proof because it exploits a bug in the kernel's handling of nested inductive types.",
    "note": "#14576 surfaced as an AI-assisted sorry-free 'disproof' of Collatz."
  },
  {
    "id": "K002",
    "source": "demoura-2026-08-01-postmortem-14576",
    "file": "trusted-base/sources/demoura-2026-08-01-postmortem-14576/excerpt.txt",
    "sha256": "437395f69e16229cb9d8d080d7089a98f6ed754fe801f68a5bd8408b8ab491d7",
    "start": 745,
    "end": 823,
    "quote": "they disappear from the generated auxiliary type and thus escape type checking",
    "note": "Mechanism of #14576: phantom parameters of a nested occurrence escape checking."
  },
  {
    "id": "K003",
    "source": "demoura-2026-08-01-postmortem-14576",
    "file": "trusted-base/sources/demoura-2026-08-01-postmortem-14576/excerpt.txt",
    "sha256": "437395f69e16229cb9d8d080d7089a98f6ed754fe801f68a5bd8408b8ab491d7",
    "start": 922,
    "end": 1033,
    "quote": "The bug is only reachable through metaprogramming, by sending the inductive declaration to the kernel directly.",
    "note": "Reachability: the frontend would have caught it."
  },
  {
    "id": "K004",
    "source": "demoura-2026-08-01-postmortem-14576",
    "file": "trusted-base/sources/demoura-2026-08-01-postmortem-14576/excerpt.txt",
    "sha256": "437395f69e16229cb9d8d080d7089a98f6ed754fe801f68a5bd8408b8ab491d7",
    "start": 1100,
    "end": 1164,
    "quote": "This is an implementation bug, not a hole in Lean's meta-theory.",
    "note": "FRO classification of #14576."
  },
  {
    "id": "K005",
    "source": "demoura-2026-08-01-postmortem-14576",
    "file": "trusted-base/sources/demoura-2026-08-01-postmortem-14576/excerpt.txt",
    "sha256": "437395f69e16229cb9d8d080d7089a98f6ed754fe801f68a5bd8408b8ab491d7",
    "start": 1613,
    "end": 1777,
    "quote": "checking with an independent kernel still works, since it required two distinct bugs in two implementations, but users who rely on it need current versions of both.",
    "note": "The exploit needed a kernel bug and an unrelated, already-fixed nanoda bug."
  },
  {
    "id": "K006",
    "source": "demoura-2026-08-01-postmortem-14576",
    "file": "trusted-base/sources/demoura-2026-08-01-postmortem-14576/excerpt.txt",
    "sha256": "437395f69e16229cb9d8d080d7089a98f6ed754fe801f68a5bd8408b8ab491d7",
    "start": 1778,
    "end": 1894,
    "quote": "lean4lean is affected by the kernel bug, since its handling of inductives is a port of the reference implementation.",
    "note": "Correlated failure: a port shares the reference kernel's bugs."
  },
  {
    "id": "K007",
    "source": "demoura-2026-08-01-postmortem-14576",
    "file": "trusted-base/sources/demoura-2026-08-01-postmortem-14576/excerpt.txt",
    "sha256": "437395f69e16229cb9d8d080d7089a98f6ed754fe801f68a5bd8408b8ab491d7",
    "start": 2059,
    "end": 2118,
    "quote": "the proof of consistency does not cover inductive types yet",
    "note": "lean4lean verification status as of 2026-08-01."
  },
  {
    "id": "K008",
    "source": "demoura-2026-08-01-postmortem-14576",
    "file": "trusted-base/sources/demoura-2026-08-01-postmortem-14576/excerpt.txt",
    "sha256": "437395f69e16229cb9d8d080d7089a98f6ed754fe801f68a5bd8408b8ab491d7",
    "start": 2463,
    "end": 2581,
    "quote": "The elaborator is untrusted by design. Soundness cannot depend on an untrusted component refusing to build a bad term.",
    "note": "Design principle: only the kernel is trusted."
  },
  {
    "id": "K009",
    "source": "demoura-2026-08-01-postmortem-14576",
    "file": "trusted-base/sources/demoura-2026-08-01-postmortem-14576/excerpt.txt",
    "sha256": "437395f69e16229cb9d8d080d7089a98f6ed754fe801f68a5bd8408b8ab491d7",
    "start": 3030,
    "end": 3149,
    "quote": "A follow-up PR (#14582) makes the kernel check that the parameters of a nested occurrence actually behave as parameters",
    "note": "Structural fix following #14577."
  },
  {
    "id": "K010",
    "source": "demoura-2026-08-01-postmortem-14576",
    "file": "trusted-base/sources/demoura-2026-08-01-postmortem-14576/excerpt.txt",
    "sha256": "437395f69e16229cb9d8d080d7089a98f6ed754fe801f68a5bd8408b8ab491d7",
    "start": 3588,
    "end": 3630,
    "quote": "comparator.live now runs nanoda by default",
    "note": "Comparator's default second checker."
  },
  {
    "id": "K011",
    "source": "demoura-2026-08-24-postmortem-bug-hunt",
    "file": "trusted-base/sources/demoura-2026-08-24-postmortem-bug-hunt/excerpt.txt",
    "sha256": "cae79a7217bea785fba1e8f94a5e675733dd7a33958be7c1273145a6bd264866",
    "start": 220,
    "end": 341,
    "quote": "lake build does not protect users from adversarial proofs that try, for example, to corrupt memory using Lean extensions.",
    "note": "lake build is not an adversarial check."
  },
  {
    "id": "K012",
    "source": "demoura-2026-08-24-postmortem-bug-hunt",
    "file": "trusted-base/sources/demoura-2026-08-24-postmortem-bug-hunt/excerpt.txt",
    "sha256": "cae79a7217bea785fba1e8f94a5e675733dd7a33958be7c1273145a6bd264866",
    "start": 536,
    "end": 607,
    "quote": "We consider AI-generated proofs a potential source of malicious proofs.",
    "note": "FRO threat model; applies to everything this repository produces."
  },
  {
    "id": "K013",
    "source": "demoura-2026-08-24-postmortem-bug-hunt",
    "file": "trusted-base/sources/demoura-2026-08-24-postmortem-bug-hunt/excerpt.txt",
    "sha256": "cae79a7217bea785fba1e8f94a5e675733dd7a33958be7c1273145a6bd264866",
    "start": 1261,
    "end": 1387,
    "quote": "it found a way to overflow the reference counter of a Lean object used by the kernel, corrupt the memory, and then prove False",
    "note": "Runtime exploit 1 (fixed by #14838)."
  },
  {
    "id": "K014",
    "source": "demoura-2026-08-24-postmortem-bug-hunt",
    "file": "trusted-base/sources/demoura-2026-08-24-postmortem-bug-hunt/excerpt.txt",
    "sha256": "cae79a7217bea785fba1e8f94a5e675733dd7a33958be7c1273145a6bd264866",
    "start": 1417,
    "end": 1533,
    "quote": "the official Lean distribution for Linux was not using the latest GMP v6.3.0, but v6.1.2, which contains a known bug",
    "note": "Runtime exploit 2 (fixed by #14833)."
  },
  {
    "id": "K015",
    "source": "demoura-2026-08-24-postmortem-bug-hunt",
    "file": "trusted-base/sources/demoura-2026-08-24-postmortem-bug-hunt/excerpt.txt",
    "sha256": "cae79a7217bea785fba1e8f94a5e675733dd7a33958be7c1273145a6bd264866",
    "start": 1587,
    "end": 1689,
    "quote": "On August 21, we released Lean v4.33.1 with bug fixes for all issues found during the kernel bug hunt.",
    "note": "Fix version for the hunt."
  },
  {
    "id": "K016",
    "source": "demoura-2026-08-24-postmortem-bug-hunt",
    "file": "trusted-base/sources/demoura-2026-08-24-postmortem-bug-hunt/excerpt.txt",
    "sha256": "cae79a7217bea785fba1e8f94a5e675733dd7a33958be7c1273145a6bd264866",
    "start": 2515,
    "end": 2653,
    "quote": "These two PRs fix the implementation of the function that decides whether a type is a proposition. The bogus proof was accepted by nanoda.",
    "note": "#14807/#14843: the one hunt bug nanoda also accepted."
  },
  {
    "id": "K017",
    "source": "demoura-2026-08-24-postmortem-bug-hunt",
    "file": "trusted-base/sources/demoura-2026-08-24-postmortem-bug-hunt/excerpt.txt",
    "sha256": "cae79a7217bea785fba1e8f94a5e675733dd7a33958be7c1273145a6bd264866",
    "start": 2654,
    "end": 2824,
    "quote": "lean4lean mirrors the implementation of the main kernel, but it does not have this bug, since its isProp already used ensureSortCore. ind-models rejected the bogus proof.",
    "note": "Which checkers caught #14807."
  },
  {
    "id": "K018",
    "source": "demoura-2026-08-24-postmortem-bug-hunt",
    "file": "trusted-base/sources/demoura-2026-08-24-postmortem-bug-hunt/excerpt.txt",
    "sha256": "cae79a7217bea785fba1e8f94a5e675733dd7a33958be7c1273145a6bd264866",
    "start": 3033,
    "end": 3136,
    "quote": "Both bogus proofs are rejected by nanoda, and any other external checker not based on the Lean runtime.",
    "note": "Runtime bugs are caught by checkers outside the Lean runtime."
  },
  {
    "id": "K019",
    "source": "demoura-2026-08-24-postmortem-bug-hunt",
    "file": "trusted-base/sources/demoura-2026-08-24-postmortem-bug-hunt/excerpt.txt",
    "sha256": "cae79a7217bea785fba1e8f94a5e675733dd7a33958be7c1273145a6bd264866",
    "start": 4956,
    "end": 5052,
    "quote": "We could not rule out the possibility that there are other, similar exploits based on GMP 6.3.0.",
    "note": "Residual risk in arbitrary-precision arithmetic."
  },
  {
    "id": "K020",
    "source": "demoura-2026-08-24-postmortem-bug-hunt",
    "file": "trusted-base/sources/demoura-2026-08-24-postmortem-bug-hunt/excerpt.txt",
    "sha256": "cae79a7217bea785fba1e8f94a5e675733dd7a33958be7c1273145a6bd264866",
    "start": 5367,
    "end": 5503,
    "quote": "Starting with Lean v4.35.0, we will include the command lake check. This command will export and recheck the project using lean4checker.",
    "note": "lake check from v4.35.0."
  },
  {
    "id": "K021",
    "source": "demoura-2026-08-24-postmortem-bug-hunt",
    "file": "trusted-base/sources/demoura-2026-08-24-postmortem-bug-hunt/excerpt.txt",
    "sha256": "cae79a7217bea785fba1e8f94a5e675733dd7a33958be7c1273145a6bd264866",
    "start": 5781,
    "end": 5891,
    "quote": "The command lake check --paranoid will export and recheck the project using all kernels distributed with Lean.",
    "note": "Paranoid mode."
  },
  {
    "id": "K022",
    "source": "demoura-2026-08-24-postmortem-bug-hunt",
    "file": "trusted-base/sources/demoura-2026-08-24-postmortem-bug-hunt/excerpt.txt",
    "sha256": "cae79a7217bea785fba1e8f94a5e675733dd7a33958be7c1273145a6bd264866",
    "start": 6340,
    "end": 6425,
    "quote": "The soundness bugs in this area were implementation mistakes, not gaps in the theory.",
    "note": "ind-models derives inductives from first principles."
  },
  {
    "id": "K023",
    "source": "demoura-2026-08-24-postmortem-bug-hunt",
    "file": "trusted-base/sources/demoura-2026-08-24-postmortem-bug-hunt/excerpt.txt",
    "sha256": "cae79a7217bea785fba1e8f94a5e675733dd7a33958be7c1273145a6bd264866",
    "start": 6874,
    "end": 6954,
    "quote": "verified kernels implemented in Lean are not immune to bugs in the Lean runtime.",
    "note": "A verified kernel still runs on the runtime."
  },
  {
    "id": "K024",
    "source": "demoura-2026-08-24-postmortem-bug-hunt",
    "file": "trusted-base/sources/demoura-2026-08-24-postmortem-bug-hunt/excerpt.txt",
    "sha256": "cae79a7217bea785fba1e8f94a5e675733dd7a33958be7c1273145a6bd264866",
    "start": 1056,
    "end": 1125,
    "quote": "None of the groups using publicly available models reported any bugs.",
    "note": "Hunt coverage note."
  },
  {
    "id": "K025",
    "source": "demoura-2026-08-24-postmortem-bug-hunt",
    "file": "trusted-base/sources/demoura-2026-08-24-postmortem-bug-hunt/excerpt.txt",
    "sha256": "cae79a7217bea785fba1e8f94a5e675733dd7a33958be7c1273145a6bd264866",
    "start": 2038,
    "end": 2157,
    "quote": "#14613: fix: recognize sorts as Prop up to universe normalization. Both nanoda and ind-models rejected the bogus proof.",
    "note": "Ledger: #14613."
  },
  {
    "id": "K026",
    "source": "demoura-2026-08-24-postmortem-bug-hunt",
    "file": "trusted-base/sources/demoura-2026-08-24-postmortem-bug-hunt/excerpt.txt",
    "sha256": "cae79a7217bea785fba1e8f94a5e675733dd7a33958be7c1273145a6bd264866",
    "start": 2160,
    "end": 2289,
    "quote": "#14616 fix: reject declarations naming the kernel's _nested auxiliary types. Both nanoda and ind-models rejected the bogus proof.",
    "note": "Ledger: #14616."
  },
  {
    "id": "K027",
    "source": "demoura-2026-08-24-postmortem-bug-hunt",
    "file": "trusted-base/sources/demoura-2026-08-24-postmortem-bug-hunt/excerpt.txt",
    "sha256": "cae79a7217bea785fba1e8f94a5e675733dd7a33958be7c1273145a6bd264866",
    "start": 2292,
    "end": 2406,
    "quote": "#14806 fix: make kernel is_def_eq caching order-independent. Both nanoda and ind-models rejected the bogus proofs.",
    "note": "Ledger: #14806."
  },
  {
    "id": "K028",
    "source": "demoura-2026-08-24-postmortem-bug-hunt",
    "file": "trusted-base/sources/demoura-2026-08-24-postmortem-bug-hunt/excerpt.txt",
    "sha256": "cae79a7217bea785fba1e8f94a5e675733dd7a33958be7c1273145a6bd264866",
    "start": 3139,
    "end": 3203,
    "quote": "#14838 fix: freeze objects when their reference count overflows.",
    "note": "Ledger: #14838 (runtime)."
  },
  {
    "id": "K029",
    "source": "demoura-2026-08-24-postmortem-bug-hunt",
    "file": "trusted-base/sources/demoura-2026-08-24-postmortem-bug-hunt/excerpt.txt",
    "sha256": "cae79a7217bea785fba1e8f94a5e675733dd7a33958be7c1273145a6bd264866",
    "start": 3477,
    "end": 3507,
    "quote": "#14833 fix: require GMP 6.3.0.",
    "note": "Ledger: #14833 (runtime, build)."
  },
  {
    "id": "K030",
    "source": "demoura-2026-08-24-postmortem-bug-hunt",
    "file": "trusted-base/sources/demoura-2026-08-24-postmortem-bug-hunt/excerpt.txt",
    "sha256": "cae79a7217bea785fba1e8f94a5e675733dd7a33958be7c1273145a6bd264866",
    "start": 4441,
    "end": 4507,
    "quote": "#14849 fix: bound the size of Nat numerals computed by the kernel.",
    "note": "Ledger: #14849 (hardening)."
  },
  {
    "id": "K031",
    "source": "demoura-2026-08-24-postmortem-bug-hunt",
    "file": "trusted-base/sources/demoura-2026-08-24-postmortem-bug-hunt/excerpt.txt",
    "sha256": "cae79a7217bea785fba1e8f94a5e675733dd7a33958be7c1273145a6bd264866",
    "start": 3902,
    "end": 4028,
    "quote": "#14607 fix: missing check_no_metavar_no_fvar checks at inductive.cpp. This one was caught when we tried to export the exploit.",
    "note": "Ledger: #14607 (caught by export)."
  },
  {
    "id": "K032",
    "source": "demoura-2026-08-24-postmortem-bug-hunt",
    "file": "trusted-base/sources/demoura-2026-08-24-postmortem-bug-hunt/excerpt.txt",
    "sha256": "cae79a7217bea785fba1e8f94a5e675733dd7a33958be7c1273145a6bd264866",
    "start": 4031,
    "end": 4131,
    "quote": "#14608 fix: check universe parameters in mutual definitions. This is a bug, but not a soundness bug.",
    "note": "Ledger: #14608."
  },
  {
    "id": "K033",
    "source": "demoura-2026-08-24-postmortem-bug-hunt",
    "file": "trusted-base/sources/demoura-2026-08-24-postmortem-bug-hunt/excerpt.txt",
    "sha256": "cae79a7217bea785fba1e8f94a5e675733dd7a33958be7c1273145a6bd264866",
    "start": 4134,
    "end": 4261,
    "quote": "#14609 fix: mark exported stubs of partial definitions as unsafe. This one was also caught when we tried to export the exploit.",
    "note": "Ledger: #14609 (caught by export)."
  },
  {
    "id": "K034",
    "source": "demoura-2026-08-24-postmortem-bug-hunt",
    "file": "trusted-base/sources/demoura-2026-08-24-postmortem-bug-hunt/excerpt.txt",
    "sha256": "cae79a7217bea785fba1e8f94a5e675733dd7a33958be7c1273145a6bd264866",
    "start": 4264,
    "end": 4373,
    "quote": "#14615 fix: decide inductive predicates up to universe normalization. This is a bug, but not a soundness bug.",
    "note": "Ledger: #14615 (completeness)."
  },
  {
    "id": "K035",
    "source": "lean-reference-validating-proofs-4.35.0-rc3",
    "file": "trusted-base/sources/lean-reference-validating-proofs-4.35.0-rc3/excerpt.txt",
    "sha256": "46855526e9d7236fec5d92486136e978023e35f5f389f5a884421e61df2be2be",
    "start": 220,
    "end": 279,
    "quote": "This includes un-reviewed AI-generated proofs and programs.",
    "note": "AI-generated proofs fall under 'malicious' in the manual's threat model."
  },
  {
    "id": "K036",
    "source": "lean-reference-validating-proofs-4.35.0-rc3",
    "file": "trusted-base/sources/lean-reference-validating-proofs-4.35.0-rc3/excerpt.txt",
    "sha256": "46855526e9d7236fec5d92486136e978023e35f5f389f5a884421e61df2be2be",
    "start": 729,
    "end": 818,
    "quote": "check that it reports only the built-in axioms propext, Classical.choice, and Quot.sound.",
    "note": "Axiom audit standard."
  },
  {
    "id": "K037",
    "source": "lean-reference-validating-proofs-4.35.0-rc3",
    "file": "trusted-base/sources/lean-reference-validating-proofs-4.35.0-rc3/excerpt.txt",
    "sha256": "46855526e9d7236fec5d92486136e978023e35f5f389f5a884421e61df2be2be",
    "start": 1112,
    "end": 1195,
    "quote": "If axioms with _native in their names are reported, then native evaluation is used.",
    "note": "Native computation is visible in #print axioms."
  },
  {
    "id": "K038",
    "source": "lean-reference-validating-proofs-4.35.0-rc3",
    "file": "trusted-base/sources/lean-reference-validating-proofs-4.35.0-rc3/excerpt.txt",
    "sha256": "46855526e9d7236fec5d92486136e978023e35f5f389f5a884421e61df2be2be",
    "start": 1646,
    "end": 1703,
    "quote": "It trusts that the .olean files are structurally correct.",
    "note": "lean4checker's residual trust."
  },
  {
    "id": "K039",
    "source": "lean-reference-validating-proofs-4.35.0-rc3",
    "file": "trusted-base/sources/lean-reference-validating-proofs-4.35.0-rc3/excerpt.txt",
    "sha256": "46855526e9d7236fec5d92486136e978023e35f5f389f5a884421e61df2be2be",
    "start": 2154,
    "end": 2422,
    "quote": "Outside the sandbox and out of the reach of possibly malicious code, it validates the exported format, replays the proofs using both Lean's kernel and/or an external checker and also ensures that the proved theorem statements match those in the trusted challenge file.",
    "note": "What comparator does."
  },
  {
    "id": "K040",
    "source": "lean-reference-validating-proofs-4.35.0-rc3",
    "file": "trusted-base/sources/lean-reference-validating-proofs-4.35.0-rc3/excerpt.txt",
    "sha256": "46855526e9d7236fec5d92486136e978023e35f5f389f5a884421e61df2be2be",
    "start": 2874,
    "end": 2930,
    "quote": "The plumbing provided by the comparator tool is correct.",
    "note": "Gold standard residual 2."
  },
  {
    "id": "K041",
    "source": "lean-reference-validating-proofs-4.35.0-rc3",
    "file": "trusted-base/sources/lean-reference-validating-proofs-4.35.0-rc3/excerpt.txt",
    "sha256": "46855526e9d7236fec5d92486136e978023e35f5f389f5a884421e61df2be2be",
    "start": 2933,
    "end": 2974,
    "quote": "The sandbox used by comparator is secure.",
    "note": "Gold standard residual 3."
  },
  {
    "id": "K042",
    "source": "lean-reference-validating-proofs-4.35.0-rc3",
    "file": "trusted-base/sources/lean-reference-validating-proofs-4.35.0-rc3/excerpt.txt",
    "sha256": "46855526e9d7236fec5d92486136e978023e35f5f389f5a884421e61df2be2be",
    "start": 2977,
    "end": 3058,
    "quote": "There is no implementation bug affecting all of the used checkers simultaneously.",
    "note": "Gold standard residual 4: the independence assumption."
  },
  {
    "id": "K043",
    "source": "lean-reference-validating-proofs-4.35.0-rc3",
    "file": "trusted-base/sources/lean-reference-validating-proofs-4.35.0-rc3/excerpt.txt",
    "sha256": "46855526e9d7236fec5d92486136e978023e35f5f389f5a884421e61df2be2be",
    "start": 3061,
    "end": 3158,
    "quote": "No human error or misleading presentation of the theorem statement in the trusted challenge file.",
    "note": "Gold standard residual 5: statement fidelity."
  },
  {
    "id": "K044",
    "source": "lean-reference-validating-proofs-4.35.0-rc3",
    "file": "trusted-base/sources/lean-reference-validating-proofs-4.35.0-rc3/excerpt.txt",
    "sha256": "46855526e9d7236fec5d92486136e978023e35f5f389f5a884421e61df2be2be",
    "start": 3607,
    "end": 3726,
    "quote": "External checkers (lean4checker, comparator) cannot check such proofs, as they do not have access to the Lean compiler.",
    "note": "Native computation is outside external checking."
  },
  {
    "id": "K045",
    "source": "lean-reference-validating-proofs-4.35.0-rc3",
    "file": "trusted-base/sources/lean-reference-validating-proofs-4.35.0-rc3/excerpt.txt",
    "sha256": "46855526e9d7236fec5d92486136e978023e35f5f389f5a884421e61df2be2be",
    "start": 3965,
    "end": 4038,
    "quote": "The Lean.trustCompiler machinery was removed from Lean in version 4.35.0.",
    "note": "Native computation now introduces per-computation axioms."
  },
  {
    "id": "K046",
    "source": "vulncheck-cve-2026-72711",
    "file": "trusted-base/sources/vulncheck-cve-2026-72711/excerpt.txt",
    "sha256": "429a08c9a2f5fcab2e242991ca730470a124032b8d7a5934542c71a9b13a30eb",
    "start": 220,
    "end": 329,
    "quote": "environment::add_opaque omits the check_no_metavar_no_fvar call that the definition and theorem paths perform",
    "note": "Root cause."
  },
  {
    "id": "K047",
    "source": "vulncheck-cve-2026-72711",
    "file": "trusted-base/sources/vulncheck-cve-2026-72711/excerpt.txt",
    "sha256": "429a08c9a2f5fcab2e242991ca730470a124032b8d7a5934542c71a9b13a30eb",
    "start": 755,
    "end": 845,
    "quote": "The cache lookup answers before the branch that would test membership of the local context",
    "note": "Mechanism: inference cache answers first."
  },
  {
    "id": "K048",
    "source": "vulncheck-cve-2026-72711",
    "file": "trusted-base/sources/vulncheck-cve-2026-72711/excerpt.txt",
    "sha256": "429a08c9a2f5fcab2e242991ca730470a124032b8d7a5934542c71a9b13a30eb",
    "start": 965,
    "end": 1199,
    "quote": "The declaration is accepted through the ordinary checked path at maximum kernel checking, without sorry, unsafeCast, debug.skipKernelTC, addDeclWithoutChecking, foreign code or a modified .olean file, and the result carries no axioms.",
    "note": "#print axioms is clean on this exploit."
  },
  {
    "id": "K049",
    "source": "vulncheck-cve-2026-72711",
    "file": "trusted-base/sources/vulncheck-cve-2026-72711/excerpt.txt",
    "sha256": "429a08c9a2f5fcab2e242991ca730470a124032b8d7a5934542c71a9b13a30eb",
    "start": 1200,
    "end": 1252,
    "quote": "Fixed in 4.32.2 by adding the missing closure check.",
    "note": "Fix version."
  },
  {
    "id": "K050",
    "source": "carneiro-lean4lean-2403.14064",
    "file": "trusted-base/sources/carneiro-lean4lean-2403.14064/excerpt.txt",
    "sha256": "a79b47f415a3b092f6b95d5eb26a1e824e54d908386dc25055d4b5b4108dcebf",
    "start": 220,
    "end": 359,
    "quote": "showed the consistency\nof Lean with respect to ZFC with𝑛 inaccessible cardinals for\nall𝑛<𝜔, so the soundness story seemed fairly strong.",
    "note": "Carneiro's thesis: consistency relative to ZFC plus inaccessibles."
  },
  {
    "id": "K051",
    "source": "carneiro-lean4lean-2403.14064",
    "file": "trusted-base/sources/carneiro-lean4lean-2403.14064/excerpt.txt",
    "sha256": "a79b47f415a3b092f6b95d5eb26a1e824e54d908386dc25055d4b5b4108dcebf",
    "start": 808,
    "end": 965,
    "quote": "nested inductive types and𝜂 for structures significantly im-\npact the theory, and as a result the soundness proof from [6]\nis no longer directly applicable.",
    "note": "Lean 4 features outside the thesis proof."
  },
  {
    "id": "K052",
    "source": "carneiro-lean4lean-2403.14064",
    "file": "trusted-base/sources/carneiro-lean4lean-2403.14064/excerpt.txt",
    "sha256": "a79b47f415a3b092f6b95d5eb26a1e824e54d908386dc25055d4b5b4108dcebf",
    "start": 2467,
    "end": 2587,
    "quote": "the proof has an error in one of the technical lemmas,\nand it remains to be seen if it is possible to salvage the proof.",
    "note": "Unique typing and definitional inversion downgraded to conjectures."
  },
  {
    "id": "K053",
    "source": "carneiro-lean4lean-2403.14064",
    "file": "trusted-base/sources/carneiro-lean4lean-2403.14064/excerpt.txt",
    "sha256": "a79b47f415a3b092f6b95d5eb26a1e824e54d908386dc25055d4b5b4108dcebf",
    "start": 3037,
    "end": 3160,
    "quote": "The proof\nof soundness is not impacted because there are alternative\nroutes to construct the model that avoid unique typing",
    "note": "Consistency survives the error."
  },
  {
    "id": "K054",
    "source": "carneiro-lean4lean-2403.14064",
    "file": "trusted-base/sources/carneiro-lean4lean-2403.14064/excerpt.txt",
    "sha256": "a79b47f415a3b092f6b95d5eb26a1e824e54d908386dc25055d4b5b4108dcebf",
    "start": 1968,
    "end": 1997,
    "quote": "Conjecture 2.7( IsDefEq.uniq)",
    "note": "Unique typing, open."
  },
  {
    "id": "K055",
    "source": "carneiro-lean4lean-2403.14064",
    "file": "trusted-base/sources/carneiro-lean4lean-2403.14064/excerpt.txt",
    "sha256": "a79b47f415a3b092f6b95d5eb26a1e824e54d908386dc25055d4b5b4108dcebf",
    "start": 1414,
    "end": 1519,
    "quote": "verification of some representative functions\nfrom the typechecker. The remainder is left as future work.",
    "note": "Scope of the verification."
  },
  {
    "id": "K056",
    "source": "carneiro-lean4lean-2403.14064",
    "file": "trusted-base/sources/carneiro-lean4lean-2403.14064/excerpt.txt",
    "sha256": "a79b47f415a3b092f6b95d5eb26a1e824e54d908386dc25055d4b5b4108dcebf",
    "start": 3609,
    "end": 3735,
    "quote": "we plan to formalize more of [6], including\nin particular the proof of relative consistency given a large\ncardinal assumption.",
    "note": "Relative consistency not yet formalized."
  },
  {
    "id": "K057",
    "source": "lean4-470d5ce-type_checker",
    "file": "trusted-base/sources/lean4-470d5ce-type_checker/excerpt.txt",
    "sha256": "4f9d9c5d5f4e420ae0082014221bdbebffd44d95f1a2ec7cf91ef216c7147085",
    "start": 748,
    "end": 833,
    "quote": "bool type_checker::is_prop(expr const & e) {\n    expr s = ensure_sort(infer_type(e));",
    "note": "#14807 present: is_prop requires a sort."
  },
  {
    "id": "K058",
    "source": "lean4-470d5ce-type_checker",
    "file": "trusted-base/sources/lean4-470d5ce-type_checker/excerpt.txt",
    "sha256": "4f9d9c5d5f4e420ae0082014221bdbebffd44d95f1a2ec7cf91ef216c7147085",
    "start": 1122,
    "end": 1163,
    "quote": "return normalizes_to_zero(sort_level(s));",
    "note": "#14613 present: Prop up to universe normalization."
  },
  {
    "id": "K059",
    "source": "lean4-470d5ce-type_checker",
    "file": "trusted-base/sources/lean4-470d5ce-type_checker/excerpt.txt",
    "sha256": "4f9d9c5d5f4e420ae0082014221bdbebffd44d95f1a2ec7cf91ef216c7147085",
    "start": 1612,
    "end": 1809,
    "quote": "void type_checker::cache_success(expr const & t, expr const & s) {\n    if (hash(t) <= hash(s))\n        m_st->m_success.insert(mk_pair(t, s));\n    else\n        m_st->m_success.insert(mk_pair(s, t));",
    "note": "#14806 present: success cache keyed in a canonical order."
  },
  {
    "id": "K060",
    "source": "lean4-470d5ce-type_checker",
    "file": "trusted-base/sources/lean4-470d5ce-type_checker/excerpt.txt",
    "sha256": "4f9d9c5d5f4e420ae0082014221bdbebffd44d95f1a2ec7cf91ef216c7147085",
    "start": 220,
    "end": 299,
    "quote": "Upper bound (in bytes) on the numerals the kernel computes while reducing `Nat`",
    "note": "#14849 present: bounded Nat numerals."
  },
  {
    "id": "K061",
    "source": "lean4-470d5ce-environment",
    "file": "trusted-base/sources/lean4-470d5ce-environment/excerpt.txt",
    "sha256": "bec4204cdf5b201b2dcafed83287eb374f640905576e91cb2332acb3359bedc8",
    "start": 220,
    "end": 588,
    "quote": "environment environment::add_opaque(declaration const & d, bool check) const {\n    scoped_diagnostics diag(*this, check);\n    opaque_val const & v = d.to_opaque_val();\n    if (check) {\n        type_checker checker(*this, diag.get());\n        check_constant_val(*this, v.to_constant_val(), checker);\n        check_no_metavar_no_fvar(*this, v.get_name(), v.get_value());",
    "note": "CVE-2026-72711 fix present: add_opaque checks closure."
  },
  {
    "id": "K062",
    "source": "lean4-470d5ce-inductive",
    "file": "trusted-base/sources/lean4-470d5ce-inductive/excerpt.txt",
    "sha256": "a72f7c8f452b397e37102e9da53a3088c6d0781cf4d7a79c1ee16abf37ffc5ac",
    "start": 220,
    "end": 382,
    "quote": "the parametric arguments of a nested occurrence are dropped from\n   the auxiliary declaration altogether, so a non-uniform occurrence could escape checking there.",
    "note": "#14582 present: uniform occurrence check, motivated by #14576."
  },
  {
    "id": "K063",
    "source": "lean4-470d5ce-inductive",
    "file": "trusted-base/sources/lean4-470d5ce-inductive/excerpt.txt",
    "sha256": "a72f7c8f452b397e37102e9da53a3088c6d0781cf4d7a79c1ee16abf37ffc5ac",
    "start": 831,
    "end": 921,
    "quote": "static void check_no_nested_aux(environment const & env, name const & n, expr const & e) {",
    "note": "#14616 present: reserved _nested prefix."
  },
  {
    "id": "K064",
    "source": "lean4-470d5ce-lean_h",
    "file": "trusted-base/sources/lean4-470d5ce-lean_h/excerpt.txt",
    "sha256": "4f44861a0042806280eac5977600526f3a14210c03f050d0f0c314718e2babb2",
    "start": 220,
    "end": 321,
    "quote": "Once in the\nsticky range the object is frozen: it is never freed and its count is no longer adjusted.",
    "note": "#14838 present: sticky reference counts."
  },
  {
    "id": "K065",
    "source": "lean4-470d5ce-src-cmake",
    "file": "trusted-base/sources/lean4-470d5ce-src-cmake/excerpt.txt",
    "sha256": "5a9e32f98dd780d84cf1c91fcbdf3a101ea9956a7719c7b4d1910044a85c2fc5",
    "start": 220,
    "end": 304,
    "quote": "# GMP versions before 6.3.0 contain bugs that can make Lean produce unsound results.",
    "note": "#14833 present in the build: GMP 6.3.0 required."
  },
  {
    "id": "K066",
    "source": "lean4-470d5ce-src-cmake",
    "file": "trusted-base/sources/lean4-470d5ce-src-cmake/excerpt.txt",
    "sha256": "5a9e32f98dd780d84cf1c91fcbdf3a101ea9956a7719c7b4d1910044a85c2fc5",
    "start": 388,
    "end": 481,
    "quote": "option(FORCE_GMP \"Build against the available GMP even if older than the required 6.3.0\" OFF)",
    "note": "An opt-out exists; the binary's GMP is not verified here."
  },
  {
    "id": "K067",
    "source": "lean-kernel-arena-2026-10-01",
    "file": "trusted-base/sources/lean-kernel-arena-2026-10-01/summary.txt",
    "sha256": "d578d1055b1c05492d7e51d29b6732e67bd1f6253b22e1d9dd7d314735f868e3",
    "start": 0,
    "end": 112,
    "quote": "Lean Kernel Arena results, revision 66c354d695968cd4e43dea7d75bb5d9cd9760064, generated 2026-10-01 16:39:50 UTC.",
    "note": "Round snapshot: arena revision and time."
  },
  {
    "id": "K068",
    "source": "lean-kernel-arena-2026-10-01",
    "file": "trusted-base/sources/lean-kernel-arena-2026-10-01/summary.txt",
    "sha256": "d578d1055b1c05492d7e51d29b6732e67bd1f6253b22e1d9dd7d314735f868e3",
    "start": 113,
    "end": 159,
    "quote": "Tests: 221 (accept 132, either 18, reject 71).",
    "note": "Suite size."
  },
  {
    "id": "K069",
    "source": "lean-kernel-arena-2026-10-01",
    "file": "trusted-base/sources/lean-kernel-arena-2026-10-01/summary.txt",
    "sha256": "d578d1055b1c05492d7e51d29b6732e67bd1f6253b22e1d9dd7d314735f868e3",
    "start": 3848,
    "end": 4019,
    "quote": "checker official (version v4.34.1, official distribution): invalid 71 rejected / 0 wrongly accepted; valid 132 accepted / 0 wrongly rejected; declined, timeout or error 0.",
    "note": "Official kernel v4.34.1: no wrong answers."
  },
  {
    "id": "K070",
    "source": "lean-kernel-arena-2026-10-01",
    "file": "trusted-base/sources/lean-kernel-arena-2026-10-01/summary.txt",
    "sha256": "d578d1055b1c05492d7e51d29b6732e67bd1f6253b22e1d9dd7d314735f868e3",
    "start": 3663,
    "end": 3847,
    "quote": "checker nanoda (version 4c544ed, https://github.com/ammkrn/nanoda_lib): invalid 71 rejected / 0 wrongly accepted; valid 130 accepted / 0 wrongly rejected; declined, timeout or error 2.",
    "note": "nanoda: no wrong answers; declines 2."
  },
  {
    "id": "K071",
    "source": "lean-kernel-arena-2026-10-01",
    "file": "trusted-base/sources/lean-kernel-arena-2026-10-01/summary.txt",
    "sha256": "d578d1055b1c05492d7e51d29b6732e67bd1f6253b22e1d9dd7d314735f868e3",
    "start": 1350,
    "end": 1550,
    "quote": "checker ind-models (version 86caadd, https://github.com/nomeata/lean-inductive-models): invalid 71 rejected / 0 wrongly accepted; valid 132 accepted / 0 wrongly rejected; declined, timeout or error 0.",
    "note": "ind-models: no wrong answers."
  },
  {
    "id": "K072",
    "source": "lean-kernel-arena-2026-10-01",
    "file": "trusted-base/sources/lean-kernel-arena-2026-10-01/summary.txt",
    "sha256": "d578d1055b1c05492d7e51d29b6732e67bd1f6253b22e1d9dd7d314735f868e3",
    "start": 2115,
    "end": 2310,
    "quote": "checker lean4lean (version arena (bce3448), https://github.com/digama0/lean4lean): invalid 71 rejected / 0 wrongly accepted; valid 132 accepted / 0 wrongly rejected; declined, timeout or error 0.",
    "note": "lean4lean: no wrong answers."
  },
  {
    "id": "K073",
    "source": "lean-kernel-arena-2026-10-01",
    "file": "trusted-base/sources/lean-kernel-arena-2026-10-01/summary.txt",
    "sha256": "d578d1055b1c05492d7e51d29b6732e67bd1f6253b22e1d9dd7d314735f868e3",
    "start": 4206,
    "end": 4379,
    "quote": "checker parse-only (version v4.34.1, official distribution): invalid 6 rejected / 65 wrongly accepted; valid 132 accepted / 0 wrongly rejected; declined, timeout or error 0.",
    "note": "Baseline that checks nothing: the 65 it accepts are the suite's discriminating invalid tests."
  },
  {
    "id": "K074",
    "source": "lean-kernel-arena-2026-10-01",
    "file": "trusted-base/sources/lean-kernel-arena-2026-10-01/summary.txt",
    "sha256": "d578d1055b1c05492d7e51d29b6732e67bd1f6253b22e1d9dd7d314735f868e3",
    "start": 10992,
    "end": 11167,
    "quote": "test bugs/proj-of-stuck-prop (expect reject, exported with Lean 4.34.1; cites #14806, #14807): Proof of `False` by projecting the `Bool` field out of a proposition, exploiting",
    "note": "Regression test for #14806/#14807."
  },
  {
    "id": "K075",
    "source": "lean-kernel-arena-2026-10-01",
    "file": "trusted-base/sources/lean-kernel-arena-2026-10-01/summary.txt",
    "sha256": "d578d1055b1c05492d7e51d29b6732e67bd1f6253b22e1d9dd7d314735f868e3",
    "start": 10364,
    "end": 10527,
    "quote": "test bugs/nested-unused-param (expect reject, exported with Lean 4.34.1; cites none): Checks that the parameters of a nested inductive application are type-checked",
    "note": "Regression test for #14576's class."
  },
  {
    "id": "K076",
    "source": "demoura-2026-08-01-postmortem-14576",
    "file": "trusted-base/sources/demoura-2026-08-01-postmortem-14576/excerpt-2.txt",
    "sha256": "87459cb7e50ffa5c094378cad016e8d4d39c419bbce871d35a99699d4359ec54",
    "start": 220,
    "end": 279,
    "quote": "These bugs are also only reachable through metaprogramming.",
    "note": "The hunt's kernel bugs, like #14576, needed direct kernel submission."
  },
  {
    "id": "K077",
    "source": "lean4-470d5ce-level",
    "file": "trusted-base/sources/lean4-470d5ce-level/excerpt.txt",
    "sha256": "88a764856b95a3b7573740c72a705f9ffe0352140e70d2e1d69e7b59458d808c",
    "start": 220,
    "end": 589,
    "quote": "bool is_not_zero(level const & l) {\n    switch (kind(l)) {\n    case level_kind::Zero: case level_kind::Param: case level_kind::MVar:\n        return false;\n    case level_kind::Succ:\n        return true;\n    case level_kind::Max:\n        return is_not_zero(max_lhs(l)) || is_not_zero(max_rhs(l));\n    case level_kind::IMax:\n        return is_not_zero(imax_rhs(l));\n    }",
    "note": "is_not_zero, mirrored as Formalization.Kernel.Level.isNotZero."
  },
  {
    "id": "K078",
    "source": "lean4-470d5ce-level",
    "file": "trusted-base/sources/lean4-470d5ce-level/excerpt.txt",
    "sha256": "88a764856b95a3b7573740c72a705f9ffe0352140e70d2e1d69e7b59458d808c",
    "start": 635,
    "end": 1114,
    "quote": "bool normalizes_to_zero(level const & l) {\n    switch (kind(l)) {\n    case level_kind::Zero:\n        return true;\n    case level_kind::Param: case level_kind::MVar: case level_kind::Succ:\n        return false;\n    case level_kind::Max:\n        return normalizes_to_zero(max_lhs(l)) && normalizes_to_zero(max_rhs(l));\n    case level_kind::IMax:\n        // `mk_imax` returns its right argument whenever that argument is `zero`.\n        return normalizes_to_zero(imax_rhs(l));\n    }",
    "note": "normalizes_to_zero, mirrored as Formalization.Kernel.Level.normalizesToZero."
  },
  {
    "id": "K079",
    "source": "lean4-470d5ce-Level_lean",
    "file": "trusted-base/sources/lean4-470d5ce-Level_lean/excerpt.txt",
    "sha256": "2813d828c054505d6b70700997e1f7ebd860c2d41e53e74d25a6ce680348537d",
    "start": 220,
    "end": 288,
    "quote": "def Nat.imax (n m : Nat) : Nat :=\n  if m = 0 then 0 else Nat.max n m",
    "note": "Semantics of imax used by the Lean model."
  },
  {
    "id": "K080",
    "source": "lean4-470d5ce-type_checker",
    "file": "trusted-base/sources/lean4-470d5ce-type_checker/excerpt-2.txt",
    "sha256": "936f2c174c43691bd76e0f1bed729837efed0edd896ebc19fa173714999cf51c",
    "start": 764,
    "end": 892,
    "quote": "auto it = m_st->m_infer_type[infer_only].find(e);\n    if (it != m_st->m_infer_type[infer_only].end())\n        return it->second;",
    "note": "The inference cache answers before the switch that reaches infer_fvar's context check: the CVE-2026-72711 shape, still present by design."
  },
  {
    "id": "K081",
    "source": "lean4-470d5ce-type_checker",
    "file": "trusted-base/sources/lean4-470d5ce-type_checker/excerpt-2.txt",
    "sha256": "936f2c174c43691bd76e0f1bed729837efed0edd896ebc19fa173714999cf51c",
    "start": 220,
    "end": 315,
    "quote": "type_checker::state::state(environment const & env):\n    m_env(env), m_ngen(*g_kernel_fresh) {}",
    "note": "Every checker state starts the same fresh-name sequence (_kernel_fresh), so fresh names are predictable."
  },
  {
    "id": "K082",
    "source": "lean4-470d5ce-type_checker_h",
    "file": "trusted-base/sources/lean4-470d5ce-type_checker_h/excerpt.txt",
    "sha256": "3f1857e4241e41424b256a5e97569671945f45e63c1d9f65266731b98fc97d7f",
    "start": 220,
    "end": 476,
    "quote": "Since kernel expressions contain no\n           metavariables and free variables are globally unique with fixed types, the result of\n           `is_def_eq` is a function of its two arguments, so both results can be cached and shared\n           across calls.",
    "note": "The invariant every kernel cache relies on."
  },
  {
    "id": "K083",
    "source": "lean4-470d5ce-environment",
    "file": "trusted-base/sources/lean4-470d5ce-environment/excerpt-2.txt",
    "sha256": "713fc6945f4ad088363ce8ec94bc7c7ca4a5c8c47adba0fb003036f789a9b030",
    "start": 220,
    "end": 392,
    "quote": "type_checker checker(new_env, diag.get(), safety);\n        for (definition_val const & v : vs) {\n            check_no_metavar_no_fvar(new_env, v.get_name(), v.get_value());",
    "note": "add_mutual shares one checker and its caches across the block; each value is checked for free variables before it is checked."
  },
  {
    "id": "K084",
    "source": "lean4-pr14498-commit-981f633",
    "file": "trusted-base/sources/lean4-pr14498-commit-981f633/excerpt.txt",
    "sha256": "89a54fc6b4cceeca87d3df7f6de1f5585ded2429f4eb09ef0897e726b2b6f7fd",
    "start": 220,
    "end": 359,
    "quote": "by first seeding the kernel's type checker cache for a free\nvariable, and then refering to that free variable from the body of an\n`opaque`.",
    "note": "CVE-2026-72711 mechanism in the fix author's words."
  },
  {
    "id": "K085",
    "source": "lean4-pr14498-commit-981f633",
    "file": "trusted-base/sources/lean4-pr14498-commit-981f633/excerpt.txt",
    "sha256": "89a54fc6b4cceeca87d3df7f6de1f5585ded2429f4eb09ef0897e726b2b6f7fd",
    "start": 388,
    "end": 462,
    "quote": "Because the export format used by comparator [cannot even express an\nfvar]",
    "note": "The gold standard was not exposed: exported terms cannot contain free variables."
  },
  {
    "id": "K086",
    "source": "lean4-pr14498-commit-981f633",
    "file": "trusted-base/sources/lean4-pr14498-commit-981f633/excerpt.txt",
    "sha256": "89a54fc6b4cceeca87d3df7f6de1f5585ded2429f4eb09ef0897e726b2b6f7fd",
    "start": 809,
    "end": 885,
    "quote": "This bug can only be exploited by meta programs running in the same\nprocess.",
    "note": "Reachability of CVE-2026-72711."
  },
  {
    "id": "K087",
    "source": "lean4-470d5ce-level",
    "file": "trusted-base/sources/lean4-470d5ce-level/excerpt-2.txt",
    "sha256": "53bcfbda9d0a9a4ef4552e37a58a38cebed6277fb110e9f61216c45937469b19",
    "start": 2191,
    "end": 2283,
    "quote": "bool is_geq_core(level l1, level l2) {\n    if (l1 == l2 || is_zero(l2))\n        return true;",
    "note": "is_geq_core, mirrored as isGeq.isGeqCore."
  },
  {
    "id": "K088",
    "source": "lean4-470d5ce-level",
    "file": "trusted-base/sources/lean4-470d5ce-level/excerpt-2.txt",
    "sha256": "53bcfbda9d0a9a4ef4552e37a58a38cebed6277fb110e9f61216c45937469b19",
    "start": 2732,
    "end": 2837,
    "quote": "bool is_geq(level const & l1, level const & l2) {\n    return is_geq_core(normalize(l1), normalize(l2));\n}",
    "note": "is_geq normalizes both sides first."
  },
  {
    "id": "K089",
    "source": "lean4-470d5ce-level",
    "file": "trusted-base/sources/lean4-470d5ce-level/excerpt-2.txt",
    "sha256": "53bcfbda9d0a9a4ef4552e37a58a38cebed6277fb110e9f61216c45937469b19",
    "start": 1283,
    "end": 1331,
    "quote": "std::sort(args.begin(), args.end(), is_norm_lt);",
    "note": "normalize sorts with is_norm_lt; std::sort needs a strict weak order."
  },
  {
    "id": "K090",
    "source": "lean4-470d5ce-level",
    "file": "trusted-base/sources/lean4-470d5ce-level/excerpt-2.txt",
    "sha256": "53bcfbda9d0a9a4ef4552e37a58a38cebed6277fb110e9f61216c45937469b19",
    "start": 1692,
    "end": 1742,
    "quote": "// an explicit universe k is subsumed by succ^k(l)",
    "note": "The explicit-universe step whose soundness depends on sorted input."
  },
  {
    "id": "K091",
    "source": "lean4-470d5ce-level",
    "file": "trusted-base/sources/lean4-470d5ce-level/excerpt-2.txt",
    "sha256": "53bcfbda9d0a9a4ef4552e37a58a38cebed6277fb110e9f61216c45937469b19",
    "start": 776,
    "end": 834,
    "quote": "static bool is_norm_lt(level const & a, level const & b) {",
    "note": "is_norm_lt, mirrored as normLt."
  },
  {
    "id": "K092",
    "source": "lean4-470d5ce-level",
    "file": "trusted-base/sources/lean4-470d5ce-level/excerpt-2.txt",
    "sha256": "53bcfbda9d0a9a4ef4552e37a58a38cebed6277fb110e9f61216c45937469b19",
    "start": 220,
    "end": 327,
    "quote": "level mk_imax(level const & l1, level const & l2) {\n    if (is_not_zero(l2))\n        return mk_max(l1, l2);",
    "note": "mk_imax, mirrored as mkImax."
  },
  {
    "id": "K093",
    "source": "lean4-470d5ce-inductive",
    "file": "trusted-base/sources/lean4-470d5ce-inductive/excerpt-2.txt",
    "sha256": "325a1a3f3ffb17d5e376b8307139ad8446706d9cc131b1e6e1f4ddf2e679b921",
    "start": 220,
    "end": 305,
    "quote": "if (!(is_geq(m_result_level, sort_level(s)) || normalizes_to_zero(m_result_level))) {",
    "note": "is_geq gates the universe of each constructor field."
  },
  {
    "id": "K094",
    "source": "lean4-470d5ce-level",
    "file": "trusted-base/sources/lean4-470d5ce-level/excerpt-3.txt",
    "sha256": "1f2fbd95de367ea30fed93a38d21dc056881b1761b4fff17b2f5da18eaeb787b",
    "start": 795,
    "end": 953,
    "quote": "bool is_equivalent(level const & lhs, level const & rhs) {\n    check_system(\"level constraints\");\n    return lhs == rhs || normalize(lhs) == normalize(rhs);\n}",
    "note": "Level equivalence is structural equality of normal forms."
  },
  {
    "id": "K095",
    "source": "lean4-470d5ce-level",
    "file": "trusted-base/sources/lean4-470d5ce-level/excerpt-3.txt",
    "sha256": "1f2fbd95de367ea30fed93a38d21dc056881b1761b4fff17b2f5da18eaeb787b",
    "start": 220,
    "end": 346,
    "quote": "auto l1 = normalize(imax_lhs(r));\n        auto l2 = normalize(imax_rhs(r));\n        return mk_succ(mk_imax(l1, l2), p.second);",
    "note": "The imax case returns mk_imax's result without re-normalizing; when mk_imax turns it into a max, the arguments are not sorted."
  },
  {
    "id": "K096",
    "source": "lean4-master-e70fdc7-level",
    "file": "trusted-base/sources/lean4-master-e70fdc7-level/excerpt.txt",
    "sha256": "1f2fbd95de367ea30fed93a38d21dc056881b1761b4fff17b2f5da18eaeb787b",
    "start": 220,
    "end": 346,
    "quote": "auto l1 = normalize(imax_lhs(r));\n        auto l2 = normalize(imax_rhs(r));\n        return mk_succ(mk_imax(l1, l2), p.second);",
    "note": "The imax case is unchanged on master as of 2026-10-01."
  },
  {
    "id": "K097",
    "source": "lean4-master-e70fdc7-level",
    "file": "trusted-base/sources/lean4-master-e70fdc7-level/excerpt.txt",
    "sha256": "1f2fbd95de367ea30fed93a38d21dc056881b1761b4fff17b2f5da18eaeb787b",
    "start": 795,
    "end": 953,
    "quote": "bool is_equivalent(level const & lhs, level const & rhs) {\n    check_system(\"level constraints\");\n    return lhs == rhs || normalize(lhs) == normalize(rhs);\n}",
    "note": "is_equivalent unchanged on master."
  },
  {
    "id": "K098",
    "source": "lean4lean-8223d22-LevelStd",
    "file": "trusted-base/sources/lean4lean-8223d22-LevelStd/excerpt.txt",
    "sha256": "602be3c24ea257f6db658f5e73056915d8fdbf40b93160763e3867110a8f570d",
    "start": 220,
    "end": 299,
    "quote": "Semantic soundness of the universe-level operations in Lean's standard library.",
    "note": "Prior art: lean4lean verifies the Lean-side (standard library) level operations, not the C++ kernel's level.cpp."
  },
  {
    "id": "K099",
    "source": "lean4lean-8223d22-LevelStd",
    "file": "trusted-base/sources/lean4lean-8223d22-LevelStd/excerpt.txt",
    "sha256": "602be3c24ea257f6db658f5e73056915d8fdbf40b93160763e3867110a8f570d",
    "start": 1268,
    "end": 1350,
    "quote": "theorem qsort_perm (as : Array Level) : (as.qsort normLt).toList.Perm as.toList :=",
    "note": "Same proof architecture as ours: the sort is used only through permutation and sortedness."
  },
  {
    "id": "K100",
    "source": "lean4lean-8223d22-LevelStd",
    "file": "trusted-base/sources/lean4lean-8223d22-LevelStd/excerpt.txt",
    "sha256": "602be3c24ea257f6db658f5e73056915d8fdbf40b93160763e3867110a8f570d",
    "start": 748,
    "end": 819,
    "quote": "theorem geqCore_sound (h : geqCore u v) : eval ρ μ v ≤ eval ρ μ u := by",
    "note": "Prior art: soundness of the standard library's geq core."
  },
  {
    "id": "K101",
    "source": "lean4lean-8223d22-divergences",
    "file": "trusted-base/sources/lean4lean-8223d22-divergences/excerpt.txt",
    "sha256": "ceed125f2b20dd43854363c72bad698d3a6944d789540a4b26ebe526d0cea9d6",
    "start": 220,
    "end": 321,
    "quote": "Lean4lean uses the level operations from Lean's standard library, which differ from the C++ kernel's;",
    "note": "The standard-library and C++ level operations differ, so verifying one does not verify the other."
  },
  {
    "id": "K102",
    "source": "lean4lean-8223d22-Level",
    "file": "trusted-base/sources/lean4lean-8223d22-Level/excerpt.txt",
    "sha256": "7f07715413d10cadf799a0deded0440f5d7693a0f81def68afe2fcdc6ffaf364",
    "start": 220,
    "end": 358,
    "quote": "in a census of the 522k level comparisons\nperformed while checking Lean+Std+Batteries, 99.8% of the levels reaching them were\n`imax`-free.",
    "note": "Prior dynamic census of level comparisons (lean4lean's own checker)."
  },
  {
    "id": "K103",
    "source": "lean4-470d5ce-lake-check-cli",
    "file": "trusted-base/sources/lean4-470d5ce-lake-check-cli/excerpt.txt",
    "sha256": "17b7f07af36444d3bcf4726676906a9451eec25cd06fcdef48d8c06692ccefbb",
    "start": 220,
    "end": 341,
    "quote": "\"--ro-bind\", \"/\", \"/\",\n    \"--tmpfs\", \"/home\",\n    \"--tmpfs\", \"/root\",\n    \"--tmpfs\", \"/run/user\",\n    \"--tmpfs\", \"/tmp\",",
    "note": "Sandbox: host / read-only, home directories and /tmp masked; the rest of the host stays readable."
  },
  {
    "id": "K104",
    "source": "lean4-470d5ce-lake-check-cli",
    "file": "trusted-base/sources/lean4-470d5ce-lake-check-cli/excerpt.txt",
    "sha256": "17b7f07af36444d3bcf4726676906a9451eec25cd06fcdef48d8c06692ccefbb",
    "start": 790,
    "end": 851,
    "quote": "\"--unshare-all\",\n    \"--die-with-parent\",\n    \"--new-session\"",
    "note": "Sandbox: every namespace unshared, no controlling terminal."
  },
  {
    "id": "K105",
    "source": "lean4-470d5ce-lake-check-cli",
    "file": "trusted-base/sources/lean4-470d5ce-lake-check-cli/excerpt.txt",
    "sha256": "17b7f07af36444d3bcf4726676906a9451eec25cd06fcdef48d8c06692ccefbb",
    "start": 1994,
    "end": 2057,
    "quote": "def forbiddenPaths : Array System.FilePath := #[\"/run\", \"/var\"]",
    "note": "Build, export and kernels additionally mask /run and /var."
  },
  {
    "id": "K106",
    "source": "lean4-470d5ce-lake-check-cli",
    "file": "trusted-base/sources/lean4-470d5ce-lake-check-cli/excerpt.txt",
    "sha256": "17b7f07af36444d3bcf4726676906a9451eec25cd06fcdef48d8c06692ccefbb",
    "start": 1300,
    "end": 1545,
    "quote": "args := #[\"env\"],\n    envPass := #[\"PATH\", \"LEAN_ABORT_ON_PANIC\"]\n    envOverride := #[(\"LEAN_ABORT_ON_PANIC\", some \"1\")]\n    readablePaths := #[projectDir, ← getLeanPrefix, ← getLakeHome]\n    writablePaths := #[dotLakeDir]\n    tmpfsPaths := #[]",
    "note": "Dependency resolution for lake comparator (evaluates the project configuration) does not mask /run or /var."
  },
  {
    "id": "K107",
    "source": "lean4-470d5ce-lake-check-cli",
    "file": "trusted-base/sources/lean4-470d5ce-lake-check-cli/excerpt.txt",
    "sha256": "17b7f07af36444d3bcf4726676906a9451eec25cd06fcdef48d8c06692ccefbb",
    "start": 3890,
    "end": 3953,
    "quote": "withSafeBuildAndExport .challenge challengeModule exportTargets",
    "note": "The challenge is built and exported from the same project directory as the solution."
  },
  {
    "id": "K108",
    "source": "lean4-470d5ce-lake-check-cli",
    "file": "trusted-base/sources/lean4-470d5ce-lake-check-cli/excerpt.txt",
    "sha256": "17b7f07af36444d3bcf4726676906a9451eec25cd06fcdef48d8c06692ccefbb",
    "start": 3496,
    "end": 3672,
    "quote": "IO.ofExcept <| compareAt challenge solution targets definitionNames (← primitiveTargets)\n    IO.ofExcept <| checkAxioms solution theoremNames definitionNames (← getLegalAxioms)",
    "note": "Verdict: statement match, then axiom closure, both on the parsed exports outside the sandbox."
  },
  {
    "id": "K109",
    "source": "lean4-470d5ce-lake-check-cli",
    "file": "trusted-base/sources/lean4-470d5ce-lake-check-cli/excerpt.txt",
    "sha256": "17b7f07af36444d3bcf4726676906a9451eec25cd06fcdef48d8c06692ccefbb",
    "start": 2995,
    "end": 3047,
    "quote": "result := result <|> (← runBuiltinKernel exportPath)",
    "note": "Lean's own kernel always runs, after any external or bundled checkers; any rejection fails the verdict."
  },
  {
    "id": "K110",
    "source": "lean4-470d5ce-lake-check-cli",
    "file": "trusted-base/sources/lean4-470d5ce-lake-check-cli/excerpt.txt",
    "sha256": "17b7f07af36444d3bcf4726676906a9451eec25cd06fcdef48d8c06692ccefbb",
    "start": 2506,
    "end": 2546,
    "quote": "(\"unpermitted_axiom_hard_error\", false),",
    "note": "External checkers do not police axioms; comparator does (checkAxioms)."
  },
  {
    "id": "K111",
    "source": "lean4-470d5ce-lake-check-compare",
    "file": "trusted-base/sources/lean4-470d5ce-lake-check-compare/excerpt.txt",
    "sha256": "f78d5919dc6fe8a41020b1f91920331a06986076df650ec37c822fb6308b2d66",
    "start": 1119,
    "end": 1240,
    "quote": "if challengeConst != solutionConst then\n      throw s!\"Challenge and solution theorem statement do not match: '{target}'\"",
    "note": "Theorem targets: name, universe parameter names and type must be structurally equal."
  },
  {
    "id": "K112",
    "source": "lean4-470d5ce-lake-check-compare",
    "file": "trusted-base/sources/lean4-470d5ce-lake-check-compare/excerpt.txt",
    "sha256": "f78d5919dc6fe8a41020b1f91920331a06986076df650ec37c822fb6308b2d66",
    "start": 1246,
    "end": 1306,
    "quote": "worklist := worklist ++ challengeConst.type.getUsedConstants",
    "note": "Every constant the challenge statement mentions is queued."
  },
  {
    "id": "K113",
    "source": "lean4-470d5ce-lake-check-compare",
    "file": "trusted-base/sources/lean4-470d5ce-lake-check-compare/excerpt.txt",
    "sha256": "f78d5919dc6fe8a41020b1f91920331a06986076df650ec37c822fb6308b2d66",
    "start": 220,
    "end": 376,
    "quote": "if challengeConst != solutionConst then\n        throw s!\"Const does not match between challenge and target '{target}'\"\n      addRelevantConsts solutionConst",
    "note": "Each queued constant must be equal in full (values included), and its own constants are queued: the whole transitive closure is matched."
  },
  {
    "id": "K114",
    "source": "lean4-470d5ce-lake-check-compare",
    "file": "trusted-base/sources/lean4-470d5ce-lake-check-compare/excerpt.txt",
    "sha256": "f78d5919dc6fe8a41020b1f91920331a06986076df650ec37c822fb6308b2d66",
    "start": 562,
    "end": 670,
    "quote": "challengeHole.toConstantVal == solutionHole.toConstantVal\n    && challengeHole.safety == solutionHole.safety",
    "note": "Definition holes: only the signature and safety must match; the body is the solver's."
  },
  {
    "id": "K115",
    "source": "lean4-470d5ce-lake-check-axioms",
    "file": "trusted-base/sources/lean4-470d5ce-lake-check-axioms/excerpt.txt",
    "sha256": "4e86d216ecc05a6d762e07f4f7bb830e7c1c1b3abfe4f1c0e7ea8f9209f25578",
    "start": 220,
    "end": 316,
    "quote": "if !(← read).legalAxioms.contains info.name then\n        throw s!\"Illegal axiom detected: '{n}'\"",
    "note": "Any axiom in the closure of a target outside the permitted list rejects."
  },
  {
    "id": "K116",
    "source": "lean4-470d5ce-lake-check-util",
    "file": "trusted-base/sources/lean4-470d5ce-lake-check-util/excerpt.txt",
    "sha256": "fe867b4cef9311f43ce5fb861ccea94df779572e34133db975fc3d220752f84c",
    "start": 220,
    "end": 309,
    "quote": "if let some val := info.value? (allowOpaque := true) then\n    val.getUsedConstants.forM f",
    "note": "The closure follows values, opaque ones included."
  },
  {
    "id": "K117",
    "source": "lean4-470d5ce-leanexport-parse",
    "file": "trusted-base/sources/lean4-470d5ce-leanexport-parse/excerpt.txt",
    "sha256": "b747aad5d049a461444c88a94020191d1209d18f46b50f46b16203c0aec3e76a",
    "start": 220,
    "end": 258,
    "quote": "fail s!\"Duplicate declaration: {name}\"",
    "note": "A constant name may be declared once in an export."
  },
  {
    "id": "K118",
    "source": "lean4-470d5ce-leanexport-parse",
    "file": "trusted-base/sources/lean4-470d5ce-leanexport-parse/excerpt.txt",
    "sha256": "b747aad5d049a461444c88a94020191d1209d18f46b50f46b16203c0aec3e76a",
    "start": 707,
    "end": 728,
    "quote": "return .mdata {} expr",
    "note": "Metadata contents are dropped on read."
  },
  {
    "id": "K119",
    "source": "lean4-470d5ce-leanchecker",
    "file": "trusted-base/sources/lean4-470d5ce-leanchecker/excerpt.txt",
    "sha256": "d830c7450f5e37fdd70cba5b02f0134f9157f37abbb9018a530b499c4fafd35b",
    "start": 220,
    "end": 277,
    "quote": "let exportEnv ← LeanExport.parseStream (.ofHandle handle)",
    "note": "leanchecker --from-export reads the export with the same parser as the statement match."
  },
  {
    "id": "K120",
    "source": "lean4-470d5ce-replay",
    "file": "trusted-base/sources/lean4-470d5ce-replay/excerpt.txt",
    "sha256": "0c90fb511dc0ec57010e182234f18f5a2521a54e1932ed6f4c98ea501a86e459",
    "start": 747,
    "end": 822,
    "quote": "if !ci.isUnsafe && !ci.isPartial then\n      remaining := remaining.insert n",
    "note": "Unsafe and partial constants are skipped, so nothing safe may depend on them."
  },
  {
    "id": "K121",
    "source": "lean4-470d5ce-replay",
    "file": "trusted-base/sources/lean4-470d5ce-replay/excerpt.txt",
    "sha256": "0c90fb511dc0ec57010e182234f18f5a2521a54e1932ed6f4c98ea501a86e459",
    "start": 220,
    "end": 298,
    "quote": "if ! (info == info') then throw <| IO.userError s!\"Invalid constructor {ctor}\"",
    "note": "Exported constructors must equal the ones the kernel generates."
  },
  {
    "id": "K122",
    "source": "lean4-470d5ce-lake-help",
    "file": "trusted-base/sources/lean4-470d5ce-lake-help/excerpt.txt",
    "sha256": "e8d914d4d7182bab41a87548560df5300a35fc36a08b3232be8f8aef84ccdd1b",
    "start": 220,
    "end": 421,
    "quote": "Establishes that every named theorem in the solution proves the same statement\nas the challenge, uses no axiom outside the permitted list, and is accepted by\nthe kernel.\n\nThe project is untrusted input",
    "note": "Stated contract and trust model: the whole project is untrusted."
  },
  {
    "id": "K123",
    "source": "lean4-470d5ce-lake-help",
    "file": "trusted-base/sources/lean4-470d5ce-lake-help/excerpt.txt",
    "sha256": "e8d914d4d7182bab41a87548560df5300a35fc36a08b3232be8f8aef84ccdd1b",
    "start": 1436,
    "end": 1568,
    "quote": "The challenge author writes the file and distributes it with the project, so\n  that a solver need only point `lake comparator` at it",
    "note": "Intended workflow: the challenge ships inside the project the solver controls."
  },
  {
    "id": "K124",
    "source": "lean4-470d5ce-lake-help",
    "file": "trusted-base/sources/lean4-470d5ce-lake-help/excerpt.txt",
    "sha256": "e8d914d4d7182bab41a87548560df5300a35fc36a08b3232be8f8aef84ccdd1b",
    "start": 870,
    "end": 987,
    "quote": "judge this export as the challenge, instead of\n                             building and exporting `challenge_module`",
    "note": "The option that takes the challenge out of the solver's project."
  },
  {
    "id": "K140",
    "source": "lean4-470d5ce-level",
    "file": "trusted-base/sources/lean4-470d5ce-level/excerpt-4.txt",
    "sha256": "6b44a74f2916225554e98a93caced68c11a641d58e91b59e6aa76a67b0554a7b",
    "start": 1716,
    "end": 1832,
    "quote": "level instantiate(level const & l, names const & ps, levels const & ls) {\n    lean_assert(length(ps) == length(ls));",
    "note": "instantiate: equal lengths are asserted, not checked, in release builds."
  },
  {
    "id": "K141",
    "source": "lean4-470d5ce-level",
    "file": "trusted-base/sources/lean4-470d5ce-level/excerpt-4.txt",
    "sha256": "6b44a74f2916225554e98a93caced68c11a641d58e91b59e6aa76a67b0554a7b",
    "start": 1890,
    "end": 1948,
    "quote": "if (!has_param(l)) {\n                return some_level(l);",
    "note": "instantiate: a level without parameters is returned as is (the has_param shortcut)."
  },
  {
    "id": "K142",
    "source": "lean4-470d5ce-level",
    "file": "trusted-base/sources/lean4-470d5ce-level/excerpt-4.txt",
    "sha256": "6b44a74f2916225554e98a93caced68c11a641d58e91b59e6aa76a67b0554a7b",
    "start": 2397,
    "end": 2473,
    "quote": "if (head(*it1) == id)\n                        return some_level(head(*it2));",
    "note": "instantiate: the first occurrence of a name in ps wins; the walk stops at the end of either list."
  },
  {
    "id": "K143",
    "source": "lean4-470d5ce-level",
    "file": "trusted-base/sources/lean4-470d5ce-level/excerpt-4.txt",
    "sha256": "6b44a74f2916225554e98a93caced68c11a641d58e91b59e6aa76a67b0554a7b",
    "start": 1511,
    "end": 1712,
    "quote": "if (is_eqp(level_lhs(l), new_lhs) && is_eqp(level_rhs(l), new_rhs))\n        return l;\n    else if (is_max(l))\n        return mk_max(new_lhs, new_rhs);\n    else\n        return mk_imax(new_lhs, new_rhs);",
    "note": "update_max: the old node if both children are pointer-equal, else rebuilt with the smart constructors."
  },
  {
    "id": "K144",
    "source": "lean4-470d5ce-level",
    "file": "trusted-base/sources/lean4-470d5ce-level/excerpt-4.txt",
    "sha256": "6b44a74f2916225554e98a93caced68c11a641d58e91b59e6aa76a67b0554a7b",
    "start": 1329,
    "end": 1421,
    "quote": "if (is_eqp(succ_of(l), new_arg))\n        return l;\n    else\n        return mk_succ(new_arg);",
    "note": "update_succ: the old node if the child is pointer-equal."
  },
  {
    "id": "K145",
    "source": "lean4-470d5ce-level",
    "file": "trusted-base/sources/lean4-470d5ce-level/excerpt-4.txt",
    "sha256": "6b44a74f2916225554e98a93caced68c11a641d58e91b59e6aa76a67b0554a7b",
    "start": 823,
    "end": 880,
    "quote": "optional<level> r = m_f(l);\n    if (r)\n        return *r;",
    "note": "replace_level_fn: the callback answer stops the descent."
  },
  {
    "id": "K146",
    "source": "lean4-470d5ce-level",
    "file": "trusted-base/sources/lean4-470d5ce-level/excerpt-4.txt",
    "sha256": "6b44a74f2916225554e98a93caced68c11a641d58e91b59e6aa76a67b0554a7b",
    "start": 220,
    "end": 374,
    "quote": "level mk_max(level const & l1, level const & l2)  {\n    if (is_explicit(l1) && is_explicit(l2)) {\n        return get_depth(l1) >= get_depth(l2) ? l1 : l2;",
    "note": "mk_max, the binary smart constructor instantiate rebuilds with."
  },
  {
    "id": "K147",
    "source": "lean4-470d5ce-instantiate",
    "file": "trusted-base/sources/lean4-470d5ce-instantiate/excerpt.txt",
    "sha256": "f96815a7bedec335f384c274bb7b80e4b693a71a3b94fbb5eef2145edff7a972",
    "start": 397,
    "end": 467,
    "quote": "return some_expr(update_sort(e, instantiate(sort_level(e), lps, ls)));",
    "note": "instantiate_lparams: every Sort level goes through level instantiate."
  },
  {
    "id": "K148",
    "source": "lean4-470d5ce-instantiate",
    "file": "trusted-base/sources/lean4-470d5ce-instantiate/excerpt.txt",
    "sha256": "f96815a7bedec335f384c274bb7b80e4b693a71a3b94fbb5eef2145edff7a972",
    "start": 220,
    "end": 343,
    "quote": "return some_expr(update_constant(e, map_reuse(const_levels(e), [&](level const & l) { return instantiate(l, lps, ls); })));",
    "note": "instantiate_lparams: every constant level list goes through level instantiate."
  },
  {
    "id": "K149",
    "source": "lean4-470d5ce-instantiate",
    "file": "trusted-base/sources/lean4-470d5ce-instantiate/excerpt.txt",
    "sha256": "f96815a7bedec335f384c274bb7b80e4b693a71a3b94fbb5eef2145edff7a972",
    "start": 687,
    "end": 760,
    "quote": "lean_internal_panic(\"#universes mismatch at instantiateTypeLevelParams\");",
    "note": "instantiate_type_lparams: a length mismatch panics."
  },
  {
    "id": "K150",
    "source": "lean4-470d5ce-type_checker",
    "file": "trusted-base/sources/lean4-470d5ce-type_checker/excerpt-3.txt",
    "sha256": "04d141bc4c90a839cae28d66e93dd2bcf37411e07408e04f6ba8c404f12bc91b",
    "start": 912,
    "end": 1047,
    "quote": "if (length(ps) != length(ls))\n        throw kernel_exception(env(), sstream() << \"incorrect number of universe levels parameters for '\"",
    "note": "infer_constant: the level count is checked before instantiation."
  },
  {
    "id": "K151",
    "source": "lean4-470d5ce-type_checker",
    "file": "trusted-base/sources/lean4-470d5ce-type_checker/excerpt-3.txt",
    "sha256": "04d141bc4c90a839cae28d66e93dd2bcf37411e07408e04f6ba8c404f12bc91b",
    "start": 1496,
    "end": 1538,
    "quote": "return instantiate_type_lparams(info, ls);",
    "note": "infer_constant: the type of a constant instance is its instantiated type."
  },
  {
    "id": "K152",
    "source": "lean4-470d5ce-type_checker",
    "file": "trusted-base/sources/lean4-470d5ce-type_checker/excerpt-3.txt",
    "sha256": "04d141bc4c90a839cae28d66e93dd2bcf37411e07408e04f6ba8c404f12bc91b",
    "start": 220,
    "end": 463,
    "quote": "expr type_checker::ensure_sort_core(expr e, expr const & s) {\n    if (is_sort(e))\n        return e;\n    auto new_e = whnf(e);\n    if (is_sort(new_e)) {\n        return new_e;\n    } else {\n        throw type_expected_exception(env(), m_lctx, s);",
    "note": "ensure_sort: a sort, else the whnf if a sort, else an exception."
  },
  {
    "id": "K153",
    "source": "lean4-470d5ce-type_checker",
    "file": "trusted-base/sources/lean4-470d5ce-type_checker/excerpt-3.txt",
    "sha256": "04d141bc4c90a839cae28d66e93dd2bcf37411e07408e04f6ba8c404f12bc91b",
    "start": 2468,
    "end": 2620,
    "quote": "Comparing `s` against `Prop` syntactically instead would let\n    // `infer_proj` extract non-proof data out of a proof, contradicting proof irrelevance.",
    "note": "is_prop: the source names the false-negative direction as the danger."
  },
  {
    "id": "K154",
    "source": "lean4-470d5ce-type_checker",
    "file": "trusted-base/sources/lean4-470d5ce-type_checker/excerpt-3.txt",
    "sha256": "04d141bc4c90a839cae28d66e93dd2bcf37411e07408e04f6ba8c404f12bc91b",
    "start": 1987,
    "end": 2019,
    "quote": "if (is_prop_type && !is_prop(r))",
    "note": "infer_proj: a projection out of a proof must be a proof; a false negative on is_prop(type) skips this."
  },
  {
    "id": "K155",
    "source": "lean4-470d5ce-type_checker",
    "file": "trusted-base/sources/lean4-470d5ce-type_checker/excerpt-3.txt",
    "sha256": "04d141bc4c90a839cae28d66e93dd2bcf37411e07408e04f6ba8c404f12bc91b",
    "start": 3069,
    "end": 3147,
    "quote": "expr t_type = infer_type(t);\n    if (!is_prop(t_type))\n        return l_undef;",
    "note": "is_def_eq_proof_irrel: proof irrelevance applies only when is_prop answers true."
  },
  {
    "id": "K156",
    "source": "lean4-470d5ce-environment",
    "file": "trusted-base/sources/lean4-470d5ce-environment/excerpt-3.txt",
    "sha256": "507f830e214ac7fc8a28917c6b81addd5c3314b1a4d508eba879239880636061",
    "start": 220,
    "end": 262,
    "quote": "<< \"duplicate universe level parameter: '\"",
    "note": "check_duplicated_univ_params: a declaration with a repeated universe parameter is rejected."
  },
  {
    "id": "K157",
    "source": "lean4-470d5ce-environment",
    "file": "trusted-base/sources/lean4-470d5ce-environment/excerpt-3.txt",
    "sha256": "507f830e214ac7fc8a28917c6b81addd5c3314b1a4d508eba879239880636061",
    "start": 597,
    "end": 773,
    "quote": "check_duplicated_univ_params(env, v.get_lparams());\n    check_no_metavar_no_fvar(env, v.get_name(), v.get_type());\n    expr sort = checker.check(v.get_type(), v.get_lparams());",
    "note": "check_constant_val: every declaration path checks for duplicate universe parameters."
  },
  {
    "id": "K158",
    "source": "lean4-470d5ce-environment",
    "file": "trusted-base/sources/lean4-470d5ce-environment/excerpt-3.txt",
    "sha256": "507f830e214ac7fc8a28917c6b81addd5c3314b1a4d508eba879239880636061",
    "start": 1222,
    "end": 1320,
    "quote": "if (!checker.is_prop(type))\n            throw theorem_type_is_not_prop(*this, v.get_name(), type);",
    "note": "add_theorem: a theorem type must be a proposition."
  },
  {
    "id": "K159",
    "source": "lean4-470d5ce-inductive_h",
    "file": "trusted-base/sources/lean4-470d5ce-inductive_h/excerpt.txt",
    "sha256": "c9d4f20fab5c296d772fda3380c83da62520cceacb91c1a61171cd292507fe8d",
    "start": 220,
    "end": 304,
    "quote": "if (is_prop(e_type))\n        return e;\n    return expand_eta_struct(env, e_type, e);",
    "note": "to_cnstr_when_structure: structure eta is skipped on propositions, through the shared is_prop (#14843)."
  },
  {
    "id": "K160",
    "source": "lean4-470d5ce-type_checker",
    "file": "trusted-base/sources/lean4-470d5ce-type_checker/excerpt-fixsites.txt",
    "sha256": "7dcfeeba82228d82e4c0b9ec75ba713a106ae171000c01b77aae8d35ebe35da4",
    "start": 799,
    "end": 1276,
    "quote": "bool type_checker::failed_before(expr const & t, expr const & s) const {\n    if (hash(t) < hash(s)) {\n        return m_st->m_failure.find(mk_pair(t, s)) != m_st->m_failure.end();\n    } else if (hash(t) > hash(s)) {\n        return m_st->m_failure.find(mk_pair(s, t)) != m_st->m_failure.end();\n    } else {\n        return\n            m_st->m_failure.find(mk_pair(t, s)) != m_st->m_failure.end() ||\n            m_st->m_failure.find(mk_pair(s, t)) != m_st->m_failure.end();\n    }\n}",
    "note": "#14806 site, lines 908-918: failure-cache lookup, strict hash order picks one key, a tie tries both. Mirrored as lookup (Formalization/Kernel/DefEqCache.lean)."
  },
  {
    "id": "K161",
    "source": "lean4-470d5ce-type_checker",
    "file": "trusted-base/sources/lean4-470d5ce-type_checker/excerpt-fixsites.txt",
    "sha256": "7dcfeeba82228d82e4c0b9ec75ba713a106ae171000c01b77aae8d35ebe35da4",
    "start": 1278,
    "end": 1477,
    "quote": "void type_checker::cache_failure(expr const & t, expr const & s) {\n    if (hash(t) <= hash(s))\n        m_st->m_failure.insert(mk_pair(t, s));\n    else\n        m_st->m_failure.insert(mk_pair(s, t));\n}",
    "note": "#14806 site, lines 920-925: failure-cache store in canonical order. Mirrored as store."
  },
  {
    "id": "K162",
    "source": "lean4-470d5ce-type_checker",
    "file": "trusted-base/sources/lean4-470d5ce-type_checker/excerpt-fixsites.txt",
    "sha256": "7dcfeeba82228d82e4c0b9ec75ba713a106ae171000c01b77aae8d35ebe35da4",
    "start": 1479,
    "end": 1959,
    "quote": "bool type_checker::succeeded_before(expr const & t, expr const & s) const {\n    if (hash(t) < hash(s)) {\n        return m_st->m_success.find(mk_pair(t, s)) != m_st->m_success.end();\n    } else if (hash(t) > hash(s)) {\n        return m_st->m_success.find(mk_pair(s, t)) != m_st->m_success.end();\n    } else {\n        return\n            m_st->m_success.find(mk_pair(t, s)) != m_st->m_success.end() ||\n            m_st->m_success.find(mk_pair(s, t)) != m_st->m_success.end();\n    }\n}",
    "note": "#14806 fix, lines 927-937: success-cache lookup, the code the fix added. Mirrored as lookup; its store, lines 939-944, is K059."
  },
  {
    "id": "K163",
    "source": "lean4-470d5ce-type_checker",
    "file": "trusted-base/sources/lean4-470d5ce-type_checker/excerpt-fixsites.txt",
    "sha256": "7dcfeeba82228d82e4c0b9ec75ba713a106ae171000c01b77aae8d35ebe35da4",
    "start": 220,
    "end": 350,
    "quote": "/* Cheap structural check plus the positive `is_def_eq` cache. */\n    if (t == s || succeeded_before(t, s))\n        return l_true;",
    "note": "#14806 fix, lines 802-804: the quick check answers true on structural equality or a cache hit. Mirrored in defEq."
  },
  {
    "id": "K164",
    "source": "lean4-470d5ce-type_checker",
    "file": "trusted-base/sources/lean4-470d5ce-type_checker/excerpt-fixsites.txt",
    "sha256": "7dcfeeba82228d82e4c0b9ec75ba713a106ae171000c01b77aae8d35ebe35da4",
    "start": 2408,
    "end": 2561,
    "quote": "bool type_checker::is_def_eq(expr const & t, expr const & s) {\n    bool r = is_def_eq_core(t, s);\n    if (r)\n        cache_success(t, s);\n    return r;\n}",
    "note": "#14806 fix, lines 1209-1214: every success is cached. Mirrored as defEq."
  },
  {
    "id": "K165",
    "source": "lean4-470d5ce-type_checker_h",
    "file": "trusted-base/sources/lean4-470d5ce-type_checker_h/excerpt-fixsites.txt",
    "sha256": "d78bdcf82d763db79a181b13953e47e7a28bf3bf1d10a8ae4e3735df6170dc20",
    "start": 220,
    "end": 303,
    "quote": "typedef lean::unordered_set<expr_pair, expr_pair_hash, expr_pair_eq> expr_pair_set;",
    "note": "The caches are hash sets of ordered pairs, found by expr_pair_eq; mirrored by their elements (PairSet)."
  },
  {
    "id": "K166",
    "source": "lean4-470d5ce-type_checker_h",
    "file": "trusted-base/sources/lean4-470d5ce-type_checker_h/excerpt-fixsites.txt",
    "sha256": "d78bdcf82d763db79a181b13953e47e7a28bf3bf1d10a8ae4e3735df6170dc20",
    "start": 752,
    "end": 1071,
    "quote": "We intentionally use plain pair sets (not an equivalence-closure/union-find\n           structure): `is_def_eq` is a sound but incomplete semi-decision procedure and is therefore\n           not transitive, so taking a transitive closure of successful pairs would make its result\n           depend on evaluation order. */",
    "note": "#14806: the invariant the fix states, proved for the mirror as lookup_storeAll and runDefEq_eq."
  },
  {
    "id": "K167",
    "source": "lean4-470d5ce-expr_h",
    "file": "trusted-base/sources/lean4-470d5ce-expr_h/excerpt.txt",
    "sha256": "d0526a3567f4a1818813dec245823c2c6dbcdddb8f8fbdea16f47d7efaa8d632",
    "start": 220,
    "end": 499,
    "quote": "struct expr_pair_hash {\n    unsigned operator()(expr_pair const & p) const { return hash(hash(p.first), hash(p.second)); }\n};\nstruct expr_pair_eq {\n    bool operator()(expr_pair const & p1, expr_pair const & p2) const { return p1.first == p2.first && p1.second == p2.second; }\n};",
    "note": "Pair keys are ordered: equality is componentwise, so (t, s) and (s, t) are different keys. The bucket hash affects only speed."
  },
  {
    "id": "K168",
    "source": "lean4-470d5ce-inductive",
    "file": "trusted-base/sources/lean4-470d5ce-inductive/excerpt-fixsites.txt",
    "sha256": "7968be126d15a3f843932f6305a178ed203063c55abe89a242a140411972c342",
    "start": 1280,
    "end": 1504,
    "quote": "if (find(e, [](expr const & e, unsigned) {\n                return (is_constant(e) && is_prefix_of(*g_nested, const_name(e))) ||\n                       (is_proj(e) && is_prefix_of(*g_nested, proj_sname(e)));\n            })) {",
    "note": "#14616 fix, lines 1226-1229: reject a term with a constant or a projection structure under _nested. Mirrored as checkNoNestedAux (Formalization/Kernel/NestedGuard.lean); its signature line is K063."
  },
  {
    "id": "K169",
    "source": "lean4-470d5ce-inductive",
    "file": "trusted-base/sources/lean4-470d5ce-inductive/excerpt-fixsites.txt",
    "sha256": "7968be126d15a3f843932f6305a178ed203063c55abe89a242a140411972c342",
    "start": 1953,
    "end": 2285,
    "quote": "check_no_nested_aux(*this, ind_type.get_name(), ind_type.get_type());\n            for (constructor const & cnstr : ind_type.get_cnstrs()) {\n                check_no_metavar_no_fvar(*this, constructor_name(cnstr), constructor_type(cnstr));\n                check_no_nested_aux(*this, constructor_name(cnstr), constructor_type(cnstr));",
    "note": "#14616 fix, lines 1241-1244: the guard runs on every type and constructor type before elimination. Mirrored as guardDecl."
  },
  {
    "id": "K170",
    "source": "lean4-470d5ce-inductive",
    "file": "trusted-base/sources/lean4-470d5ce-inductive/excerpt-fixsites.txt",
    "sha256": "7968be126d15a3f843932f6305a178ed203063c55abe89a242a140411972c342",
    "start": 773,
    "end": 831,
    "quote": "name auxJ_name       = mk_unique_name(*g_nested + J_name);",
    "note": "Line 1105: auxiliary types are named under _nested."
  },
  {
    "id": "K171",
    "source": "lean4-470d5ce-inductive",
    "file": "trusted-base/sources/lean4-470d5ce-inductive/excerpt-fixsites.txt",
    "sha256": "7968be126d15a3f843932f6305a178ed203063c55abe89a242a140411972c342",
    "start": 220,
    "end": 324,
    "quote": "name r = n.append_after(m_next_idx);\n            m_next_idx++;\n            if (!m_env.find(r)) return r;",
    "note": "Lines 1003-1005: auxiliary names are fresh against the environment only, the root of #14616."
  },
  {
    "id": "K172",
    "source": "lean4-470d5ce-inductive",
    "file": "trusted-base/sources/lean4-470d5ce-inductive/excerpt-fixsites.txt",
    "sha256": "7968be126d15a3f843932f6305a178ed203063c55abe89a242a140411972c342",
    "start": 2734,
    "end": 2773,
    "quote": "g_nested         = new name(\"_nested\");",
    "note": "Line 1384: the reserved prefix is the one-component name _nested."
  },
  {
    "id": "K173",
    "source": "lean4-v4.33.0-equiv_manager",
    "file": "trusted-base/sources/lean4-v4.33.0-equiv_manager/excerpt.txt",
    "sha256": "b5697c8091472f5a3145f637986a45ba9fec29f443951cb4f2777b6aa6fccaeb",
    "start": 220,
    "end": 461,
    "quote": "if (m_use_hash && hash(a) != hash(b))  return false;\n    if (is_bvar(a) && is_bvar(b))          return bvar_idx(a) == bvar_idx(b);\n    node_ref r1 = find(to_node(a));\n    node_ref r2 = find(to_node(b));\n    if (r1 == r2)\n        return true;",
    "note": "Pre-fix #14806: is_equiv answers true when the union-find classes coincide, the transitive closure of what was stored. Mirrored as isEquiv; counterexample preFix_closure."
  },
  {
    "id": "K174",
    "source": "lean4-v4.33.0-equiv_manager",
    "file": "trusted-base/sources/lean4-v4.33.0-equiv_manager/excerpt.txt",
    "sha256": "b5697c8091472f5a3145f637986a45ba9fec29f443951cb4f2777b6aa6fccaeb",
    "start": 910,
    "end": 1058,
    "quote": "void equiv_manager::add_equiv(expr const & e1, expr const & e2) {\n    node_ref r1 = to_node(e1);\n    node_ref r2 = to_node(e2);\n    merge(r1, r2);\n}",
    "note": "Pre-fix #14806: a stored success merges classes. Mirrored as addEquiv."
  },
  {
    "id": "K175",
    "source": "lean4-v4.33.0-type_checker",
    "file": "trusted-base/sources/lean4-v4.33.0-type_checker/excerpt.txt",
    "sha256": "3a2baaa5fd36a65b1e9229210cae76f0e1c2d8c198bed570c4d1b438bcda0fed",
    "start": 220,
    "end": 292,
    "quote": "if (m_st->m_eqv_manager.is_equiv(t, s, use_hash))\n        return l_true;",
    "note": "Pre-fix #14806: the quick check consulted the union-find. Mirrored in defEqPre."
  },
  {
    "id": "K176",
    "source": "lean4-v4.33.0-type_checker",
    "file": "trusted-base/sources/lean4-v4.33.0-type_checker/excerpt.txt",
    "sha256": "3a2baaa5fd36a65b1e9229210cae76f0e1c2d8c198bed570c4d1b438bcda0fed",
    "start": 741,
    "end": 809,
    "quote": "bool use_hash = true;\n    lbool r = quick_is_def_eq(t, s, use_hash);",
    "note": "Pre-fix: at entry to is_def_eq_core the union-find answers only on equal hashes (preFix_order uses colliding hashes)."
  },
  {
    "id": "K177",
    "source": "lean4-v4.33.0-type_checker",
    "file": "trusted-base/sources/lean4-v4.33.0-type_checker/excerpt.txt",
    "sha256": "3a2baaa5fd36a65b1e9229210cae76f0e1c2d8c198bed570c4d1b438bcda0fed",
    "start": 1258,
    "end": 1344,
    "quote": "bool r = is_def_eq_core(t, s);\n    if (r)\n        m_st->m_eqv_manager.add_equiv(t, s);",
    "note": "Pre-fix #14806: every success was merged into the union-find."
  },
  {
    "id": "K178",
    "source": "lean4-v4.32.0-inductive",
    "file": "trusted-base/sources/lean4-v4.32.0-inductive/excerpt.txt",
    "sha256": "3b90faa10faf67cbe62e55f2265338f1b745da241db1aed674e75f67c39a4313",
    "start": 220,
    "end": 366,
    "quote": "environment environment::add_inductive(declaration const & d) const {\n    elim_nested_inductive_result res = elim_nested_inductive_fn(*this, d)();",
    "note": "Pre-fix #14616: add_inductive went straight to nested elimination, with no reserved-name guard. Mirrored as guardDeclPre; counterexample preFix_accepts."
  },
  {
    "id": "K200",
    "source": "lean4-470d5ce-level",
    "file": "trusted-base/sources/lean4-470d5ce-level/excerpt-5.txt",
    "sha256": "2320fc092e1b4dacf6a9f630bc6721b15ddb5ac7bfa8f3939f675d7f92d24650",
    "start": 220,
    "end": 415,
    "quote": "extern \"C\" unsigned lean_level_hash(obj_arg l);\nextern \"C\" unsigned lean_level_depth(obj_arg l);\nextern \"C\" uint8 lean_level_has_mvar(obj_arg l);\nextern \"C\" uint8 lean_level_has_param(obj_arg l);",
    "note": "level.cpp 21-24: the four cached fields are read through functions exported from Lean, not computed in C++."
  },
  {
    "id": "K201",
    "source": "lean4-470d5ce-level",
    "file": "trusted-base/sources/lean4-470d5ce-level/excerpt-5.txt",
    "sha256": "2320fc092e1b4dacf6a9f630bc6721b15ddb5ac7bfa8f3939f675d7f92d24650",
    "start": 864,
    "end": 1175,
    "quote": "unsigned level::hash() const { return lean_level_hash(to_obj_arg()); }\nunsigned get_depth(level const & l) { return lean_level_depth(l.to_obj_arg()); }\nbool has_param(level const & l) { return lean_level_has_param(l.to_obj_arg()); }\nbool has_mvar(level const & l) { return lean_level_has_mvar(l.to_obj_arg()); }",
    "note": "level.cpp 39-42: hash, get_depth, has_param and has_mvar read the cached field. Mirrored as hashK, depthK, dHasParam, dHasMVar (Formalization/Kernel/LevelData.lean)."
  },
  {
    "id": "K202",
    "source": "lean4-470d5ce-level",
    "file": "trusted-base/sources/lean4-470d5ce-level/excerpt-5.txt",
    "sha256": "2320fc092e1b4dacf6a9f630bc6721b15ddb5ac7bfa8f3939f675d7f92d24650",
    "start": 1177,
    "end": 1637,
    "quote": "extern \"C\" LEAN_EXPORT uint64_t lean_level_mk_data (uint64_t h, object * depth, uint8_t hasMVar, uint8_t hasParam) {\n    if (!is_scalar(depth))\n        lean_internal_panic(\"universe level depth is too big\");\n    size_t d = unbox(depth);\n    if (d > 16777215)\n        lean_internal_panic(\"universe level depth is too big\");\n    uint32_t h1 = h;\n    return ((uint64_t) h1) + (((uint64_t) hasMVar) << 32) + (((uint64_t) hasParam) << 33) + (((uint64_t)d) << 40);\n}",
    "note": "level.cpp 44-52: packing of the cached word, with the depth panic. Mirrored as mkData and maxDepth; proved lossless (dHash_mkData, dHasMVar_mkData, dHasParam_mkData, dDepth_mkData) and within 64 bits (mkData_lt)."
  },
  {
    "id": "K203",
    "source": "lean4-470d5ce-level",
    "file": "trusted-base/sources/lean4-470d5ce-level/excerpt-5.txt",
    "sha256": "2320fc092e1b4dacf6a9f630bc6721b15ddb5ac7bfa8f3939f675d7f92d24650",
    "start": 2535,
    "end": 2719,
    "quote": "bool operator==(level const & l1, level const & l2) {\n    if (kind(l1) != kind(l2)) return false;\n    if (hash(l1) != hash(l2)) return false;\n    if (is_eqp(l1, l2))       return true;",
    "note": "level.cpp 125-128: operator== shortcuts on kind, cached hash and pointer equality. Mirrored as levelEq; proved structural equality (levelEq_iff)."
  },
  {
    "id": "K204",
    "source": "lean4-470d5ce-level",
    "file": "trusted-base/sources/lean4-470d5ce-level/excerpt-5.txt",
    "sha256": "2320fc092e1b4dacf6a9f630bc6721b15ddb5ac7bfa8f3939f675d7f92d24650",
    "start": 2892,
    "end": 3050,
    "quote": "case level_kind::Max: case level_kind::IMax: case level_kind::Succ:\n        if (get_depth(l1) != get_depth(l2))\n            return false;\n        break;\n    }",
    "note": "level.cpp 134-138: operator== depth shortcut before the children are compared."
  },
  {
    "id": "K205",
    "source": "lean4-470d5ce-level",
    "file": "trusted-base/sources/lean4-470d5ce-level/excerpt-5.txt",
    "sha256": "2320fc092e1b4dacf6a9f630bc6721b15ddb5ac7bfa8f3939f675d7f92d24650",
    "start": 3199,
    "end": 3418,
    "quote": "case level_kind::Max: case level_kind::IMax:\n        return\n            level_lhs(l1) == level_lhs(l2) &&\n            level_rhs(l1) == level_rhs(l2);\n    case level_kind::Succ:\n        return succ_of(l1) == succ_of(l2);",
    "note": "level.cpp 142-147: operator== recursion on the children."
  },
  {
    "id": "K206",
    "source": "lean4-470d5ce-level",
    "file": "trusted-base/sources/lean4-470d5ce-level/excerpt-5.txt",
    "sha256": "2320fc092e1b4dacf6a9f630bc6721b15ddb5ac7bfa8f3939f675d7f92d24650",
    "start": 3609,
    "end": 3732,
    "quote": "extern \"C\" LEAN_EXPORT uint8 lean_level_eq(object * l1, object * l2) {\n    return TO_REF(level, l1) == TO_REF(level, l2);\n}",
    "note": "level.cpp 156-158: operator== is exported as lean_level_eq, which Lean's Level.beq binds; the FFI path of tests/LevelDataDiff.lean."
  },
  {
    "id": "K207",
    "source": "lean4-470d5ce-level",
    "file": "trusted-base/sources/lean4-470d5ce-level/excerpt-5.txt",
    "sha256": "2320fc092e1b4dacf6a9f630bc6721b15ddb5ac7bfa8f3939f675d7f92d24650",
    "start": 4181,
    "end": 4693,
    "quote": "bool is_lt(level const & a, level const & b, bool use_hash) {\n    if (is_eqp(a, b))              return false;\n    unsigned da = get_depth(a);\n    unsigned db = get_depth(b);\n    if (da < db)                   return true;\n    if (da > db)                   return false;\n    if (kind(a) != kind(b))        return kind(a) < kind(b);\n    if (use_hash) {\n        if (hash(a) < hash(b))         return true;\n        if (hash(a) > hash(b))         return false;\n    }\n    if (a == b)                    return false;",
    "note": "level.cpp 189-200: is_lt compares pointer, depth, kind and (with use_hash) hash before the structure. Mirrored as isLt; proved a strict total order (isLt_irrefl, isLt_trans, isLt_total)."
  },
  {
    "id": "K208",
    "source": "lean4-470d5ce-level",
    "file": "trusted-base/sources/lean4-470d5ce-level/excerpt-5.txt",
    "sha256": "2320fc092e1b4dacf6a9f630bc6721b15ddb5ac7bfa8f3939f675d7f92d24650",
    "start": 4887,
    "end": 5197,
    "quote": "case level_kind::Max: case level_kind::IMax:\n        if (level_lhs(a) != level_lhs(b))\n            return is_lt(level_lhs(a), level_lhs(b), use_hash);\n        else\n            return is_lt(level_rhs(a), level_rhs(b), use_hash);\n    case level_kind::Succ:\n        return is_lt(succ_of(a), succ_of(b), use_hash);",
    "note": "level.cpp 206-212: is_lt recursion on the children, left first."
  },
  {
    "id": "K209",
    "source": "lean4-470d5ce-level",
    "file": "trusted-base/sources/lean4-470d5ce-level/excerpt-5.txt",
    "sha256": "2320fc092e1b4dacf6a9f630bc6721b15ddb5ac7bfa8f3939f675d7f92d24650",
    "start": 5249,
    "end": 5543,
    "quote": "bool is_lt(levels const & as, levels const & bs, bool use_hash) {\n    if (is_nil(as))\n        return !is_nil(bs);\n    if (is_nil(bs))\n        return false;\n    if (car(as) == car(bs))\n        return is_lt(cdr(as), cdr(bs), use_hash);\n    else\n        return is_lt(car(as), car(bs), use_hash);\n}",
    "note": "level.cpp 217-226: is_lt on lists of levels. Mirrored as isLtList; proved a strict total order."
  },
  {
    "id": "K210",
    "source": "lean4-470d5ce-level",
    "file": "trusted-base/sources/lean4-470d5ce-level/excerpt-5.txt",
    "sha256": "2320fc092e1b4dacf6a9f630bc6721b15ddb5ac7bfa8f3939f675d7f92d24650",
    "start": 2086,
    "end": 2146,
    "quote": "bool is_one(level const & l) { return l == mk_level_one(); }",
    "note": "level.cpp 110: is_one, used by mk_imax, is operator== against succ zero. Mirrored in mkImaxC."
  },
  {
    "id": "K211",
    "source": "lean4-470d5ce-Level_lean",
    "file": "trusted-base/sources/lean4-470d5ce-Level_lean/excerpt-2.txt",
    "sha256": "fc1e7f19d55fd99d824842a3c7c0f90b18770e80a993a09f544d3740c41217b8",
    "start": 220,
    "end": 290,
    "quote": "def Level.Data.hash (c : Level.Data) : UInt64 :=\n  c.toUInt32.toUInt64",
    "note": "Level.lean 34-35: the cached hash is the low 32 bits. Mirrored as dHash."
  },
  {
    "id": "K212",
    "source": "lean4-470d5ce-Level_lean",
    "file": "trusted-base/sources/lean4-470d5ce-Level_lean/excerpt-2.txt",
    "sha256": "fc1e7f19d55fd99d824842a3c7c0f90b18770e80a993a09f544d3740c41217b8",
    "start": 355,
    "end": 604,
    "quote": "def Level.Data.depth (c : Level.Data) : UInt32 :=\n  (c.shiftRight 40).toUInt32\n\ndef Level.Data.hasMVar (c : Level.Data) : Bool :=\n  ((c.shiftRight 32).land 1) == 1\n\ndef Level.Data.hasParam (c : Level.Data) : Bool :=\n  ((c.shiftRight 33).land 1) == 1",
    "note": "Level.lean 40-47: depth from bit 40, hasMVar at bit 32, hasParam at bit 33. Mirrored as dDepth, dHasMVar, dHasParam."
  },
  {
    "id": "K213",
    "source": "lean4-470d5ce-Level_lean",
    "file": "trusted-base/sources/lean4-470d5ce-Level_lean/excerpt-2.txt",
    "sha256": "fc1e7f19d55fd99d824842a3c7c0f90b18770e80a993a09f544d3740c41217b8",
    "start": 606,
    "end": 736,
    "quote": "@[extern \"lean_level_mk_data\"]\nopaque Level.mkData (h : UInt64) (depth : Nat := 0) (hasMVar hasParam : Bool := false) : Level.Data",
    "note": "Level.lean 49-50: the packing is the C++ lean_level_mk_data (K202)."
  },
  {
    "id": "K214",
    "source": "lean4-470d5ce-Level_lean",
    "file": "trusted-base/sources/lean4-470d5ce-Level_lean/excerpt-2.txt",
    "sha256": "fc1e7f19d55fd99d824842a3c7c0f90b18770e80a993a09f544d3740c41217b8",
    "start": 1185,
    "end": 1935,
    "quote": "@[computed_field] data : Level → Data\n    | .zero => mkData 2221 0 false false\n    | .mvar mvarId => mkData (mixHash 2237 <| hash mvarId) 0 true false\n    | .param name => mkData (mixHash 2239 <| hash name) 0 false true\n    | .succ u => mkData (mixHash 2243 <| u.data.hash) (u.data.depth.toNat + 1) u.data.hasMVar u.data.hasParam\n    | .max u v => mkData (mixHash 2251 <| mixHash (u.data.hash) (v.data.hash)) (Nat.max u.data.depth.toNat v.data.depth.toNat + 1)\n       (u.data.hasMVar || v.data.hasMVar) (u.data.hasParam || v.data.hasParam)\n    | .imax u v => mkData (mixHash 2267 <| mixHash (u.data.hash) (v.data.hash)) (Nat.max u.data.depth.toNat v.data.depth.toNat + 1)\n       (u.data.hasMVar || v.data.hasMVar) (u.data.hasParam || v.data.hasParam)",
    "note": "Level.lean 98-106: the computed field, set by every constructor. Mirrored as data; flags proved exact (hasParam_data, hasMVar_data), depth exact below the panic bound (depth_data, panics_iff)."
  },
  {
    "id": "K215",
    "source": "lean4-470d5ce-Level_lean",
    "file": "trusted-base/sources/lean4-470d5ce-Level_lean/excerpt-2.txt",
    "sha256": "fc1e7f19d55fd99d824842a3c7c0f90b18770e80a993a09f544d3740c41217b8",
    "start": 2240,
    "end": 2538,
    "quote": "@[export lean_level_hash] def hashEx (u : Level) : UInt32 := hash u |>.toUInt32\n@[export lean_level_has_mvar] def hasMVarEx : Level → Bool := hasMVar\n@[export lean_level_has_param] def hasParamEx : Level → Bool := hasParam\n@[export lean_level_depth] def depthEx (u : Level) : UInt32 := u.data.depth",
    "note": "Level.lean 126-129: the accessors the C++ declares extern (K200)."
  },
  {
    "id": "K216",
    "source": "lean4-470d5ce-Level_lean",
    "file": "trusted-base/sources/lean4-470d5ce-Level_lean/excerpt-2.txt",
    "sha256": "fc1e7f19d55fd99d824842a3c7c0f90b18770e80a993a09f544d3740c41217b8",
    "start": 2987,
    "end": 3144,
    "quote": "@[export lean_level_mk_zero] def mkLevelZeroEx : Unit → Level := fun _ => .zero\n@[export lean_level_mk_succ] def mkLevelSuccEx : Level → Level := mkLevelSucc",
    "note": "Level.lean 156-157: the C++ builds levels through the Lean constructors, so every kernel level carries the computed field."
  },
  {
    "id": "K217",
    "source": "lean4-470d5ce-Level_lean",
    "file": "trusted-base/sources/lean4-470d5ce-Level_lean/excerpt-2.txt",
    "sha256": "fc1e7f19d55fd99d824842a3c7c0f90b18770e80a993a09f544d3740c41217b8",
    "start": 3593,
    "end": 3676,
    "quote": "@[extern \"lean_level_eq\"]\nprotected opaque beq (a : @& Level) (b : @& Level) : Bool",
    "note": "Level.lean 255-256: Level.beq is the C++ operator== (K206)."
  },
  {
    "id": "K218",
    "source": "lean4-470d5ce-level_h",
    "file": "trusted-base/sources/lean4-470d5ce-level_h/excerpt.txt",
    "sha256": "1d3062d57671553355d7585eb9b8fc70b60417edb5ae5162198ecd51a868ca70",
    "start": 220,
    "end": 281,
    "quote": "enum class level_kind { Zero, Succ, Max, IMax, Param, MVar };",
    "note": "level.h 31: the kind order used by operator== and is_lt. Mirrored as kindM."
  },
  {
    "id": "K219",
    "source": "lean4-470d5ce-level_h",
    "file": "trusted-base/sources/lean4-470d5ce-level_h/excerpt.txt",
    "sha256": "1d3062d57671553355d7585eb9b8fc70b60417edb5ae5162198ecd51a868ca70",
    "start": 730,
    "end": 817,
    "quote": "friend bool is_eqp(level const & l1, level const & l2) { return l1.raw() == l2.raw(); }",
    "note": "level.h 51: pointer equality, an oracle in the mirrors (EqpSoundM)."
  },
  {
    "id": "K220",
    "source": "lean4-470d5ce-level_h",
    "file": "trusted-base/sources/lean4-470d5ce-level_h/excerpt.txt",
    "sha256": "1d3062d57671553355d7585eb9b8fc70b60417edb5ae5162198ecd51a868ca70",
    "start": 1266,
    "end": 1612,
    "quote": "/** \\brief An arbitrary (monotonic) total order on universe level terms. */\nbool is_lt(level const & l1, level const & l2, bool use_hash);\nbool is_lt(levels const & as, levels const & bs, bool use_hash);\nstruct level_quick_cmp { int operator()(level const & l1, level const & l2) const { return is_lt(l1, l2, true) ? -1 : (l1 == l2 ? 0 : 1); } };",
    "note": "level.h 157-161: is_lt is declared a total order; no function in src/kernel calls it or level_quick_cmp at the pin."
  },
  {
    "id": "K230",
    "source": "lean4-470d5ce-expr",
    "file": "trusted-base/sources/lean4-470d5ce-expr/excerpt.txt",
    "sha256": "c7434d3836aff93a74572cc2407ac13fa9632088b194167972f446382cec7718",
    "start": 220,
    "end": 353,
    "quote": "extern \"C\" uint8 lean_expr_has_fvar(obj_arg e);\nbool has_fvar_core(expr const & e) {\n    return lean_expr_has_fvar(e.to_obj_arg());\n}",
    "note": "expr.cpp 86-89: the C++ reads has_fvar through a function exported from Lean, not computed in C++ (the assertion in expr.h compares the two)."
  },
  {
    "id": "K231",
    "source": "lean4-470d5ce-expr",
    "file": "trusted-base/sources/lean4-470d5ce-expr/excerpt.txt",
    "sha256": "c7434d3836aff93a74572cc2407ac13fa9632088b194167972f446382cec7718",
    "start": 653,
    "end": 959,
    "quote": "extern \"C\" uint8 lean_expr_has_level_param(obj_arg e);\nbool has_univ_param(expr const & e) { return lean_expr_has_level_param(e.to_obj_arg()); }\n\nextern \"C\" unsigned lean_expr_loose_bvar_range(object * e);\nunsigned get_loose_bvar_range(expr const & e) { return lean_expr_loose_bvar_range(e.to_obj_arg()); }",
    "note": "expr.cpp 99-103: has_univ_param and get_loose_bvar_range read the cached field through exports. Mirrored as dHasLevelParam, dRange (Formalization/Kernel/ExprData.lean)."
  },
  {
    "id": "K232",
    "source": "lean4-470d5ce-expr",
    "file": "trusted-base/sources/lean4-470d5ce-expr/excerpt.txt",
    "sha256": "c7434d3836aff93a74572cc2407ac13fa9632088b194167972f446382cec7718",
    "start": 1157,
    "end": 1670,
    "quote": "if (approxDepth > 255) approxDepth = 255;\n    if (!is_scalar(bvarRange)) lean_internal_panic(\"too many bound variables\");\n    size_t range = unbox(bvarRange);\n    if (range > 1048575) lean_internal_panic(\"too many bound variables\");\n    uint32_t r = range;\n    uint32_t h = hash;\n    return ((uint64_t) h) + (((uint64_t) approxDepth) << 32) + (((uint64_t) hasFVar) << 40)\n    + (((uint64_t) hasExprMVar) << 41) + (((uint64_t) hasLevelMVar) << 42) + (((uint64_t) hasLevelParam) << 43)\n    + (((uint64_t) r) << 44);",
    "note": "expr.cpp 106-114: lean_expr_mk_data packs the word, clamps the depth and panics on the range. Mirrored as mkData, clamp, maxRange, Panics; proved lossless (dHash_mkData and the rest) and panicking exactly at index 1048575 (panics_iff)."
  },
  {
    "id": "K233",
    "source": "lean4-470d5ce-expr",
    "file": "trusted-base/sources/lean4-470d5ce-expr/excerpt.txt",
    "sha256": "c7434d3836aff93a74572cc2407ac13fa9632088b194167972f446382cec7718",
    "start": 1674,
    "end": 1821,
    "quote": "inline uint16_t get_approx_depth(uint64_t data) { return (data >> 32) & 255; }\ninline uint32_t get_bvar_range(uint64_t data) { return data >> 44; }",
    "note": "expr.cpp 117-118: the readers lean_expr_mk_app_data uses. Mirrored as dDepth and dRange."
  },
  {
    "id": "K234",
    "source": "lean4-470d5ce-expr",
    "file": "trusted-base/sources/lean4-470d5ce-expr/excerpt.txt",
    "sha256": "c7434d3836aff93a74572cc2407ac13fa9632088b194167972f446382cec7718",
    "start": 1913,
    "end": 2264,
    "quote": "uint16_t depth = std::max(get_approx_depth(fData), get_approx_depth(aData)) + 1;\n  if (depth > 255) depth = 255;\n  uint32_t range = std::max(get_bvar_range(fData), get_bvar_range(aData));\n  uint32_t h = hash(fData, aData);\n  return ((fData | aData) & (((uint64_t) 15) << 40)) | ((uint64_t) h) | (((uint64_t) depth) << 32) | (((uint64_t) range) << 44);",
    "note": "expr.cpp 121-125: lean_expr_mk_app_data combines the children's whole words with | and &. Mirrored as mkAppData; read back by dHash_mkAppData, dHasFVar_mkAppData and the rest."
  },
  {
    "id": "K235",
    "source": "lean4-470d5ce-expr",
    "file": "trusted-base/sources/lean4-470d5ce-expr/excerpt.txt",
    "sha256": "c7434d3836aff93a74572cc2407ac13fa9632088b194167972f446382cec7718",
    "start": 2713,
    "end": 2842,
    "quote": "expr lift_loose_bvars(expr const & e, unsigned s, unsigned d) {\n    if (d == 0 || s >= get_loose_bvar_range(e))\n        return e;",
    "note": "expr.cpp 448-450: lift_loose_bvars exits early on the cached range. Justified by liftLoose_of_lbr."
  },
  {
    "id": "K236",
    "source": "lean4-470d5ce-expr_h",
    "file": "trusted-base/sources/lean4-470d5ce-expr_h/excerpt-2.txt",
    "sha256": "f9890a4e05a7530b1792efab5c12dd57512941693a7e730f057b67f7b5407c63",
    "start": 220,
    "end": 351,
    "quote": "inline uint64_t get_data(expr const & e) {\n    return lean_ctor_get_uint64(e.raw(), lean_ctor_num_objs(e.raw())*sizeof(object*));\n}",
    "note": "expr.h 126-128: get_data reads the stored word of the Lean object, the computed field Expr.data."
  },
  {
    "id": "K237",
    "source": "lean4-470d5ce-expr_h",
    "file": "trusted-base/sources/lean4-470d5ce-expr_h/excerpt-2.txt",
    "sha256": "f9890a4e05a7530b1792efab5c12dd57512941693a7e730f057b67f7b5407c63",
    "start": 429,
    "end": 520,
    "quote": "inline unsigned hash(expr const & e) {\n    unsigned r = static_cast<unsigned>(get_data(e));",
    "note": "expr.h 131-132: the hash is the low 32 bits of the word. Mirrored as dHash."
  },
  {
    "id": "K238",
    "source": "lean4-470d5ce-expr_h",
    "file": "trusted-base/sources/lean4-470d5ce-expr_h/excerpt-2.txt",
    "sha256": "f9890a4e05a7530b1792efab5c12dd57512941693a7e730f057b67f7b5407c63",
    "start": 1132,
    "end": 1215,
    "quote": "inline bool has_fvar(expr const & e) {\n    bool r = ((get_data(e) >> 40) & 1) == 1;",
    "note": "expr.h 152-153: has_fvar reads bit 40. Mirrored as dHasFVar; exact by hasFVar_data and occFVar_iff."
  },
  {
    "id": "K239",
    "source": "lean4-470d5ce-expr_h",
    "file": "trusted-base/sources/lean4-470d5ce-expr_h/excerpt-2.txt",
    "sha256": "f9890a4e05a7530b1792efab5c12dd57512941693a7e730f057b67f7b5407c63",
    "start": 969,
    "end": 1054,
    "quote": "inline bool has_mvar(expr const & e) { return has_expr_mvar(e) || has_univ_mvar(e); }",
    "note": "expr.h 149: has_mvar is the or of bits 41 and 42, the test check_no_metavar uses. Mirrored in checkNoMVarNoFVar."
  },
  {
    "id": "K240",
    "source": "lean4-470d5ce-expr_h",
    "file": "trusted-base/sources/lean4-470d5ce-expr_h/excerpt-2.txt",
    "sha256": "f9890a4e05a7530b1792efab5c12dd57512941693a7e730f057b67f7b5407c63",
    "start": 1664,
    "end": 1747,
    "quote": "inline bool has_loose_bvars(expr const & e) { return get_loose_bvar_range(e) > 0; }",
    "note": "expr.h 316: has_loose_bvars is the range test. Exact by lbr_spec and range_data."
  },
  {
    "id": "K241",
    "source": "lean4-470d5ce-expr_eq_fn",
    "file": "trusted-base/sources/lean4-470d5ce-expr_eq_fn/excerpt.txt",
    "sha256": "9cc14cf0c1d523a69762562e8ca2517744aa36ea7578a1d30b51cfa45a26fcd0",
    "start": 220,
    "end": 536,
    "quote": "if (!is_shared(a) || !is_shared(b))\n            return false;\n        if (!m_cache)\n            m_cache = new cache();\n        std::pair<lean_object *, lean_object *> key(a.raw(), b.raw());\n        if (m_cache->find(key) != m_cache->end())\n            return true;\n        m_cache->insert(key);\n        return false;",
    "note": "expr_eq_fn.cpp 34-42: the pointer-pair cache answers true on any pair seen before, including one still being compared. Mirrored by the oracles shared and hit of EqOracles; sound by the invariant in spec_all."
  },
  {
    "id": "K242",
    "source": "lean4-470d5ce-expr_eq_fn",
    "file": "trusted-base/sources/lean4-470d5ce-expr_eq_fn/excerpt.txt",
    "sha256": "9cc14cf0c1d523a69762562e8ca2517744aa36ea7578a1d30b51cfa45a26fcd0",
    "start": 619,
    "end": 756,
    "quote": "if (is_eqp(a, b))          return true;\n        if (hash(a) != hash(b))    return false;\n        if (a.kind() != b.kind())  return false;",
    "note": "expr_eq_fn.cpp 45-47: pointer, hash and kind shortcuts. Mirrored in eqApply; hashSound_data shows the hash shortcut only answers false on unequal terms."
  },
  {
    "id": "K243",
    "source": "lean4-470d5ce-expr_eq_fn",
    "file": "trusted-base/sources/lean4-470d5ce-expr_eq_fn/excerpt.txt",
    "sha256": "9cc14cf0c1d523a69762562e8ca2517744aa36ea7578a1d30b51cfa45a26fcd0",
    "start": 1162,
    "end": 1230,
    "quote": "if (!root && check_cache(a, b)) {\n            return true;\n        }",
    "note": "expr_eq_fn.cpp 56-58: the cache is not consulted at the root, and only for compound kinds."
  },
  {
    "id": "K244",
    "source": "lean4-470d5ce-expr_eq_fn",
    "file": "trusted-base/sources/lean4-470d5ce-expr_eq_fn/excerpt.txt",
    "sha256": "9cc14cf0c1d523a69762562e8ca2517744aa36ea7578a1d30b51cfa45a26fcd0",
    "start": 1679,
    "end": 2211,
    "quote": "case expr_kind::App: {\n            if (!apply(app_arg(a), app_arg(b))) return false;\n            expr const * curr_a = &app_fn(a);\n            expr const * curr_b = &app_fn(b);\n            while (true) {\n                if (!is_app(*curr_a)) break;\n                if (!is_app(*curr_b)) return false;\n                if (!apply(app_arg(*curr_a), app_arg(*curr_b))) return false;\n                curr_a = &app_fn(*curr_a);\n                curr_b = &app_fn(*curr_b);\n            }\n            return apply(*curr_a, *curr_b);\n        }",
    "note": "expr_eq_fn.cpp 85-97: the application loop. Mirrored as eqLoop."
  },
  {
    "id": "K245",
    "source": "lean4-470d5ce-expr_eq_fn",
    "file": "trusted-base/sources/lean4-470d5ce-expr_eq_fn/excerpt.txt",
    "sha256": "9cc14cf0c1d523a69762562e8ca2517744aa36ea7578a1d30b51cfa45a26fcd0",
    "start": 2362,
    "end": 2558,
    "quote": "apply(binding_body(a), binding_body(b)) &&\n                (!CompareBinderInfo || binding_name(a) == binding_name(b)) &&\n                (!CompareBinderInfo || binding_info(a) == binding_info(b));",
    "note": "expr_eq_fn.cpp 101-103: binder names and binder information are compared only by is_bi_equal. Proved: isEqual_iff (equality after erase), isBiEqual_iff (equality)."
  },
  {
    "id": "K246",
    "source": "lean4-470d5ce-expr_eq_fn",
    "file": "trusted-base/sources/lean4-470d5ce-expr_eq_fn/excerpt.txt",
    "sha256": "9cc14cf0c1d523a69762562e8ca2517744aa36ea7578a1d30b51cfa45a26fcd0",
    "start": 3007,
    "end": 3145,
    "quote": "extern \"C\" LEAN_EXPORT uint8 lean_expr_eqv(b_obj_arg a, b_obj_arg b) {\n    return expr_eq_fn<false>()(TO_REF(expr, a), TO_REF(expr, b));\n}",
    "note": "expr_eq_fn.cpp 130-132: Expr.eqv is is_equal, the entry tests/ExprDataDiff.lean calls."
  },
  {
    "id": "K247",
    "source": "lean4-470d5ce-Expr_lean",
    "file": "trusted-base/sources/lean4-470d5ce-Expr_lean/excerpt.txt",
    "sha256": "f1d732daa872a292763243204372a39f3b64dab670fbace07c03e96d0356e9d4",
    "start": 220,
    "end": 288,
    "quote": "def Expr.Data.hash (c : Expr.Data) : UInt64 :=\n  c.toUInt32.toUInt64",
    "note": "Expr.lean 137-138: the hash accessor. Mirrored as dHash."
  },
  {
    "id": "K248",
    "source": "lean4-470d5ce-Expr_lean",
    "file": "trusted-base/sources/lean4-470d5ce-Expr_lean/excerpt.txt",
    "sha256": "f1d732daa872a292763243204372a39f3b64dab670fbace07c03e96d0356e9d4",
    "start": 446,
    "end": 614,
    "quote": "def Expr.Data.looseBVarRange (c : Expr.Data) : UInt32 :=\n  (c.shiftRight 44).toUInt32\n\ndef Expr.Data.hasFVar (c : Expr.Data) : Bool :=\n  ((c.shiftRight 40).land 1) == 1",
    "note": "Expr.lean 146-150: the range and has_fvar accessors. Mirrored as dRange, dHasFVar."
  },
  {
    "id": "K249",
    "source": "lean4-470d5ce-Expr_lean",
    "file": "trusted-base/sources/lean4-470d5ce-Expr_lean/excerpt.txt",
    "sha256": "f1d732daa872a292763243204372a39f3b64dab670fbace07c03e96d0356e9d4",
    "start": 1063,
    "end": 1257,
    "quote": "| .const n lvls => mkData (mixHash 5 <| mixHash (hash n) (hash lvls)) 0 0 false false (lvls.any Level.hasMVar) (lvls.any Level.hasParam)\n    | .bvar idx => mkData (mixHash 7 <| hash idx) (idx+1)",
    "note": "Expr.lean 473-474: the computed field for constants and bound variables; the level flags come from the cached level flags (TB-K-LEVELDATA). Mirrored as data."
  },
  {
    "id": "K250",
    "source": "lean4-470d5ce-Expr_lean",
    "file": "trusted-base/sources/lean4-470d5ce-Expr_lean/excerpt.txt",
    "sha256": "f1d732daa872a292763243204372a39f3b64dab670fbace07c03e96d0356e9d4",
    "start": 1706,
    "end": 1743,
    "quote": "| .app f a => mkAppData f.data a.data",
    "note": "Expr.lean 485: applications go through lean_expr_mk_app_data."
  },
  {
    "id": "K251",
    "source": "lean4-470d5ce-Expr_lean",
    "file": "trusted-base/sources/lean4-470d5ce-Expr_lean/excerpt.txt",
    "sha256": "f1d732daa872a292763243204372a39f3b64dab670fbace07c03e96d0356e9d4",
    "start": 1933,
    "end": 2227,
    "quote": "(max t.data.looseBVarRange.toNat (b.data.looseBVarRange.toNat - 1))\n        d\n        (t.data.hasFVar || b.data.hasFVar)\n        (t.data.hasExprMVar || b.data.hasExprMVar)\n        (t.data.hasLevelMVar || b.data.hasLevelMVar)\n        (t.data.hasLevelParam || b.data.hasLevelParam)\n    | .forallE",
    "note": "Expr.lean 489-495: a binder lowers the body's range by one and ors the flags. Mirrored as data; range exact by range_data."
  },
  {
    "id": "K252",
    "source": "lean4-470d5ce-Expr_lean",
    "file": "trusted-base/sources/lean4-470d5ce-Expr_lean/excerpt.txt",
    "sha256": "f1d732daa872a292763243204372a39f3b64dab670fbace07c03e96d0356e9d4",
    "start": 2676,
    "end": 2803,
    "quote": "@[export lean_expr_hash] def hashEx : Expr → UInt64 := hash\n@[export lean_expr_has_fvar] def hasFVarEx : Expr → Bool := hasFVar",
    "note": "Expr.lean 607-608: the exports the C++ calls (K230)."
  },
  {
    "id": "K253",
    "source": "lean4-470d5ce-environment",
    "file": "trusted-base/sources/lean4-470d5ce-environment/excerpt-4.txt",
    "sha256": "f7c572ee57378ea13242c8afa37c9233af3547c6411a3c5b5b0ca5d1b672ed23",
    "start": 220,
    "end": 565,
    "quote": "static void check_no_metavar(environment const & env, name const & n, expr const & e) {\n    if (has_metavar(e))\n        throw declaration_has_metavars_exception(env, n, e);\n}\n\nstatic void check_no_fvar(environment const & env, name const & n, expr const & e) {\n    if (has_fvar(e))\n        throw declaration_has_free_vars_exception(env, n, e);\n}",
    "note": "environment.cpp 87-95: the closure check the CVE-2026-72711 fix added to add_opaque reads only the cached flags. Mirrored as checkNoMVarNoFVar; exact by checkNoMVarNoFVar_iff; consequence check_instantiateRevFV."
  },
  {
    "id": "K254",
    "source": "lean4-470d5ce-instantiate",
    "file": "trusted-base/sources/lean4-470d5ce-instantiate/excerpt-2.txt",
    "sha256": "17fdd4bdda987dda595c151b0ce9b944e43fa2b58bb2acd6b9e1fdab7bf85dd5",
    "start": 220,
    "end": 364,
    "quote": "expr instantiate(expr const & a, unsigned s, unsigned n, expr const * subst) {\n    if (s >= get_loose_bvar_range(a) || n == 0)\n        return a;",
    "note": "instantiate.cpp 15-17: instantiate exits early on the cached range. Justified by instantiate1_of_lbr and instantiateRevFV_of_lbr."
  },
  {
    "id": "K255",
    "source": "lean4-470d5ce-inductive",
    "file": "trusted-base/sources/lean4-470d5ce-inductive/excerpt-3.txt",
    "sha256": "4058ed85461f15c7a94e5ca1f5b57fb095528d62e42ca83339acbd9940c78295",
    "start": 879,
    "end": 964,
    "quote": "if (!(is_geq(m_result_level, sort_level(s)) || normalizes_to_zero(m_result_level))) {",
    "note": "inductive.cpp 482: the field-universe test. Mirrored as fieldLevelOk (Formalization/Kernel/InductiveElim.lean); sound by fieldLevelOk_sound; agrees with the kernel on 4630 declarations (tests/InductiveGateDiff.lean)."
  },
  {
    "id": "K256",
    "source": "lean4-470d5ce-inductive",
    "file": "trusted-base/sources/lean4-470d5ce-inductive/excerpt-3.txt",
    "sha256": "4058ed85461f15c7a94e5ca1f5b57fb095528d62e42ca83339acbd9940c78295",
    "start": 1413,
    "end": 1561,
    "quote": "if (m_ind_types.size() > 1) {\n            /* Mutually recursive inductive predicates only eliminate into Prop. */\n            return true;\n        }",
    "note": "inductive.cpp 529-532: elim_only_at_universe_zero refuses large elimination to mutual predicates. Mirrored as elimOnlyAtZero; exact by elimOnlyAtZero_eq_false_iff."
  },
  {
    "id": "K257",
    "source": "lean4-470d5ce-inductive",
    "file": "trusted-base/sources/lean4-470d5ce-inductive/excerpt-3.txt",
    "sha256": "4058ed85461f15c7a94e5ca1f5b57fb095528d62e42ca83339acbd9940c78295",
    "start": 2010,
    "end": 2254,
    "quote": "m_ind_types.size() == 1 &&              /* It is not a mutual declaration (for simplicity, we don't gain anything by supporting K in mutual declarations. */\n            normalizes_to_zero(m_result_level) &&   /* It is an inductive predicate. */",
    "note": "inductive.cpp 599-600: the K target uses normalizes_to_zero, not the syntactic is_zero (the differential test distinguishes them). Mirrored as kTarget; exact by kTarget_iff."
  },
  {
    "id": "K258",
    "source": "lean4-470d5ce-inductive",
    "file": "trusted-base/sources/lean4-470d5ce-inductive/excerpt-3.txt",
    "sha256": "4058ed85461f15c7a94e5ca1f5b57fb095528d62e42ca83339acbd9940c78295",
    "start": 220,
    "end": 430,
    "quote": "bool ok = args.size() == nparams && offset >= nparams && const_levels(fn) == lvls;\n                    for (unsigned i = 0; ok && i < nparams; i++)\n                        ok = is_bvar(args[i], offset - 1 - i);",
    "note": "inductive.cpp 153-155: the uniform-parameter test, mirrored with isBVarAt as is_bvar(e, i) (Formalization/Kernel/InductiveUniform.lean)."
  },
  {
    "id": "K270",
    "source": "lean4-470d5ce-type_checker",
    "file": "trusted-base/sources/lean4-470d5ce-type_checker/excerpt-natlit.txt",
    "sha256": "d8ad638971ec7662c246a8c7f7a5badc5417edcb8257abd985ccb7c5ef50d7e6",
    "start": 220,
    "end": 282,
    "quote": "static const size_t LEAN_NAT_MAX_SIZE_DEFAULT = 128*1024*1024;",
    "note": "type_checker.cpp 36: the default limit M, 128 MiB (NatLit.lean, M)."
  },
  {
    "id": "K271",
    "source": "lean4-470d5ce-type_checker",
    "file": "trusted-base/sources/lean4-470d5ce-type_checker/excerpt-natlit.txt",
    "sha256": "d8ad638971ec7662c246a8c7f7a5badc5417edcb8257abd985ccb7c5ef50d7e6",
    "start": 731,
    "end": 838,
    "quote": "static void check_nat_size(environment const & env, size_t num_bytes) {\n    if (num_bytes > g_nat_max_size)",
    "note": "check_nat_size: an exception when the byte count exceeds M (Out.exc)."
  },
  {
    "id": "K272",
    "source": "lean4-470d5ce-type_checker",
    "file": "trusted-base/sources/lean4-470d5ce-type_checker/excerpt-natlit.txt",
    "sha256": "d8ad638971ec7662c246a8c7f7a5badc5417edcb8257abd985ccb7c5ef50d7e6",
    "start": 1287,
    "end": 1426,
    "quote": "if (count > static_cast<unsigned long>(UINT_MAX))\n        throw kernel_exception(env, sstream() << \"the kernel refused to evaluate `\" << op",
    "note": "get_count_arg: an exponent or shift above UINT_MAX raises (reducePow, reduceShiftLeft, uintObj)."
  },
  {
    "id": "K273",
    "source": "lean4-470d5ce-type_checker",
    "file": "trusted-base/sources/lean4-470d5ce-type_checker/excerpt-natlit.txt",
    "sha256": "d8ad638971ec7662c246a8c7f7a5badc5417edcb8257abd985ccb7c5ef50d7e6",
    "start": 1759,
    "end": 1886,
    "quote": "if (is_nat_lit(e))\n        check_nat_size(env(), nat_size_in_bytes(lit_value(e).get_nat()));\n    return lit_type(lit_value(e));",
    "note": "infer_lit: literals entering the kernel are bounded by M (inferLit; #14849)."
  },
  {
    "id": "K274",
    "source": "lean4-470d5ce-type_checker",
    "file": "trusted-base/sources/lean4-470d5ce-type_checker/excerpt-natlit.txt",
    "sha256": "d8ad638971ec7662c246a8c7f7a5badc5417edcb8257abd985ccb7c5ef50d7e6",
    "start": 2335,
    "end": 2430,
    "quote": "static inline bool is_nat_lit_ext(expr const & e) { return e == *g_nat_zero || is_nat_lit(e); }",
    "note": "is_nat_lit_ext: a literal or the constant Nat.zero (litExt)."
  },
  {
    "id": "K275",
    "source": "lean4-470d5ce-type_checker",
    "file": "trusted-base/sources/lean4-470d5ce-type_checker/excerpt-natlit.txt",
    "sha256": "d8ad638971ec7662c246a8c7f7a5badc5417edcb8257abd985ccb7c5ef50d7e6",
    "start": 2879,
    "end": 2908,
    "quote": "nat r(f(v1.raw(), v2.raw()));",
    "note": "reduce_bin_nat_op: the runtime primitive on the two literal objects (reduceBin)."
  },
  {
    "id": "K276",
    "source": "lean4-470d5ce-type_checker",
    "file": "trusted-base/sources/lean4-470d5ce-type_checker/excerpt-natlit.txt",
    "sha256": "d8ad638971ec7662c246a8c7f7a5badc5417edcb8257abd985ccb7c5ef50d7e6",
    "start": 3119,
    "end": 3187,
    "quote": "if (check_size)\n        check_nat_size(env(), nat_size_in_bytes(r));",
    "note": "reduce_bin_nat_op: the size check after the result is computed, for add, sub and mul only (reduceBin, chk)."
  },
  {
    "id": "K277",
    "source": "lean4-470d5ce-type_checker",
    "file": "trusted-base/sources/lean4-470d5ce-type_checker/excerpt-natlit.txt",
    "sha256": "d8ad638971ec7662c246a8c7f7a5badc5417edcb8257abd985ccb7c5ef50d7e6",
    "start": 3636,
    "end": 3712,
    "quote": "if (base > nat(1) && k != 0 && nat_size_in_bytes(base) > g_nat_max_size / k)",
    "note": "reduce_pow: the size guard on the base (reducePow)."
  },
  {
    "id": "K278",
    "source": "lean4-470d5ce-type_checker",
    "file": "trusted-base/sources/lean4-470d5ce-type_checker/excerpt-natlit.txt",
    "sha256": "d8ad638971ec7662c246a8c7f7a5badc5417edcb8257abd985ccb7c5ef50d7e6",
    "start": 4161,
    "end": 4316,
    "quote": "if (!v.is_zero()) {\n        size_t k = get_count_arg(env(), shift, \"Nat.shiftLeft\");\n        check_nat_size(env(), nat_size_in_bytes(v) + k / 8 + 1);\n    }",
    "note": "reduce_shiftLeft: the estimate size(v) + k/8 + 1, which undercounts a carry into a new limb by up to 7 bytes (shiftLeft_overshoot)."
  },
  {
    "id": "K279",
    "source": "lean4-470d5ce-type_checker",
    "file": "trusted-base/sources/lean4-470d5ce-type_checker/excerpt-natlit.txt",
    "sha256": "d8ad638971ec7662c246a8c7f7a5badc5417edcb8257abd985ccb7c5ef50d7e6",
    "start": 4750,
    "end": 4836,
    "quote": "return f(v1.raw(), v2.raw()) ? some_expr(mk_bool_true()) : some_expr(mk_bool_false());",
    "note": "reduce_bin_nat_pred: Bool.true or Bool.false (reducePred)."
  },
  {
    "id": "K280",
    "source": "lean4-470d5ce-type_checker",
    "file": "trusted-base/sources/lean4-470d5ce-type_checker/excerpt-natlit.txt",
    "sha256": "d8ad638971ec7662c246a8c7f7a5badc5417edcb8257abd985ccb7c5ef50d7e6",
    "start": 5179,
    "end": 5251,
    "quote": "v = v + nat(1);\n            check_nat_size(env(), nat_size_in_bytes(v));",
    "note": "reduce_nat, Nat.succ: v + 1, then the size check (reduceSucc)."
  },
  {
    "id": "K281",
    "source": "lean4-470d5ce-type_checker",
    "file": "trusted-base/sources/lean4-470d5ce-type_checker/excerpt-natlit.txt",
    "sha256": "d8ad638971ec7662c246a8c7f7a5badc5417edcb8257abd985ccb7c5ef50d7e6",
    "start": 5442,
    "end": 5523,
    "quote": "if (f == *g_nat_add) return reduce_bin_nat_op(nat_add, e, /* check_size */ true);",
    "note": "reduce_nat: the two-argument dispatch begins with Nat.add (reduceNat2)."
  },
  {
    "id": "K282",
    "source": "lean4-470d5ce-type_checker",
    "file": "trusted-base/sources/lean4-470d5ce-type_checker/excerpt-natlit.txt",
    "sha256": "d8ad638971ec7662c246a8c7f7a5badc5417edcb8257abd985ccb7c5ef50d7e6",
    "start": 5972,
    "end": 6045,
    "quote": "if (f == *g_nat_shiftRight) return reduce_bin_nat_op(lean_nat_shiftr, e);",
    "note": "reduce_nat: the dispatch ends with Nat.shiftRight, through lean_nat_shiftr, unchecked (reduceShiftr)."
  },
  {
    "id": "K283",
    "source": "lean4-470d5ce-type_checker",
    "file": "trusted-base/sources/lean4-470d5ce-type_checker/excerpt-natlit.txt",
    "sha256": "d8ad638971ec7662c246a8c7f7a5badc5417edcb8257abd985ccb7c5ef50d7e6",
    "start": 6494,
    "end": 6556,
    "quote": "expr t1 = whnf_core(t);\n        if (auto v = reduce_nat(t1)) {",
    "note": "whnf: reduce_nat on every whnf_core result, so arguments that whnf to literals count (the whnf oracle)."
  },
  {
    "id": "K284",
    "source": "lean4-470d5ce-type_checker",
    "file": "trusted-base/sources/lean4-470d5ce-type_checker/excerpt-natlit.txt",
    "sha256": "d8ad638971ec7662c246a8c7f7a5badc5417edcb8257abd985ccb7c5ef50d7e6",
    "start": 7005,
    "end": 7158,
    "quote": "if (is_nat_lit(t)) {\n        nat val = lit_value(t).get_nat();\n        if (!val.is_zero()) {\n            return some_expr(mk_lit(literal(val - nat(1))));",
    "note": "is_nat_succ: the predecessor of a nonzero literal (isNatSucc)."
  },
  {
    "id": "K285",
    "source": "lean4-470d5ce-type_checker",
    "file": "trusted-base/sources/lean4-470d5ce-type_checker/excerpt-natlit.txt",
    "sha256": "d8ad638971ec7662c246a8c7f7a5badc5417edcb8257abd985ccb7c5ef50d7e6",
    "start": 7607,
    "end": 7680,
    "quote": "lbool r = is_def_eq_offset(t_n, s_n);\n        if (r != l_undef) return r;",
    "note": "lazy_delta_reduction: the offset rule runs before reduce_nat, so Nat.succ a = c never reaches the Nat.succ size check (tests/NatLitDiff.lean)."
  },
  {
    "id": "K286",
    "source": "lean4-470d5ce-type_checker",
    "file": "trusted-base/sources/lean4-470d5ce-type_checker/excerpt-natlit.txt",
    "sha256": "d8ad638971ec7662c246a8c7f7a5badc5417edcb8257abd985ccb7c5ef50d7e6",
    "start": 8129,
    "end": 8212,
    "quote": "g_nat_max_size = read_nat_size_env(\"LEAN_NAT_MAX_SIZE\", LEAN_NAT_MAX_SIZE_DEFAULT);",
    "note": "initialize_type_checker: M is read from LEAN_NAT_MAX_SIZE once at startup (tests/NatLitDiff.lean runs with 17)."
  },
  {
    "id": "K287",
    "source": "lean4-470d5ce-inductive",
    "file": "trusted-base/sources/lean4-470d5ce-inductive/excerpt-natlit.txt",
    "sha256": "14632e68c086160ce5ed9313ae262c2078a548cdc3779477458a527a6d51f617",
    "start": 220,
    "end": 334,
    "quote": "if (v == 0u)\n        return *g_nat_zero;\n    else\n        return mk_app(*g_nat_succ, mk_lit(literal(v - nat(1))));",
    "note": "nat_lit_to_constructor: Nat.zero or Nat.succ of the predecessor literal (natLitToConstructor)."
  },
  {
    "id": "K288",
    "source": "lean4-470d5ce-lean_h",
    "file": "trusted-base/sources/lean4-470d5ce-lean_h/excerpt-2.txt",
    "sha256": "84eb810a65ae246df8c4a8b8558f26c44589c60f74e4a2103dbd5cc2c6190b58",
    "start": 220,
    "end": 262,
    "quote": "#define LEAN_MAX_SMALL_NAT (SIZE_MAX >> 1)",
    "note": "LEAN_MAX_SMALL_NAT (maxSmall)."
  },
  {
    "id": "K289",
    "source": "lean4-470d5ce-lean_h",
    "file": "trusted-base/sources/lean4-470d5ce-lean_h/excerpt-2.txt",
    "sha256": "84eb810a65ae246df8c4a8b8558f26c44589c60f74e4a2103dbd5cc2c6190b58",
    "start": 711,
    "end": 769,
    "quote": "return lean_usize_to_nat(lean_unbox(a1) + lean_unbox(a2));",
    "note": "lean_nat_add fast path: word addition, then lean_usize_to_nat (natAdd)."
  },
  {
    "id": "K290",
    "source": "lean4-470d5ce-lean_h",
    "file": "trusted-base/sources/lean4-470d5ce-lean_h/excerpt-2.txt",
    "sha256": "84eb810a65ae246df8c4a8b8558f26c44589c60f74e4a2103dbd5cc2c6190b58",
    "start": 1218,
    "end": 1289,
    "quote": "size_t r  = n1*n2;\n        if (r <= LEAN_MAX_SMALL_NAT && r / n1 == n2)",
    "note": "lean_nat_mul fast path: wrapped product and the overflow test (natMul, mul_wrap_exact)."
  },
  {
    "id": "K291",
    "source": "lean4-470d5ce-lean_h",
    "file": "trusted-base/sources/lean4-470d5ce-lean_h/excerpt-2.txt",
    "sha256": "84eb810a65ae246df8c4a8b8558f26c44589c60f74e4a2103dbd5cc2c6190b58",
    "start": 1738,
    "end": 1789,
    "quote": "return (lean_object*)((size_t)(a1) & (size_t)(a2));",
    "note": "lean_nat_land fast path: & of the tagged words (natLand, land_tagged)."
  },
  {
    "id": "K292",
    "source": "lean4-470d5ce-lean_h",
    "file": "trusted-base/sources/lean4-470d5ce-lean_h/excerpt-2.txt",
    "sha256": "84eb810a65ae246df8c4a8b8558f26c44589c60f74e4a2103dbd5cc2c6190b58",
    "start": 2238,
    "end": 2287,
    "quote": "return lean_box(lean_unbox(a1) ^ lean_unbox(a2));",
    "note": "lean_nat_lxor fast path (natXor)."
  },
  {
    "id": "K293",
    "source": "lean4-470d5ce-lean_h",
    "file": "trusted-base/sources/lean4-470d5ce-lean_h/excerpt-2.txt",
    "sha256": "84eb810a65ae246df8c4a8b8558f26c44589c60f74e4a2103dbd5cc2c6190b58",
    "start": 2736,
    "end": 2786,
    "quote": "size_t r = (s2 < sizeof(size_t)*8) ? s1 >> s2 : 0;",
    "note": "lean_nat_shiftr fast path: 0 for a shift of at least the word width (natShiftr)."
  },
  {
    "id": "K294",
    "source": "lean4-470d5ce-object",
    "file": "trusted-base/sources/lean4-470d5ce-object/excerpt.txt",
    "sha256": "dd95e604e2da3d15ff7830812b995e1eb6e0dee512a3183184869e379b05e3c8",
    "start": 220,
    "end": 332,
    "quote": "static inline obj_res mpz_to_nat(mpz const & m) {\n    if (m.is_size_t() && m.get_size_t() <= LEAN_MAX_SMALL_NAT)",
    "note": "mpz_to_nat: normalizes to a scalar (mpzToNat; canon)."
  },
  {
    "id": "K295",
    "source": "lean4-470d5ce-object",
    "file": "trusted-base/sources/lean4-470d5ce-object/excerpt.txt",
    "sha256": "dd95e604e2da3d15ff7830812b995e1eb6e0dee512a3183184869e379b05e3c8",
    "start": 781,
    "end": 922,
    "quote": "if (mpz_value(a1) < mpz_value(a2))\n            return lean_box(0);\n        else\n            return mpz_to_nat(mpz_value(a1) - mpz_value(a2));",
    "note": "lean_nat_big_sub on two mpz: mpz_cmp, then mpz_sub (natSub)."
  },
  {
    "id": "K296",
    "source": "lean4-470d5ce-object",
    "file": "trusted-base/sources/lean4-470d5ce-object/excerpt.txt",
    "sha256": "dd95e604e2da3d15ff7830812b995e1eb6e0dee512a3183184869e379b05e3c8",
    "start": 1371,
    "end": 1489,
    "quote": "if (!lean_is_scalar(a2) || lean_unbox(a2) > UINT_MAX) {\n        lean_internal_panic(\"Nat.shiftl exponent is too big\");",
    "note": "lean_nat_shiftl: a shift above UINT_MAX panics, the pre-fix abort (natShiftl_panic, preFix_abort)."
  },
  {
    "id": "K297",
    "source": "lean4-470d5ce-object",
    "file": "trusted-base/sources/lean4-470d5ce-object/excerpt.txt",
    "sha256": "dd95e604e2da3d15ff7830812b995e1eb6e0dee512a3183184869e379b05e3c8",
    "start": 1938,
    "end": 2025,
    "quote": "if (a.log2() >= s) {\n            lean_internal_panic(\"Nat.shiftr exponent is too big\");",
    "note": "lean_nat_big_shiftr: the only panic reduce_nat can still reach (reduceNat_abort)."
  },
  {
    "id": "K298",
    "source": "lean4-470d5ce-object",
    "file": "trusted-base/sources/lean4-470d5ce-object/excerpt.txt",
    "sha256": "dd95e604e2da3d15ff7830812b995e1eb6e0dee512a3183184869e379b05e3c8",
    "start": 2474,
    "end": 2527,
    "quote": "return mpz_to_nat(mpz_value(a1).pow(lean_unbox(a2)));",
    "note": "lean_nat_pow: mpz_pow_ui (natPow)."
  },
  {
    "id": "K299",
    "source": "lean4-470d5ce-object",
    "file": "trusted-base/sources/lean4-470d5ce-object/excerpt.txt",
    "sha256": "dd95e604e2da3d15ff7830812b995e1eb6e0dee512a3183184869e379b05e3c8",
    "start": 2976,
    "end": 3029,
    "quote": "return mpz_to_nat(gcd(mpz_value(a1), mpz_value(a2)));",
    "note": "lean_nat_gcd: always through mpz_gcd, scalars included (natGcd)."
  },
  {
    "id": "K300",
    "source": "lean4-470d5ce-object",
    "file": "trusted-base/sources/lean4-470d5ce-object/excerpt.txt",
    "sha256": "dd95e604e2da3d15ff7830812b995e1eb6e0dee512a3183184869e379b05e3c8",
    "start": 3478,
    "end": 3514,
    "quote": "return mpz_value(a).size_in_bytes();",
    "note": "lean_nat_size_in_bytes: mpz_size limbs times the limb size (sizeBytes)."
  },
  {
    "id": "K301",
    "source": "lean4-470d5ce-mpz",
    "file": "trusted-base/sources/lean4-470d5ce-mpz/excerpt.txt",
    "sha256": "245d758442a4899fc030c1a208286512fe8aa04ac8a1437312fe1a6e6bcf1749",
    "start": 220,
    "end": 320,
    "quote": "mpz_mul_2exp(tmp.m_val, tmp.m_val, 32);\n    mpz_add(m_val, m_val, tmp.m_val);\n}\n\nmpz::mpz(int64 v) {",
    "note": "mpz(uint64): mpz_init_set_ui of both halves, mpz_mul_2exp, mpz_add (Gmp.ofU64)."
  },
  {
    "id": "K302",
    "source": "lean4-470d5ce-mpz",
    "file": "trusted-base/sources/lean4-470d5ce-mpz/excerpt.txt",
    "sha256": "245d758442a4899fc030c1a208286512fe8aa04ac8a1437312fe1a6e6bcf1749",
    "start": 769,
    "end": 812,
    "quote": "return is_nonneg() && mpz_size(m_val) <= 1;",
    "note": "is_size_t: at most one limb (mpzToNat)."
  },
  {
    "id": "K303",
    "source": "lean4-470d5ce-mpz",
    "file": "trusted-base/sources/lean4-470d5ce-mpz/excerpt.txt",
    "sha256": "245d758442a4899fc030c1a208286512fe8aa04ac8a1437312fe1a6e6bcf1749",
    "start": 1261,
    "end": 1312,
    "quote": "return static_cast<size_t>(mpz_getlimbn(m_val, 0));",
    "note": "get_size_t: mpz_getlimbn (Gmp.limb0)."
  },
  {
    "id": "K304",
    "source": "lean4-470d5ce-mpz",
    "file": "trusted-base/sources/lean4-470d5ce-mpz/excerpt.txt",
    "sha256": "245d758442a4899fc030c1a208286512fe8aa04ac8a1437312fe1a6e6bcf1749",
    "start": 1686,
    "end": 1719,
    "quote": "return mpz_cmp(a.m_val, b.m_val);",
    "note": "cmp: mpz_cmp (Gmp.cmp)."
  },
  {
    "id": "K305",
    "source": "lean4-470d5ce-mpz",
    "file": "trusted-base/sources/lean4-470d5ce-mpz/excerpt.txt",
    "sha256": "245d758442a4899fc030c1a208286512fe8aa04ac8a1437312fe1a6e6bcf1749",
    "start": 2168,
    "end": 2257,
    "quote": "mpz & mpz::operator/=(mpz const & o) { mpz_tdiv_q(m_val, m_val, o.m_val); return *this; }",
    "note": "division: mpz_tdiv_q (Gmp.tdivQ)."
  },
  {
    "id": "K306",
    "source": "lean4-470d5ce-mpz",
    "file": "trusted-base/sources/lean4-470d5ce-mpz/excerpt.txt",
    "sha256": "245d758442a4899fc030c1a208286512fe8aa04ac8a1437312fe1a6e6bcf1749",
    "start": 2343,
    "end": 2432,
    "quote": "mpz & mpz::operator%=(mpz const & o) { mpz_tdiv_r(m_val, m_val, o.m_val); return *this; }",
    "note": "remainder: mpz_tdiv_r (Gmp.tdivR)."
  },
  {
    "id": "K307",
    "source": "lean4-470d5ce-mpz",
    "file": "trusted-base/sources/lean4-470d5ce-mpz/excerpt.txt",
    "sha256": "245d758442a4899fc030c1a208286512fe8aa04ac8a1437312fe1a6e6bcf1749",
    "start": 2488,
    "end": 2520,
    "quote": "mpz_pow_ui(r.m_val, m_val, exp);",
    "note": "pow: mpz_pow_ui (Gmp.powUi)."
  },
  {
    "id": "K308",
    "source": "lean4-470d5ce-mpz",
    "file": "trusted-base/sources/lean4-470d5ce-mpz/excerpt.txt",
    "sha256": "245d758442a4899fc030c1a208286512fe8aa04ac8a1437312fe1a6e6bcf1749",
    "start": 2765,
    "end": 2801,
    "quote": "size_t r = mpz_sizeinbase(m_val, 2);",
    "note": "log2: mpz_sizeinbase(·, 2) - 1 (mpzLog2)."
  },
  {
    "id": "K309",
    "source": "lean4-470d5ce-mpz",
    "file": "trusted-base/sources/lean4-470d5ce-mpz/excerpt.txt",
    "sha256": "245d758442a4899fc030c1a208286512fe8aa04ac8a1437312fe1a6e6bcf1749",
    "start": 2887,
    "end": 2930,
    "quote": "return mpz_size(m_val) * sizeof(mp_limb_t);",
    "note": "size_in_bytes: mpz_size (Gmp.size)."
  },
  {
    "id": "K310",
    "source": "lean4-470d5ce-mpz",
    "file": "trusted-base/sources/lean4-470d5ce-mpz/excerpt.txt",
    "sha256": "245d758442a4899fc030c1a208286512fe8aa04ac8a1437312fe1a6e6bcf1749",
    "start": 3169,
    "end": 3200,
    "quote": "mpz_xor(m_val, m_val, o.m_val);",
    "note": "xor: mpz_xor (Gmp.xor); and and or likewise call mpz_and and mpz_ior."
  },
  {
    "id": "K311",
    "source": "lean4-470d5ce-mpz",
    "file": "trusted-base/sources/lean4-470d5ce-mpz/excerpt.txt",
    "sha256": "245d758442a4899fc030c1a208286512fe8aa04ac8a1437312fe1a6e6bcf1749",
    "start": 3275,
    "end": 3309,
    "quote": "mpz_mul_2exp(a.m_val, b.m_val, k);",
    "note": "mul2k: mpz_mul_2exp (Gmp.mul2exp)."
  },
  {
    "id": "K312",
    "source": "lean4-470d5ce-mpz",
    "file": "trusted-base/sources/lean4-470d5ce-mpz/excerpt.txt",
    "sha256": "245d758442a4899fc030c1a208286512fe8aa04ac8a1437312fe1a6e6bcf1749",
    "start": 3366,
    "end": 3403,
    "quote": "mpz_tdiv_q_2exp(a.m_val, b.m_val, k);",
    "note": "div2k: mpz_tdiv_q_2exp (Gmp.tdivQ2exp)."
  },
  {
    "id": "K313",
    "source": "lean4-470d5ce-mpz",
    "file": "trusted-base/sources/lean4-470d5ce-mpz/excerpt.txt",
    "sha256": "245d758442a4899fc030c1a208286512fe8aa04ac8a1437312fe1a6e6bcf1749",
    "start": 3852,
    "end": 3887,
    "quote": "mpz_gcd(g.m_val, a.m_val, b.m_val);",
    "note": "gcd: mpz_gcd (Gmp.gcd)."
  },
  {
    "id": "K314",
    "source": "lean4-v4.33.0-type_checker",
    "file": "trusted-base/sources/lean4-v4.33.0-type_checker/excerpt-2.txt",
    "sha256": "038d3466a47f5af1d50d4a426e11fe6e46cc85b08c0c3fa89a81113412b2dff5",
    "start": 729,
    "end": 791,
    "quote": "return some_expr(mk_lit(literal(nat(f(v1.raw(), v2.raw())))));",
    "note": "v4.33.0 reduce_bin_nat_op: no size check (reduceBinPre)."
  },
  {
    "id": "K315",
    "source": "lean4-v4.33.0-type_checker",
    "file": "trusted-base/sources/lean4-v4.33.0-type_checker/excerpt-2.txt",
    "sha256": "038d3466a47f5af1d50d4a426e11fe6e46cc85b08c0c3fa89a81113412b2dff5",
    "start": 795,
    "end": 854,
    "quote": "#define ReducePowMaxExp 1<<24 // TODO: make it configurable",
    "note": "v4.33.0 reduce_pow: the only bound, on the exponent (reducePowMaxExp)."
  },
  {
    "id": "K316",
    "source": "lean4-v4.33.0-type_checker",
    "file": "trusted-base/sources/lean4-v4.33.0-type_checker/excerpt-2.txt",
    "sha256": "038d3466a47f5af1d50d4a426e11fe6e46cc85b08c0c3fa89a81113412b2dff5",
    "start": 1303,
    "end": 1375,
    "quote": "if (f == *g_nat_shiftLeft) return reduce_bin_nat_op(lean_nat_shiftl, e);",
    "note": "v4.33.0: Nat.shiftLeft straight to lean_nat_shiftl, which panics above UINT_MAX (preFix_unbounded, preFix_abort)."
  },
  {
    "id": "K317",
    "source": "lean4-v4.33.0-type_checker",
    "file": "trusted-base/sources/lean4-v4.33.0-type_checker/excerpt-2.txt",
    "sha256": "038d3466a47f5af1d50d4a426e11fe6e46cc85b08c0c3fa89a81113412b2dff5",
    "start": 220,
    "end": 280,
    "quote": "case expr_kind::Lit:      r = lit_type(lit_value(e)); break;",
    "note": "v4.33.0 infer_type_core: literals unbounded (inferLitPre)."
  },
  {
    "id": "K318",
    "source": "lean4-470d5ce-level_h",
    "file": "trusted-base/sources/lean4-470d5ce-level_h/excerpt-2.txt",
    "sha256": "6e194f100feec426794daca7d8c76e5e11263c5ec26098b30c0f352c2a4e9da3",
    "start": 220,
    "end": 313,
    "quote": "/** \\brief Return the given level expression normal form */\nlevel normalize(level const & l);",
    "note": "normalize is public; the additive #12747 patch keeps it the pinned function and adds normalize_core(l, true) beside it."
  },
  {
    "id": "K319",
    "source": "lean4-470d5ce-level_h",
    "file": "trusted-base/sources/lean4-470d5ce-level_h/excerpt-2.txt",
    "sha256": "6e194f100feec426794daca7d8c76e5e11263c5ec26098b30c0f352c2a4e9da3",
    "start": 528,
    "end": 623,
    "quote": "\\remark This function assumes l1 and l2 are normalized */\nbool is_geq_core(level l1, level l2);",
    "note": "is_geq_core is written against the shape normalize produces; changing normalize changes which pairs it decides (reports/2026-10-03-patch-compiled.md)."
  },
  {
    "id": "K320",
    "source": "lean4-470d5ce-level_h",
    "file": "trusted-base/sources/lean4-470d5ce-level_h/excerpt-2.txt",
    "sha256": "6e194f100feec426794daca7d8c76e5e11263c5ec26098b30c0f352c2a4e9da3",
    "start": 1072,
    "end": 1160,
    "quote": "/** \\brief Return true iff \\c normalize(l) is \\c zero, without building the normal form.",
    "note": "normalizes_to_zero's contract names normalize; the additive patch leaves normalize unchanged, so the contract is untouched."
  },
  {
    "id": "K321",
    "source": "lean4-470d5ce-type_checker",
    "file": "trusted-base/sources/lean4-470d5ce-type_checker/excerpt-4.txt",
    "sha256": "0afbaf10349d5684b6d70f71bcae14fa47c7764e6b6cf73d276f2ed4d37fe1fe",
    "start": 220,
    "end": 319,
    "quote": "bool type_checker::is_def_eq(level const & l1, level const & l2) {\n    if (is_equivalent(l1, l2)) {",
    "note": "Level definitional equality is is_equivalent; the additive patch's extra normalizations run only where the pinned test returns false."
  },
  {
    "id": "K322",
    "source": "lean4-470d5ce-inductive",
    "file": "trusted-base/sources/lean4-470d5ce-inductive/excerpt-4.txt",
    "sha256": "b02ed0bed40210ee5514cc96471d39fad1d208f5df56cf245c1d10d32ea7e6b4",
    "start": 220,
    "end": 282,
    "quote": "} else if (!is_equivalent(sort_level(type), m_result_level)) {",
    "note": "Mutually inductive types must have equivalent result universes: the second kernel caller of is_equivalent."
  },
  {
    "id": "K330",
    "source": "lean4-470d5ce-inductive_h",
    "file": "trusted-base/sources/lean4-470d5ce-inductive_h/excerpt-recreduce.txt",
    "sha256": "1efcc220690f073cee1cbb43729f604aa2725e5358e5f0c4b1967732008f1590",
    "start": 2069,
    "end": 2561,
    "quote": "expr const & rec_fn   = get_app_fn(e);\n    if (!is_constant(rec_fn)) return none_expr();\n    optional<constant_info> rec_info = env.find(const_name(rec_fn));\n    if (!rec_info || !rec_info->is_recursor()) return none_expr();\n    buffer<expr> rec_args;\n    get_app_args(e, rec_args);\n    recursor_val const & rec_val = rec_info->to_recursor_val();\n    unsigned major_idx           = rec_val.get_major_idx();\n    if (major_idx >= rec_args.size()) return none_expr(); // major premise is missing",
    "note": "inductive_reduce_rec: a recursor constant at the head, and its major premise at get_major_idx() among the arguments (reduceRec, nth?)."
  },
  {
    "id": "K331",
    "source": "lean4-470d5ce-inductive_h",
    "file": "trusted-base/sources/lean4-470d5ce-inductive_h/excerpt-recreduce.txt",
    "sha256": "1efcc220690f073cee1cbb43729f604aa2725e5358e5f0c4b1967732008f1590",
    "start": 2608,
    "end": 2743,
    "quote": "if (rec_val.is_k()) {\n        major = to_cnstr_when_K(env, rec_val, major, whnf, infer_type, is_def_eq);\n    }\n    major = whnf(major);",
    "note": "inductive_reduce_rec: the K conversion only when is_k(), then whnf (kStep, prepMajor)."
  },
  {
    "id": "K332",
    "source": "lean4-470d5ce-inductive_h",
    "file": "trusted-base/sources/lean4-470d5ce-inductive_h/excerpt-recreduce.txt",
    "sha256": "1efcc220690f073cee1cbb43729f604aa2725e5358e5f0c4b1967732008f1590",
    "start": 2748,
    "end": 3025,
    "quote": "if (is_nat_lit(major))\n        major = nat_lit_to_constructor(major);\n    else if (is_string_lit(major))\n        major = whnf(string_lit_to_constructor(major));\n    else\n        major = to_cnstr_when_structure(env, rec_val.get_major_induct(), major, whnf, infer_type, is_prop);",
    "note": "inductive_reduce_rec: a Nat literal to its constructor form, otherwise structure eta; the string-literal branch is not mirrored (prepMajor)."
  },
  {
    "id": "K333",
    "source": "lean4-470d5ce-inductive_h",
    "file": "trusted-base/sources/lean4-470d5ce-inductive_h/excerpt-recreduce.txt",
    "sha256": "1efcc220690f073cee1cbb43729f604aa2725e5358e5f0c4b1967732008f1590",
    "start": 3030,
    "end": 3457,
    "quote": "optional<recursor_rule> rule = get_rec_rule_for(rec_val, major);\n    if (!rule) return none_expr();\n    buffer<expr> major_args;\n    get_app_args(major, major_args);\n    if (rule->get_nfields() > major_args.size()) return none_expr();\n    if (length(const_levels(rec_fn)) != length(rec_info->get_lparams())) return none_expr();\n    expr rhs = instantiate_lparams(rule->get_rhs(), rec_info->get_lparams(), const_levels(rec_fn));",
    "note": "inductive_reduce_rec: the rule for the major's head, the two guards, and the universe-instantiated right-hand side (reduceRec)."
  },
  {
    "id": "K334",
    "source": "lean4-470d5ce-inductive_h",
    "file": "trusted-base/sources/lean4-470d5ce-inductive_h/excerpt-recreduce.txt",
    "sha256": "1efcc220690f073cee1cbb43729f604aa2725e5358e5f0c4b1967732008f1590",
    "start": 3544,
    "end": 3656,
    "quote": "rhs      = mk_app(rhs, rec_val.get_nparams() + rec_val.get_nmotives() + rec_val.get_nminors(), rec_args.data());",
    "note": "inductive_reduce_rec: parameters, motives and minor premises from the recursor application (reduceRec, take)."
  },
  {
    "id": "K335",
    "source": "lean4-470d5ce-inductive_h",
    "file": "trusted-base/sources/lean4-470d5ce-inductive_h/excerpt-recreduce.txt",
    "sha256": "1efcc220690f073cee1cbb43729f604aa2725e5358e5f0c4b1967732008f1590",
    "start": 3835,
    "end": 4014,
    "quote": "unsigned nparams = major_args.size() - rule->get_nfields();\n    /* apply fields from major premise */\n    rhs      = mk_app(rhs, rule->get_nfields(), major_args.data() + nparams);",
    "note": "inductive_reduce_rec: the last nfields arguments of the major, counted from the end (fieldsOf)."
  },
  {
    "id": "K336",
    "source": "lean4-470d5ce-inductive_h",
    "file": "trusted-base/sources/lean4-470d5ce-inductive_h/excerpt-recreduce.txt",
    "sha256": "1efcc220690f073cee1cbb43729f604aa2725e5358e5f0c4b1967732008f1590",
    "start": 4019,
    "end": 4258,
    "quote": "if (rec_args.size() > major_idx + 1) {\n        /* recursor application has more arguments after major premise */\n        unsigned nextra = rec_args.size() - major_idx - 1;\n        rhs = mk_app(rhs, nextra, rec_args.data() + major_idx + 1);",
    "note": "inductive_reduce_rec: the arguments after the major premise (appendExtras)."
  },
  {
    "id": "K337",
    "source": "lean4-470d5ce-inductive_h",
    "file": "trusted-base/sources/lean4-470d5ce-inductive_h/excerpt-recreduce.txt",
    "sha256": "1efcc220690f073cee1cbb43729f604aa2725e5358e5f0c4b1967732008f1590",
    "start": 220,
    "end": 426,
    "quote": "expr app_type    = whnf(infer_type(e));\n    expr const & app_type_I = get_app_fn(app_type);\n    if (!is_constant(app_type_I) || const_name(app_type_I) != rval.get_major_induct()) return e; // type incorrect",
    "note": "to_cnstr_when_K: the premise's type must be headed by the major inductive (toCnstrWhenK)."
  },
  {
    "id": "K338",
    "source": "lean4-470d5ce-inductive_h",
    "file": "trusted-base/sources/lean4-470d5ce-inductive_h/excerpt-recreduce.txt",
    "sha256": "1efcc220690f073cee1cbb43729f604aa2725e5358e5f0c4b1967732008f1590",
    "start": 722,
    "end": 967,
    "quote": "optional<expr> new_cnstr_app = mk_nullary_cnstr(env, app_type, rval.get_nparams());\n    if (!new_cnstr_app) return e;\n    expr new_type    = infer_type(*new_cnstr_app);\n    if (!is_def_eq(app_type, new_type)) return e;\n    return *new_cnstr_app;",
    "note": "to_cnstr_when_K: the nullary constructor replaces the premise only when its type is definitionally equal (toCnstrWhenK, KConv)."
  },
  {
    "id": "K339",
    "source": "lean4-470d5ce-inductive_h",
    "file": "trusted-base/sources/lean4-470d5ce-inductive_h/excerpt-recreduce.txt",
    "sha256": "1efcc220690f073cee1cbb43729f604aa2725e5358e5f0c4b1967732008f1590",
    "start": 1416,
    "end": 1620,
    "quote": "if (!is_non_rec_structure(env, induct_name) || is_constructor_app(env, e))\n        return e;\n    expr e_type = whnf(infer_type(e));\n    if (!is_constant(get_app_fn(e_type), induct_name))\n        return e;",
    "note": "to_cnstr_when_structure: only for a non-recursive structure, a premise that is not a constructor application, whose type is headed by the structure (toCnstrWhenStructure, StructEta)."
  },
  {
    "id": "K340",
    "source": "lean4-470d5ce-inductive",
    "file": "trusted-base/sources/lean4-470d5ce-inductive/excerpt-recreduce.txt",
    "sha256": "34b06f8861a68be3beaea5da7f325d38eb091bb2345df9e5370df538ba182604",
    "start": 220,
    "end": 300,
    "quote": "return I_val.get_ncnstrs() == 1 && I_val.get_nindices() == 0 && !I_val.is_rec();",
    "note": "is_non_rec_structure: one constructor, no index, not recursive (Env.nonRecStruct)."
  },
  {
    "id": "K341",
    "source": "lean4-470d5ce-inductive",
    "file": "trusted-base/sources/lean4-470d5ce-inductive/excerpt-recreduce.txt",
    "sha256": "34b06f8861a68be3beaea5da7f325d38eb091bb2345df9e5370df538ba182604",
    "start": 749,
    "end": 840,
    "quote": "if (is_constructor(env, const_name(fn)))\n            return optional<name>(const_name(fn));",
    "note": "is_constructor_app: the head is a constructor constant (isConstructorApp)."
  },
  {
    "id": "K342",
    "source": "lean4-470d5ce-inductive",
    "file": "trusted-base/sources/lean4-470d5ce-inductive/excerpt-recreduce.txt",
    "sha256": "34b06f8861a68be3beaea5da7f325d38eb091bb2345df9e5370df538ba182604",
    "start": 1289,
    "end": 1480,
    "quote": "auto cnstr_name = get_first_cnstr(env, d_name);\n    if (!cnstr_name) return none_expr();\n    args.shrink(num_params);\n    return some(mk_app(mk_constant(*cnstr_name, const_levels(d)), args));",
    "note": "mk_nullary_cnstr: the first constructor at the type's levels, applied to its first num_params arguments (mkNullaryCnstr)."
  },
  {
    "id": "K343",
    "source": "lean4-470d5ce-inductive",
    "file": "trusted-base/sources/lean4-470d5ce-inductive/excerpt-recreduce.txt",
    "sha256": "34b06f8861a68be3beaea5da7f325d38eb091bb2345df9e5370df538ba182604",
    "start": 1843,
    "end": 2087,
    "quote": "args.shrink(ctor_val.get_nparams());\n    expr result = mk_app(mk_constant(*ctor_name, const_levels(I)), args);\n    for (unsigned i = 0; i < ctor_val.get_nfields(); i++) {\n        result = mk_app(result, mk_proj(const_name(I), nat(i), e));\n    }",
    "note": "expand_eta_struct: the constructor applied to the type's parameters and the projections of e (expandEtaStruct, projs)."
  },
  {
    "id": "K344",
    "source": "lean4-470d5ce-inductive",
    "file": "trusted-base/sources/lean4-470d5ce-inductive/excerpt-recreduce.txt",
    "sha256": "34b06f8861a68be3beaea5da7f325d38eb091bb2345df9e5370df538ba182604",
    "start": 2308,
    "end": 2462,
    "quote": "for (recursor_rule const & rule : rec_val.get_rules()) {\n        if (rule.get_cnstr() == const_name(fn))\n            return optional<recursor_rule>(rule);",
    "note": "get_rec_rule_for: the first rule whose constructor is the major's head (findRule, FirstRule)."
  },
  {
    "id": "K345",
    "source": "lean4-470d5ce-inductive",
    "file": "trusted-base/sources/lean4-470d5ce-inductive/excerpt-recreduce.txt",
    "sha256": "34b06f8861a68be3beaea5da7f325d38eb091bb2345df9e5370df538ba182604",
    "start": 2911,
    "end": 3095,
    "quote": "expr comp_rhs = mk_lambda(m_params, mk_lambda(Cs, mk_lambda(minors, mk_lambda(b_u, e_app))));\n            rules.push_back(recursor_rule(constructor_name(cnstr), b_u.size(), comp_rhs));",
    "note": "mk_rec_rules: the right-hand side abstracts parameters, motives, minor premises and the constructor's fields, in that order; nfields is the number of fields."
  },
  {
    "id": "K346",
    "source": "lean4-470d5ce-inductive",
    "file": "trusted-base/sources/lean4-470d5ce-inductive/excerpt-recreduce.txt",
    "sha256": "34b06f8861a68be3beaea5da7f325d38eb091bb2345df9e5370df538ba182604",
    "start": 3544,
    "end": 3681,
    "quote": "m_nparams, m_nindices[d_idx], nmotives, nminors,\n                                                      rules, m_K_target, m_is_unsafe)));",
    "note": "declare_recursors: the recursor's k flag is m_K_target, set by init_K_target (kStep_gate, TB-K-INDELIM)."
  },
  {
    "id": "K347",
    "source": "lean4-470d5ce-type_checker",
    "file": "trusted-base/sources/lean4-470d5ce-type_checker/excerpt-recreduce.txt",
    "sha256": "9a30f70c5ad8a3d78a01ebdea1ed648a37f18897b8193cfdf0468c6812bab5b3",
    "start": 220,
    "end": 714,
    "quote": "if (optional<expr> r = inductive_reduce_rec(env(), e,\n                                                [&](expr const & e) { return cheap_rec ? whnf_core(e, cheap_rec, cheap_proj) : whnf(e); },\n                                                [&](expr const & e) { return infer(e); },\n                                                [&](expr const & e1, expr const & e2) { return is_def_eq(e1, e2); },\n                                                [&](expr const & e) { return is_prop(e); })) {",
    "note": "reduce_recursor: the four oracles inductive_reduce_rec receives (Oracles)."
  },
  {
    "id": "K348",
    "source": "lean4-470d5ce-type_checker",
    "file": "trusted-base/sources/lean4-470d5ce-type_checker/excerpt-recreduce.txt",
    "sha256": "9a30f70c5ad8a3d78a01ebdea1ed648a37f18897b8193cfdf0468c6812bab5b3",
    "start": 1163,
    "end": 1254,
    "quote": "} else if (f == f0) {\n            if (auto r = reduce_recursor(e, cheap_rec, cheap_proj)) {",
    "note": "whnf_core: recursor reduction is tried on an application whose head whnf_core leaves unchanged."
  },
  {
    "id": "K349",
    "source": "lean4-470d5ce-declaration_h",
    "file": "trusted-base/sources/lean4-470d5ce-declaration_h/excerpt.txt",
    "sha256": "2847a31e91ee3da8a653eb6e60675ef0f23de029ab74b4276a43c96b47894877",
    "start": 220,
    "end": 326,
    "quote": "unsigned get_major_idx() const { return get_nparams() + get_nmotives() + get_nminors() + get_nindices(); }",
    "note": "recursor_val::get_major_idx: parameters, motives, minor premises, indices (RecVal.majorIdx)."
  },
  {
    "id": "K350",
    "source": "lean4-470d5ce-declaration",
    "file": "trusted-base/sources/lean4-470d5ce-declaration/excerpt.txt",
    "sha256": "104d056d0439561faecd863cab39394c2bd1488081bbfd3df839f3d59bc2e956",
    "start": 220,
    "end": 300,
    "quote": "t = &(binding_domain(*t));\n    t = &(get_app_fn(*t));\n    return const_name(*t);",
    "note": "recursor_val::get_major_induct: the head of the major premise's type in the recursor's type (RecVal.majorInduct)."
  },
  {
    "id": "K351",
    "source": "lean4-470d5ce-buffer_h",
    "file": "trusted-base/sources/lean4-470d5ce-buffer_h/excerpt.txt",
    "sha256": "8b6fd98262fcf30c723130a7dfc91938add394de5c28e1425f43a09f3c4890c3",
    "start": 220,
    "end": 371,
    "quote": "void shrink(size_t nsz) {\n        size_t sz = size();\n        lean_assert(nsz <= sz);\n        for (size_t i = nsz; i < sz; i++)\n            pop_back();",
    "note": "buffer::shrink: asserts in debug builds and does nothing past the size in release builds, which is List.take (mkNullaryCnstr, expandEtaStruct)."
  },
  {
    "id": "K352",
    "source": "lean4-470d5ce-expr",
    "file": "trusted-base/sources/lean4-470d5ce-expr/excerpt-recreduce.txt",
    "sha256": "e62fe4b153e39d6ab6be91237767e2f22b861366583f1ffa534416b22ca0663e",
    "start": 220,
    "end": 291,
    "quote": "for (unsigned i = 0; i < num_args; i++)\n        r = mk_app(r, args[i]);",
    "note": "mk_app(f, num_args, args): left to right (mkAppN)."
  },
  {
    "id": "K360",
    "source": "lean4-470d5ce-type_checker",
    "file": "trusted-base/sources/lean4-470d5ce-type_checker/excerpt-fvarcache.txt",
    "sha256": "fa81da05cbd8b72228d4427e0538eeba0597f87e5050b24795947d622daec38d",
    "start": 220,
    "end": 315,
    "quote": "type_checker::state::state(environment const & env):\n    m_env(env), m_ngen(*g_kernel_fresh) {}",
    "note": "Every type_checker::state starts its generator at the same prefix, index 0: every checker draws _kernel_fresh.0, .1, ... (kernelName)."
  },
  {
    "id": "K361",
    "source": "lean4-470d5ce-type_checker",
    "file": "trusted-base/sources/lean4-470d5ce-type_checker/excerpt-fvarcache.txt",
    "sha256": "fa81da05cbd8b72228d4427e0538eeba0597f87e5050b24795947d622daec38d",
    "start": 5342,
    "end": 5385,
    "quote": "g_kernel_fresh = new name(\"_kernel_fresh\");",
    "note": "The prefix is the one-component name _kernel_fresh (kernelFresh)."
  },
  {
    "id": "K362",
    "source": "lean4-470d5ce-type_checker",
    "file": "trusted-base/sources/lean4-470d5ce-type_checker/excerpt-fvarcache.txt",
    "sha256": "fa81da05cbd8b72228d4427e0538eeba0597f87e5050b24795947d622daec38d",
    "start": 5834,
    "end": 5882,
    "quote": "register_name_generator_prefix(*g_kernel_fresh);",
    "note": "The prefix is registered once, at initialization."
  },
  {
    "id": "K363",
    "source": "lean4-470d5ce-type_checker",
    "file": "trusted-base/sources/lean4-470d5ce-type_checker/excerpt-fvarcache.txt",
    "sha256": "fa81da05cbd8b72228d4427e0538eeba0597f87e5050b24795947d622daec38d",
    "start": 764,
    "end": 934,
    "quote": "if (optional<local_decl> decl = m_lctx.find_local_decl(e)) {\n        return decl->get_type();\n    } else {\n        throw kernel_exception(env(), \"unknown free variable\");",
    "note": "infer_fvar: the context check, reached only on a cache miss (findType; unscoped_stale)."
  },
  {
    "id": "K364",
    "source": "lean4-470d5ce-type_checker",
    "file": "trusted-base/sources/lean4-470d5ce-type_checker/excerpt-fvarcache.txt",
    "sha256": "fa81da05cbd8b72228d4427e0538eeba0597f87e5050b24795947d622daec38d",
    "start": 1383,
    "end": 1688,
    "quote": "expr fvar = m_lctx.mk_local_decl(m_st->m_ngen, binding_name(e), d, binding_info(e));\n        fvars.push_back(fvar);\n        e = binding_body(e);\n    }\n    expr r = infer_type_core(instantiate_rev(e, fvars.size(), fvars.data()), infer_only);\n    r = cheap_beta_reduce(r);\n    return m_lctx.mk_pi(fvars, r);",
    "note": "infer_lambda: one name drawn per binder from the state generator, the body opened with instantiate_rev, the result abstracted (Op.push; scoped_open)."
  },
  {
    "id": "K365",
    "source": "lean4-470d5ce-type_checker",
    "file": "trusted-base/sources/lean4-470d5ce-type_checker/excerpt-fvarcache.txt",
    "sha256": "fa81da05cbd8b72228d4427e0538eeba0597f87e5050b24795947d622daec38d",
    "start": 2050,
    "end": 2173,
    "quote": "us.push_back(sort_level(t1));\n        expr fvar  = m_lctx.mk_local_decl(m_st->m_ngen, binding_name(e), d, binding_info(e));",
    "note": "infer_pi: the same, after the domain is checked (Op.push)."
  },
  {
    "id": "K366",
    "source": "lean4-470d5ce-type_checker",
    "file": "trusted-base/sources/lean4-470d5ce-type_checker/excerpt-fvarcache.txt",
    "sha256": "fa81da05cbd8b72228d4427e0538eeba0597f87e5050b24795947d622daec38d",
    "start": 2622,
    "end": 2693,
    "quote": "expr fvar = m_lctx.mk_local_decl(m_st->m_ngen, let_name(e), type, val);",
    "note": "infer_let: a let declaration carries its value (Decl.val)."
  },
  {
    "id": "K367",
    "source": "lean4-470d5ce-type_checker",
    "file": "trusted-base/sources/lean4-470d5ce-type_checker/excerpt-fvarcache.txt",
    "sha256": "fa81da05cbd8b72228d4427e0538eeba0597f87e5050b24795947d622daec38d",
    "start": 3142,
    "end": 3195,
    "quote": "m_st->m_infer_type[infer_only].insert(mk_pair(e, r));",
    "note": "The inference cache is written with the answer computed in the current context and never cleared while the state lives (step, query)."
  },
  {
    "id": "K368",
    "source": "lean4-470d5ce-type_checker",
    "file": "trusted-base/sources/lean4-470d5ce-type_checker/excerpt-fvarcache.txt",
    "sha256": "fa81da05cbd8b72228d4427e0538eeba0597f87e5050b24795947d622daec38d",
    "start": 3644,
    "end": 3743,
    "quote": "subst.push_back(m_lctx.mk_local_decl(m_st->m_ngen, binding_name(s), *var_s_type, binding_info(s)));",
    "note": "is_def_eq_binding draws names from the same generator."
  },
  {
    "id": "K369",
    "source": "lean4-470d5ce-type_checker",
    "file": "trusted-base/sources/lean4-470d5ce-type_checker/excerpt-fvarcache.txt",
    "sha256": "fa81da05cbd8b72228d4427e0538eeba0597f87e5050b24795947d622daec38d",
    "start": 4192,
    "end": 4283,
    "quote": "fvars.push_back(m_lctx.mk_local_decl(m_st->m_ngen, binding_name(it), d, binding_info(it)));",
    "note": "eta_expand draws names from the same generator."
  },
  {
    "id": "K370",
    "source": "lean4-470d5ce-type_checker",
    "file": "trusted-base/sources/lean4-470d5ce-type_checker/excerpt-fvarcache.txt",
    "sha256": "fa81da05cbd8b72228d4427e0538eeba0597f87e5050b24795947d622daec38d",
    "start": 4732,
    "end": 4893,
    "quote": "type_checker::type_checker(environment const & env, local_ctx const & lctx, diagnostics * diag, definition_safety ds):\n    m_st_owner(true), m_st(new state(env))",
    "note": "A checker built from an environment owns a new state: new caches, generator restarted (init)."
  },
  {
    "id": "K371",
    "source": "lean4-470d5ce-type_checker_h",
    "file": "trusted-base/sources/lean4-470d5ce-type_checker_h/excerpt-fvarcache.txt",
    "sha256": "ef25a9b0a0856c8ca67cff87b61c5f0dc59142ccdccd1b74d50e3a20dc229725",
    "start": 220,
    "end": 304,
    "quote": "name_generator            m_ngen;\n        infer_cache               m_infer_type[2];",
    "note": "The generator and the two inference caches live in the state, together (St.next, St.cache)."
  },
  {
    "id": "K372",
    "source": "lean4-470d5ce-type_checker_h",
    "file": "trusted-base/sources/lean4-470d5ce-type_checker_h/excerpt-fvarcache.txt",
    "sha256": "ef25a9b0a0856c8ca67cff87b61c5f0dc59142ccdccd1b74d50e3a20dc229725",
    "start": 753,
    "end": 860,
    "quote": "state *                   m_st;\n    diagnostics *             m_diag;\n    local_ctx                 m_lctx;",
    "note": "The local context belongs to the checker object, not to the state (St.lctx)."
  },
  {
    "id": "K373",
    "source": "lean4-470d5ce-type_checker_h",
    "file": "trusted-base/sources/lean4-470d5ce-type_checker_h/excerpt-fvarcache.txt",
    "sha256": "ef25a9b0a0856c8ca67cff87b61c5f0dc59142ccdccd1b74d50e3a20dc229725",
    "start": 1309,
    "end": 1507,
    "quote": "// The following two constructor are used only by the old compiler and should be deleted with it\n    type_checker(state & st, local_ctx const & lctx, definition_safety ds = definition_safety::safe);",
    "note": "The only way to share a state between checkers; not used by the kernel paths (assumed: no two checkers share a state; restart_stale)."
  },
  {
    "id": "K374",
    "source": "lean4-470d5ce-local_ctx_h",
    "file": "trusted-base/sources/lean4-470d5ce-local_ctx_h/excerpt.txt",
    "sha256": "8ac56b9c2963c26c11260bb88106c9e8dfab7cb4f7ec4b70b80b8eb3d9741584",
    "start": 220,
    "end": 394,
    "quote": "expr mk_local_decl(name_generator & g, name const & un, expr const & type, binder_info bi = mk_binder_info()) {\n        return mk_local_decl(g.next(), un, type, bi).mk_ref();",
    "note": "A free variable is named by g.next() (Op.push)."
  },
  {
    "id": "K375",
    "source": "lean4-470d5ce-local_ctx_h",
    "file": "trusted-base/sources/lean4-470d5ce-local_ctx_h/excerpt.txt",
    "sha256": "8ac56b9c2963c26c11260bb88106c9e8dfab7cb4f7ec4b70b80b8eb3d9741584",
    "start": 406,
    "end": 568,
    "quote": "expr mk_local_decl(name_generator & g, name const & un, expr const & type, expr const & value) {\n        return mk_local_decl(g.next(), un, type, value).mk_ref();",
    "note": "The let form, likewise."
  },
  {
    "id": "K376",
    "source": "lean4-470d5ce-name_generator",
    "file": "trusted-base/sources/lean4-470d5ce-name_generator/excerpt.txt",
    "sha256": "575a1dcb7e90f039e62219ecc94433a671e36e6f1593daafa8a7ac117f256be2",
    "start": 220,
    "end": 305,
    "quote": "name_generator::name_generator(name const & prefix):m_prefix(prefix), m_next_idx(0) {",
    "note": "A generator starts at index 0 (nameAt)."
  },
  {
    "id": "K377",
    "source": "lean4-470d5ce-name_generator",
    "file": "trusted-base/sources/lean4-470d5ce-name_generator/excerpt.txt",
    "sha256": "575a1dcb7e90f039e62219ecc94433a671e36e6f1593daafa8a7ac117f256be2",
    "start": 470,
    "end": 732,
    "quote": "name name_generator::next() {\n    if (m_next_idx == std::numeric_limits<unsigned>::max()) {\n        // avoid overflow\n        m_prefix   = name(m_prefix, m_next_idx);\n        m_next_idx = 0;\n    }\n    name r(m_prefix, m_next_idx);\n    m_next_idx++;\n    return r;",
    "note": "next(): prefix.idx, with the rollover at UINT_MAX (next; nameAt_injective)."
  },
  {
    "id": "K378",
    "source": "lean4-470d5ce-name_generator",
    "file": "trusted-base/sources/lean4-470d5ce-name_generator/excerpt.txt",
    "sha256": "575a1dcb7e90f039e62219ecc94433a671e36e6f1593daafa8a7ac117f256be2",
    "start": 1181,
    "end": 1282,
    "quote": "void register_name_generator_prefix(name const & n) {\n    lean_assert(!g_ngen_prefixes->contains(n));",
    "note": "Prefix uniqueness is a debug assertion only; the four kernel prefixes are distinct strings (kernel_ne_ind, kernel_ne_nested)."
  },
  {
    "id": "K379",
    "source": "lean4-470d5ce-name_generator",
    "file": "trusted-base/sources/lean4-470d5ce-name_generator/excerpt.txt",
    "sha256": "575a1dcb7e90f039e62219ecc94433a671e36e6f1593daafa8a7ac117f256be2",
    "start": 1731,
    "end": 1767,
    "quote": "g_tmp_prefix    = new name(\"_uniq\");",
    "note": "The default prefix, used by quot.cpp, which builds no checker."
  },
  {
    "id": "K380",
    "source": "lean4-470d5ce-name_generator_h",
    "file": "trusted-base/sources/lean4-470d5ce-name_generator_h/excerpt.txt",
    "sha256": "115dd714f93f09dedf5b1564fe15eae4233a37c14973ff12db1312f8e9cd5775",
    "start": 220,
    "end": 327,
    "quote": "If the initial prefix is independent of all other names in the system, then all generated names are unique.",
    "note": "The design contract: names are unique given an independent prefix (nameAt_injective, nameAt_ne_of_not_prefix)."
  },
  {
    "id": "K381",
    "source": "lean4-470d5ce-environment",
    "file": "trusted-base/sources/lean4-470d5ce-environment/excerpt-fvarcache.txt",
    "sha256": "e887532848af682fbeb4dc6d517763e2952d954b5d930715ecf4c6ee26169239",
    "start": 710,
    "end": 861,
    "quote": "} else {\n        if (check) {\n            type_checker checker(*this, diag.get());\n            check_constant_val(*this, v.to_constant_val(), checker);",
    "note": "A safe definition: one checker for type and value; the value draws after the type (tests/FVarCacheDiff.lean)."
  },
  {
    "id": "K382",
    "source": "lean4-470d5ce-environment",
    "file": "trusted-base/sources/lean4-470d5ce-environment/excerpt-fvarcache.txt",
    "sha256": "e887532848af682fbeb4dc6d517763e2952d954b5d930715ecf4c6ee26169239",
    "start": 220,
    "end": 367,
    "quote": "environment new_env = add(constant_info(d));\n        if (check) {\n            type_checker checker(new_env, diag.get(), definition_safety::unsafe);",
    "note": "An unsafe definition: a second checker for the value; its names restart at _kernel_fresh.0."
  },
  {
    "id": "K383",
    "source": "lean4-470d5ce-environment",
    "file": "trusted-base/sources/lean4-470d5ce-environment/excerpt-fvarcache.txt",
    "sha256": "e887532848af682fbeb4dc6d517763e2952d954b5d930715ecf4c6ee26169239",
    "start": 1310,
    "end": 1402,
    "quote": "check_constant_val(*this, v.to_constant_val(), checker);\n        if (!checker.is_prop(type))",
    "note": "A theorem: is_prop infers the type again with infer_only, through the other inference cache."
  },
  {
    "id": "K384",
    "source": "lean4-470d5ce-inductive",
    "file": "trusted-base/sources/lean4-470d5ce-inductive/excerpt-fvarcache.txt",
    "sha256": "14bbadedf48faf3eb59fe51eb1af2de69fc14ff5fda03ec1ef3a5ca5cc1cd5bf",
    "start": 626,
    "end": 758,
    "quote": "type_checker tc() { return type_checker(m_env, m_lctx, m_diag, m_is_unsafe ? definition_safety::unsafe : definition_safety::safe); }",
    "note": "Every call builds a new checker, with new caches, over the module context holding the _ind_fresh parameters (init Γ0)."
  },
  {
    "id": "K385",
    "source": "lean4-470d5ce-inductive",
    "file": "trusted-base/sources/lean4-470d5ce-inductive/excerpt-fvarcache.txt",
    "sha256": "14bbadedf48faf3eb59fe51eb1af2de69fc14ff5fda03ec1ef3a5ca5cc1cd5bf",
    "start": 220,
    "end": 252,
    "quote": "m_env(env), m_ngen(*g_ind_fresh)",
    "note": "The module draws its own names from _ind_fresh."
  },
  {
    "id": "K386",
    "source": "lean4-470d5ce-inductive",
    "file": "trusted-base/sources/lean4-470d5ce-inductive/excerpt-fvarcache.txt",
    "sha256": "14bbadedf48faf3eb59fe51eb1af2de69fc14ff5fda03ec1ef3a5ca5cc1cd5bf",
    "start": 1207,
    "end": 1249,
    "quote": "g_ind_fresh      = new name(\"_ind_fresh\");",
    "note": "The prefix (indFresh)."
  },
  {
    "id": "K387",
    "source": "lean4-470d5ce-inductive",
    "file": "trusted-base/sources/lean4-470d5ce-inductive/excerpt-fvarcache.txt",
    "sha256": "14bbadedf48faf3eb59fe51eb1af2de69fc14ff5fda03ec1ef3a5ca5cc1cd5bf",
    "start": 1295,
    "end": 1340,
    "quote": "g_nested_fresh   = new name(\"_nested_fresh\");",
    "note": "The nested-elimination prefix (nestedFresh)."
  },
  {
    "id": "K388",
    "source": "lean4-470d5ce-expr_maps_h",
    "file": "trusted-base/sources/lean4-470d5ce-expr_maps_h/excerpt.txt",
    "sha256": "1d4d918dfce8a323c7cf58a138cd52d1107f9caa7374e7bd6ace6eba6a60a1e3",
    "start": 220,
    "end": 307,
    "quote": "using expr_map = typename lean::unordered_map<expr, T, expr_hash, std::equal_to<expr>>;",
    "note": "The caches compare keys with operator== on expr."
  },
  {
    "id": "K389",
    "source": "lean4-470d5ce-expr_eq_fn_h",
    "file": "trusted-base/sources/lean4-470d5ce-expr_eq_fn_h/excerpt.txt",
    "sha256": "54d55a1e0bdb0e05809ea939018835853744e5b356e352adf95181358e0c1547",
    "start": 220,
    "end": 301,
    "quote": "inline bool operator==(expr const & a, expr const & b) { return is_equal(a, b); }",
    "note": "operator== is is_equal, equality up to binder names and information (TB-K-EXPRDATA): cache keys are compared up to those; the mirror has neither."
  },
  {
    "id": "K400",
    "source": "lean4-470d5ce-instantiate",
    "file": "trusted-base/sources/lean4-470d5ce-instantiate/excerpt-debruijn.txt",
    "sha256": "fbe0190cfe5e499b12e6139239dbcf7da219e0d74a9fcdc7254f3a2f0fdc2725",
    "start": 220,
    "end": 364,
    "quote": "expr instantiate(expr const & a, unsigned s, unsigned n, expr const * subst) {\n    if (s >= get_loose_bvar_range(a) || n == 0)\n        return a;",
    "note": "instantiate(e, s, n, subst): exits when s reaches the loose range or n = 0 (instantiate, instantiate_eq)."
  },
  {
    "id": "K401",
    "source": "lean4-470d5ce-instantiate",
    "file": "trusted-base/sources/lean4-470d5ce-instantiate/excerpt-debruijn.txt",
    "sha256": "fbe0190cfe5e499b12e6139239dbcf7da219e0d74a9fcdc7254f3a2f0fdc2725",
    "start": 369,
    "end": 1277,
    "quote": "return replace(a, [=](expr const & m, unsigned offset) -> optional<expr> {\n            unsigned s1 = s + offset;\n            if (s1 < s)\n                return some_expr(m); // overflow, vidx can't be >= max unsigned\n            if (s1 >= get_loose_bvar_range(m))\n                return some_expr(m); // expression m does not contain loose bound variables with idx >= s1\n            if (is_bvar(m)) {\n                nat const & vidx = bvar_idx(m);\n                if (vidx >= s1) {\n                    unsigned h = s1 + n;\n                    if (h < s1 /* overflow, h is bigger than any vidx */ || vidx < h) {\n                        return some_expr(lift_loose_bvars(subst[vidx.get_small_value() - s1], offset));\n                    } else {\n                        return some_expr(mk_bvar(vidx - nat(n)));\n                    }\n                }\n            }\n            return none_expr();\n        });",
    "note": "instantiate: the replace callback; bound variable s1 + j becomes subst[j] lifted by the offset, those above drop by n (instCb, instantiate_eq, upN_add)."
  },
  {
    "id": "K402",
    "source": "lean4-470d5ce-instantiate",
    "file": "trusted-base/sources/lean4-470d5ce-instantiate/excerpt-debruijn.txt",
    "sha256": "fbe0190cfe5e499b12e6139239dbcf7da219e0d74a9fcdc7254f3a2f0fdc2725",
    "start": 1281,
    "end": 1678,
    "quote": "expr instantiate(expr const & e, unsigned n, expr const * s) { return instantiate(e, 0, n, s); }\nexpr instantiate(expr const & e, std::initializer_list<expr> const & l) {  return instantiate(e, l.size(), l.begin()); }\nexpr instantiate(expr const & e, unsigned i, expr const & s) { return instantiate(e, i, 1, &s); }\nexpr instantiate(expr const & e, expr const & s) { return instantiate(e, 0, s); }",
    "note": "instantiate overloads: every kernel call has s = 0 (instantiate_zero)."
  },
  {
    "id": "K403",
    "source": "lean4-470d5ce-instantiate",
    "file": "trusted-base/sources/lean4-470d5ce-instantiate/excerpt-debruijn.txt",
    "sha256": "fbe0190cfe5e499b12e6139239dbcf7da219e0d74a9fcdc7254f3a2f0fdc2725",
    "start": 1680,
    "end": 2014,
    "quote": "extern \"C\" LEAN_EXPORT object * lean_expr_instantiate1(object * a0, object * e0) {\n    expr const & a = reinterpret_cast<expr const &>(a0);\n    if (!has_loose_bvars(a)) {\n        lean_inc(a0);\n        return a0;\n    }\n    expr const & e = reinterpret_cast<expr const &>(e0);\n    expr r = instantiate(a, 1, &e);\n    return r.steal();\n}",
    "note": "lean_expr_instantiate1 (Expr.instantiate1): the kernel instantiate with n = 1 (instantiate1_eq_instantiate; tests/DeBruijnDiff.lean)."
  },
  {
    "id": "K404",
    "source": "lean4-470d5ce-instantiate",
    "file": "trusted-base/sources/lean4-470d5ce-instantiate/excerpt-debruijn.txt",
    "sha256": "fbe0190cfe5e499b12e6139239dbcf7da219e0d74a9fcdc7254f3a2f0fdc2725",
    "start": 2016,
    "end": 3168,
    "quote": "static object * lean_expr_instantiate_core(b_obj_arg a0, size_t n, object** subst) {\n    expr const & a = reinterpret_cast<expr const &>(a0);\n    if (!has_loose_bvars(a) || n == 0) {\n        lean_inc(a0);\n        return a0;\n    }\n    expr r = replace(a, [=](expr const & m, unsigned offset) -> optional<expr> {\n            if (offset >= get_loose_bvar_range(m))\n                return some_expr(m); // expression m does not contain loose bound variables with idx >= offset\n            if (is_bvar(m)) {\n                nat const & vidx = bvar_idx(m);\n                if (vidx >= offset) {\n                    size_t h = offset + n;\n                    if (h < offset /* overflow, h is bigger than any vidx */ || (vidx.is_small() && vidx.get_small_value() < h)) {\n                        object * v = subst[vidx.get_small_value() - offset];\n                        return some_expr(lift_loose_bvars(TO_REF(expr, v), offset));\n                    } else {\n                        return some_expr(mk_bvar(vidx - nat::of_size_t(n)));\n                    }\n                }\n            }\n            return none_expr();\n        });\n    return r.steal();\n}",
    "note": "lean_expr_instantiate_core (Expr.instantiate, instantiateRange): the kernel callback at offset 0 (tests/DeBruijnDiff.lean)."
  },
  {
    "id": "K405",
    "source": "lean4-470d5ce-instantiate",
    "file": "trusted-base/sources/lean4-470d5ce-instantiate/excerpt-debruijn.txt",
    "sha256": "fbe0190cfe5e499b12e6139239dbcf7da219e0d74a9fcdc7254f3a2f0fdc2725",
    "start": 3617,
    "end": 4578,
    "quote": "expr instantiate_rev(expr const & a, unsigned n, expr const * subst) {\n    if (!has_loose_bvars(a))\n        return a;\n    return replace(a, [=](expr const & m, unsigned offset) -> optional<expr> {\n            if (offset >= get_loose_bvar_range(m))\n                return some_expr(m); // expression m does not contain loose bound variables with idx >= offset\n            if (is_bvar(m)) {\n                nat const & vidx = bvar_idx(m);\n                if (vidx >= offset) {\n                    size_t h = offset + n;\n                    if (h < offset /* overflow, h is bigger than any vidx */ || (vidx.is_small() && vidx.get_small_value() < h)) {\n                        return some_expr(lift_loose_bvars(subst[n - (vidx.get_small_value() - offset) - 1], offset));\n                    } else {\n                        return some_expr(mk_bvar(vidx - nat(n)));\n                    }\n                }\n            }\n            return none_expr();\n        });\n}",
    "note": "instantiate_rev: bound variable j becomes subst[n - j - 1] (instRevCb, instantiateRev_eq)."
  },
  {
    "id": "K406",
    "source": "lean4-470d5ce-instantiate",
    "file": "trusted-base/sources/lean4-470d5ce-instantiate/excerpt-debruijn.txt",
    "sha256": "fbe0190cfe5e499b12e6139239dbcf7da219e0d74a9fcdc7254f3a2f0fdc2725",
    "start": 4580,
    "end": 5736,
    "quote": "static object * lean_expr_instantiate_rev_core(object * a0, size_t n, object ** subst) {\n    expr const & a = reinterpret_cast<expr const &>(a0);\n    if (!has_loose_bvars(a)) {\n        lean_inc(a0);\n        return a0;\n    }\n    expr r = replace(a, [=](expr const & m, unsigned offset) -> optional<expr> {\n            if (offset >= get_loose_bvar_range(m))\n                return some_expr(m); // expression m does not contain loose bound variables with idx >= offset\n            if (is_bvar(m)) {\n                nat const & vidx = bvar_idx(m);\n                if (vidx >= offset) {\n                    size_t h = offset + n;\n                    if (h < offset /* overflow, h is bigger than any vidx */ || (vidx.is_small() && vidx.get_small_value() < h)) {\n                        object * v = subst[n - (vidx.get_small_value() - offset) - 1];\n                        return some_expr(lift_loose_bvars(TO_REF(expr, v), offset));\n                    } else {\n                        return some_expr(mk_bvar(vidx - nat::of_size_t(n)));\n                    }\n                }\n            }\n            return none_expr();\n        });\n    return r.steal();\n}",
    "note": "lean_expr_instantiate_rev_core (Expr.instantiateRev, instantiateRevRange) (tests/DeBruijnDiff.lean)."
  },
  {
    "id": "K407",
    "source": "lean4-470d5ce-instantiate",
    "file": "trusted-base/sources/lean4-470d5ce-instantiate/excerpt-debruijn.txt",
    "sha256": "fbe0190cfe5e499b12e6139239dbcf7da219e0d74a9fcdc7254f3a2f0fdc2725",
    "start": 6185,
    "end": 7657,
    "quote": "bool is_head_beta(expr const & t) {\n    return is_app(t) && is_lambda(get_app_fn(t));\n}\n\nstatic expr apply_beta_rec(expr e, unsigned i, unsigned num_rev_args, expr const * rev_args, bool preserve_data, bool zeta) {\n    if (is_lambda(e)) {\n        if (i + 1 < num_rev_args) {\n            return apply_beta_rec(binding_body(e), i+1, num_rev_args, rev_args, preserve_data, zeta);\n        } else {\n            return instantiate(binding_body(e), num_rev_args, rev_args);\n        }\n    } else if (is_let(e)) {\n        if (zeta && i < num_rev_args) {\n            return apply_beta_rec(instantiate(let_body(e), let_value(e)), i, num_rev_args, rev_args, preserve_data, zeta);\n        } else {\n            unsigned n = num_rev_args - i;\n            return mk_rev_app(instantiate(e, i, rev_args + n), n, rev_args);\n        }\n    } else if (is_mdata(e)) {\n        if (preserve_data) {\n            unsigned n = num_rev_args - i;\n            return mk_rev_app(instantiate(e, i, rev_args + n), n, rev_args);\n        } else {\n            return apply_beta_rec(mdata_expr(e), i, num_rev_args, rev_args, preserve_data, zeta);\n        }\n    } else {\n        unsigned n = num_rev_args - i;\n        return mk_rev_app(instantiate(e, i, rev_args + n), n, rev_args);\n    }\n}\n\nexpr apply_beta(expr f, unsigned num_rev_args, expr const * rev_args, bool preserve_data, bool zeta) {\n    if (num_rev_args == 0) return f;\n    return apply_beta_rec(f, 0, num_rev_args, rev_args, preserve_data, zeta);\n}",
    "note": "is_head_beta, apply_beta_rec, apply_beta: instantiate with the first i reversed arguments, mk_rev_app the rest (applyBetaRec, applyBeta_eq_betaStep)."
  },
  {
    "id": "K408",
    "source": "lean4-470d5ce-instantiate",
    "file": "trusted-base/sources/lean4-470d5ce-instantiate/excerpt-debruijn.txt",
    "sha256": "fbe0190cfe5e499b12e6139239dbcf7da219e0d74a9fcdc7254f3a2f0fdc2725",
    "start": 7659,
    "end": 7953,
    "quote": "expr head_beta_reduce(expr const & t) {\n    if (!is_head_beta(t)) {\n        return t;\n    } else {\n        buffer<expr> args;\n        expr const & f = get_app_rev_args(t, args);\n        lean_assert(is_lambda(f));\n        return head_beta_reduce(apply_beta(f, args.size(), args.data()));\n    }\n}",
    "note": "head_beta_reduce: apply_beta on get_app_rev_args, repeated (headBetaStep, headBetaStep_lams)."
  },
  {
    "id": "K409",
    "source": "lean4-470d5ce-instantiate",
    "file": "trusted-base/sources/lean4-470d5ce-instantiate/excerpt-debruijn.txt",
    "sha256": "fbe0190cfe5e499b12e6139239dbcf7da219e0d74a9fcdc7254f3a2f0fdc2725",
    "start": 7955,
    "end": 8559,
    "quote": "expr cheap_beta_reduce(expr const & e) {\n    if (!is_app(e)) return e;\n    expr fn = get_app_fn(e);\n    if (!is_lambda(fn)) return e;\n    buffer<expr> args;\n    get_app_args(e, args);\n    unsigned i = 0;\n    while (is_lambda(fn) && i < args.size()) {\n        i++;\n        fn = binding_body(fn);\n    }\n    if (!has_loose_bvars(fn)) {\n        return mk_app(fn, args.size() - i, args.data() + i);\n    } else if (is_bvar(fn)) {\n        lean_assert(bvar_idx(fn) < i);\n        return mk_app(args[i - bvar_idx(fn).get_small_value() - 1], args.size() - i, args.data() + i);\n    } else {\n        return e;\n    }\n}",
    "note": "cheap_beta_reduce: reduce only when the remaining body is closed or a bound variable, asserted below i (cheapBeta, cheapBeta_sound; tests/CheapBetaLooseProbe.lean)."
  },
  {
    "id": "K410",
    "source": "lean4-470d5ce-instantiate_h",
    "file": "trusted-base/sources/lean4-470d5ce-instantiate_h/excerpt.txt",
    "sha256": "c29b2f1b20f69143de452266a9a3a74adcee7ae5e3fa1130464f297e6eabe25a",
    "start": 220,
    "end": 383,
    "quote": "/** \\brief Replace the loose bound variables with indices 0, ..., n-1 with s[0], ..., s[n-1] in e. */\nexpr instantiate(expr const & e, unsigned n, expr const * s);",
    "note": "instantiate: bound variables 0..n-1 become s[0]..s[n-1] (instantiate_zero)."
  },
  {
    "id": "K411",
    "source": "lean4-470d5ce-instantiate_h",
    "file": "trusted-base/sources/lean4-470d5ce-instantiate_h/excerpt.txt",
    "sha256": "c29b2f1b20f69143de452266a9a3a74adcee7ae5e3fa1130464f297e6eabe25a",
    "start": 704,
    "end": 864,
    "quote": "/** \\brief Replace the free variables with indices 0, ..., n-1 with s[n-1], ..., s[0] in e. */\nexpr instantiate_rev(expr const & e, unsigned n, expr const * s);",
    "note": "instantiate_rev: bound variables 0..n-1 become s[n-1]..s[0] (instantiateRev_eq_instantiate)."
  },
  {
    "id": "K412",
    "source": "lean4-470d5ce-instantiate_h",
    "file": "trusted-base/sources/lean4-470d5ce-instantiate_h/excerpt.txt",
    "sha256": "c29b2f1b20f69143de452266a9a3a74adcee7ae5e3fa1130464f297e6eabe25a",
    "start": 989,
    "end": 1105,
    "quote": "expr apply_beta(expr f, unsigned num_rev_args, expr const * rev_args, bool preserve_data = true, bool zeta = false);",
    "note": "apply_beta defaults: preserve_data = true, zeta = false (applyBeta)."
  },
  {
    "id": "K413",
    "source": "lean4-470d5ce-abstract",
    "file": "trusted-base/sources/lean4-470d5ce-abstract/excerpt.txt",
    "sha256": "444e682a286b07d3d959bda4991cc6ca39e90e97a3f5153cda78032ec7490201",
    "start": 220,
    "end": 994,
    "quote": "expr abstract(expr const & e, unsigned n, expr const * subst) {\n    lean_assert(std::all_of(subst, subst+n, [](expr const & e) { return !has_loose_bvars(e) && is_fvar(e); }));\n    if (!has_fvar(e))\n        return e;\n    return replace(e, [=](expr const & m, unsigned offset) -> optional<expr> {\n            if (!has_fvar(m))\n                return some_expr(m); // expression m does not contain free variables\n            if (is_fvar(m)) {\n                unsigned i = n;\n                while (i > 0) {\n                    --i;\n                    if (fvar_name(subst[i]) == fvar_name(m))\n                        return some_expr(mk_bvar(offset + n - i - 1));\n                }\n                return none_expr();\n            }\n            return none_expr();\n        });\n}",
    "note": "abstract: free variable subst[i] becomes bvar(offset + n - i - 1), scanning i from n - 1 down; exit on has_fvar (absLoop, abstract_eq)."
  },
  {
    "id": "K414",
    "source": "lean4-470d5ce-abstract",
    "file": "trusted-base/sources/lean4-470d5ce-abstract/excerpt.txt",
    "sha256": "444e682a286b07d3d959bda4991cc6ca39e90e97a3f5153cda78032ec7490201",
    "start": 1109,
    "end": 2755,
    "quote": "static object * lean_expr_abstract_core(object * e0, size_t n, object * subst) {\n    lean_assert(n <= lean_array_size(subst));\n    expr const & e = reinterpret_cast<expr const &>(e0);\n    if (!has_fvar(e) && !has_mvar(e)) {\n        lean_inc(e0);\n        return e0;\n    }\n    expr r = replace(e, [=](expr const & m, unsigned offset) -> optional<expr> {\n            if (!has_fvar(m) && !has_mvar(m))\n                return some_expr(m); // expression m does not contain free/meta variables\n            bool fv = is_fvar(m);\n            bool mv = is_mvar(m);\n            if (fv || mv) {\n                size_t i = n;\n                while (i > 0) {\n                    --i;\n                    object * v = lean_array_get_core(subst, i);\n                    if (fv && is_fvar_core(v) && fvar_name_core(v) == fvar_name(m))\n                        return some_expr(mk_bvar(offset + n - i - 1));\n                    if (mv && is_mvar_core(v) && mvar_name_core(v) == mvar_name(m))\n                        return some_expr(mk_bvar(offset + n - i - 1));\n                }\n                return none_expr();\n            }\n            return none_expr();\n        });\n    return r.steal();\n}\n\nextern \"C\" LEAN_EXPORT object * lean_expr_abstract_range(object * e, object * n, object * subst) {\n    if (!lean_is_scalar(n))\n        return lean_expr_abstract_core(e, lean_array_size(subst), subst);\n    else\n        return lean_expr_abstract_core(e, std::min(lean_unbox(n), lean_array_size(subst)), subst);\n}\n\nextern \"C\" LEAN_EXPORT object * lean_expr_abstract(object * e, object * subst) {\n    return lean_expr_abstract_core(e, lean_array_size(subst), subst);\n}",
    "note": "lean_expr_abstract_core (Expr.abstract, abstractRange): the same scan, also over metavariables (tests/DeBruijnDiff.lean)."
  },
  {
    "id": "K415",
    "source": "lean4-470d5ce-abstract_h",
    "file": "trusted-base/sources/lean4-470d5ce-abstract_h/excerpt.txt",
    "sha256": "784bdc0284ee2b749c1a1913f87735ffa216d5bde0f210294e3571938ed945da",
    "start": 220,
    "end": 388,
    "quote": "/** \\brief Replace the free variables s[0], ..., s[n-1] in e with bound variables bvar(n-1), ..., bvar(0). */\nexpr abstract(expr const & e, unsigned n, expr const * s);",
    "note": "abstract: s[0]..s[n-1] become bvar(n-1)..bvar(0) (instantiateRev_abstract)."
  },
  {
    "id": "K416",
    "source": "lean4-470d5ce-expr",
    "file": "trusted-base/sources/lean4-470d5ce-expr/excerpt-debruijn.txt",
    "sha256": "6767f676b8d5c002006356b57b9d27d60443f12ff48f9347b1bb9401f8e5623a",
    "start": 220,
    "end": 421,
    "quote": "expr mk_rev_app(expr const & f, unsigned num_args, expr const * args) {\n    expr r = f;\n    unsigned i = num_args;\n    while (i > 0) {\n        --i;\n        r = mk_app(r, args[i]);\n    }\n    return r;\n}",
    "note": "mk_rev_app(f, n, args): applies args[n-1] first, args[0] last (mkRevApp, mkRevApp_eq)."
  },
  {
    "id": "K417",
    "source": "lean4-470d5ce-expr",
    "file": "trusted-base/sources/lean4-470d5ce-expr/excerpt-debruijn.txt",
    "sha256": "6767f676b8d5c002006356b57b9d27d60443f12ff48f9347b1bb9401f8e5623a",
    "start": 870,
    "end": 1081,
    "quote": "expr const & get_app_rev_args(expr const & e, buffer<expr> & args) {\n    expr const * it = &e;\n    while (is_app(*it)) {\n        args.push_back(app_arg(*it));\n        it = &(app_fn(*it));\n    }\n    return *it;\n}",
    "note": "get_app_rev_args: the arguments, last first (getAppRevArgs, getAppRevArgs_mkAppN)."
  },
  {
    "id": "K418",
    "source": "lean4-470d5ce-expr",
    "file": "trusted-base/sources/lean4-470d5ce-expr/excerpt-debruijn.txt",
    "sha256": "6767f676b8d5c002006356b57b9d27d60443f12ff48f9347b1bb9401f8e5623a",
    "start": 1530,
    "end": 2487,
    "quote": "bool has_loose_bvar(expr const & e, unsigned i) {\n    if (!has_loose_bvars(e))\n        return false;\n    bool found = false;\n    for_each(e, [&](expr const & e, unsigned offset) {\n            if (found)\n                return false; // already found\n            unsigned n_i = i + offset;\n            if (n_i < i)\n                return false; // overflow, vidx can't be >= max unsigned\n            if (n_i >= get_loose_bvar_range(e))\n                return false; // expression e does not contain bound variables with idx >= n_i\n            if (is_var(e)) {\n                nat const & vidx = bvar_idx(e);\n                if (vidx == n_i)\n                    found = true;\n            }\n            return true; // continue search\n        });\n    return found;\n}\n\nextern \"C\" LEAN_EXPORT uint8 lean_expr_has_loose_bvar(b_obj_arg e, b_obj_arg i) {\n    if (!lean_is_scalar(i))\n        return false;\n    return has_loose_bvar(TO_REF(expr, e), lean_unbox(i));\n}",
    "note": "has_loose_bvar: for_each search with the range exit (looseAt, hasLooseBVar_iff)."
  },
  {
    "id": "K419",
    "source": "lean4-470d5ce-expr",
    "file": "trusted-base/sources/lean4-470d5ce-expr/excerpt-debruijn.txt",
    "sha256": "6767f676b8d5c002006356b57b9d27d60443f12ff48f9347b1bb9401f8e5623a",
    "start": 2489,
    "end": 3684,
    "quote": "expr lower_loose_bvars(expr const & e, unsigned s, unsigned d) {\n    if (d == 0 || s >= get_loose_bvar_range(e))\n        return e;\n    lean_assert(s >= d);\n    return replace(e, [=](expr const & e, unsigned offset) -> optional<expr> {\n            unsigned s1 = s + offset;\n            if (s1 < s)\n                return some_expr(e); // overflow, vidx can't be >= max unsigned\n            if (s1 >= get_loose_bvar_range(e))\n                return some_expr(e); // expression e does not contain bound variables with idx >= s1\n            if (is_bvar(e) && bvar_idx(e) >= s1) {\n                lean_assert(bvar_idx(e) >= offset + d);\n                return some_expr(mk_bvar(bvar_idx(e) - nat(d)));\n            } else {\n                return none_expr();\n            }\n        });\n}\n\nexpr lower_loose_bvars(expr const & e, unsigned d) {\n    return lower_loose_bvars(e, d, d);\n}\n\nextern \"C\" LEAN_EXPORT object * lean_expr_lower_loose_bvars(b_obj_arg e, b_obj_arg s, b_obj_arg d) {\n    if (!lean_is_scalar(s) || !lean_is_scalar(d) || lean_unbox(s) < lean_unbox(d)) {\n        lean_inc(e);\n        return e;\n    }\n    return lower_loose_bvars(TO_REF(expr, e), lean_unbox(s), lean_unbox(d)).steal();\n}",
    "note": "lower_loose_bvars with its range exit and assertion s >= d; the export returns e when s < d (lower, lower_eq, lower_needs_precondition)."
  },
  {
    "id": "K420",
    "source": "lean4-470d5ce-expr",
    "file": "trusted-base/sources/lean4-470d5ce-expr/excerpt-debruijn.txt",
    "sha256": "6767f676b8d5c002006356b57b9d27d60443f12ff48f9347b1bb9401f8e5623a",
    "start": 3686,
    "end": 4769,
    "quote": "expr lift_loose_bvars(expr const & e, unsigned s, unsigned d) {\n    if (d == 0 || s >= get_loose_bvar_range(e))\n        return e;\n    return replace(e, [=](expr const & e, unsigned offset) -> optional<expr> {\n            unsigned s1 = s + offset;\n            if (s1 < s)\n                return some_expr(e); // overflow, vidx can't be >= max unsigned\n            if (s1 >= get_loose_bvar_range(e))\n                return some_expr(e); // expression e does not contain bound variables with idx >= s1\n            if (is_var(e) && bvar_idx(e) >= s + offset) {\n                return some_expr(mk_bvar(bvar_idx(e) + nat(d)));\n            } else {\n                return none_expr();\n            }\n        });\n}\n\nexpr lift_loose_bvars(expr const & e, unsigned d) {\n    return lift_loose_bvars(e, 0, d);\n}\n\nextern \"C\" LEAN_EXPORT object * lean_expr_lift_loose_bvars(b_obj_arg e, b_obj_arg s, b_obj_arg d) {\n    if (!lean_is_scalar(s) || !lean_is_scalar(d)) {\n        lean_inc(e);\n        return e;\n    }\n    return lift_loose_bvars(TO_REF(expr, e), lean_unbox(s), lean_unbox(d)).steal();\n}",
    "note": "lift_loose_bvars with its range exits (lift, lift_eq)."
  },
  {
    "id": "K421",
    "source": "lean4-470d5ce-expr_h",
    "file": "trusted-base/sources/lean4-470d5ce-expr_h/excerpt-debruijn.txt",
    "sha256": "b963f3932ddb749256976840c0f5293d16416a1e70d1de9a324e7eefc2bcfe1c",
    "start": 220,
    "end": 1004,
    "quote": "/** \\brief Return true iff the given expression has loose bound variables. */\ninline bool has_loose_bvars(expr const & e) { return get_loose_bvar_range(e) > 0; }\n\n/** \\brief Return true iff \\c e contains the loose bound variable <tt>(var i)</tt>. */\nbool has_loose_bvar(expr const & e, unsigned i);\n\n/** \\brief Lower the loose bound variables >= s in \\c e by \\c d. That is, a loose bound variable <tt>(var i)</tt> s.t.\n    <tt>i >= s</tt> is mapped into <tt>(var i-d)</tt>.\n\n    \\pre s >= d */\nexpr lower_loose_bvars(expr const & e, unsigned s, unsigned d);\nexpr lower_loose_bvars(expr const & e, unsigned d);\n\n/** \\brief Lift loose bound variables >= s in \\c e by d. */\nexpr lift_loose_bvars(expr const & e, unsigned s, unsigned d);\nexpr lift_loose_bvars(expr const & e, unsigned d);",
    "note": "has_loose_bvars is a range test; lower_loose_bvars precondition s >= d (hasLooseBVar, lower_eq)."
  },
  {
    "id": "K422",
    "source": "lean4-470d5ce-type_checker",
    "file": "trusted-base/sources/lean4-470d5ce-type_checker/excerpt-debruijn.txt",
    "sha256": "cf0d78d59deb29a10fc3c793604284d3941a07747fd109a2bbd49955a7f6db9a",
    "start": 819,
    "end": 1430,
    "quote": "}\n    case expr_kind::App: {\n        buffer<expr> args;\n        expr f0 = get_app_rev_args(e, args);\n        expr f = whnf_core(f0, cheap_rec, cheap_proj);\n        if (is_lambda(f)) {\n            unsigned m = 1;\n            unsigned num_args = args.size();\n            while (is_lambda(binding_body(f)) && m < num_args) {\n                f = binding_body(f);\n                m++;\n            }\n            lean_assert(m <= num_args);\n            r = whnf_core(mk_rev_app(instantiate(binding_body(f), m, args.data() + (num_args - m)), num_args - m, args.data()),\n                          cheap_rec, cheap_proj);",
    "note": "whnf_core beta step: m leading lambdas, instantiate with args[n-m..n-1] of the reversed buffer, mk_rev_app the rest (peel, betaStep, betaStep_lams)."
  },
  {
    "id": "K423",
    "source": "lean4-470d5ce-type_checker",
    "file": "trusted-base/sources/lean4-470d5ce-type_checker/excerpt-debruijn.txt",
    "sha256": "cf0d78d59deb29a10fc3c793604284d3941a07747fd109a2bbd49955a7f6db9a",
    "start": 1879,
    "end": 2000,
    "quote": "case expr_kind::Let:\n        r = whnf_core(instantiate(let_body(e), let_value(e)), cheap_rec, cheap_proj);\n        break;",
    "note": "whnf_core let: zeta by instantiate (tests/DeBruijnDiff.lean)."
  },
  {
    "id": "K424",
    "source": "lean4-470d5ce-type_checker",
    "file": "trusted-base/sources/lean4-470d5ce-type_checker/excerpt-debruijn.txt",
    "sha256": "cf0d78d59deb29a10fc3c793604284d3941a07747fd109a2bbd49955a7f6db9a",
    "start": 220,
    "end": 370,
    "quote": "expr r = infer_type_core(instantiate_rev(e, fvars.size(), fvars.data()), infer_only);\n    r = cheap_beta_reduce(r);\n    return m_lctx.mk_pi(fvars, r);",
    "note": "infer_lambda: cheap_beta_reduce of the inferred body type (cheapBeta; tests/DeBruijnDiff.lean part C)."
  },
  {
    "id": "K425",
    "source": "lean4-470d5ce-local_ctx",
    "file": "trusted-base/sources/lean4-470d5ce-local_ctx/excerpt.txt",
    "sha256": "fda0c7b7b2495d29f831340a3486e6d646009c3921bd822ebb2eca9ba8b98fb0",
    "start": 220,
    "end": 901,
    "quote": "expr local_ctx::mk_binding(unsigned num, expr const * fvars, expr const & b, bool remove_dead_let) const {\n    expr r     = abstract(b, num, fvars);\n    unsigned i = num;\n    while (i > 0) {\n        --i;\n        local_decl const & decl = get_local_decl(fvar_name(fvars[i]));\n        if (optional<expr> const & opt_val = decl.get_value()) {\n            if (!remove_dead_let || has_loose_bvar(r, 0)) {\n                expr type  = abstract(decl.get_type(), i, fvars);\n                expr value = abstract(*opt_val, i, fvars);\n                r = ::lean::mk_let(decl.get_user_name(), type, value, r);\n            } else {\n                r = lower_loose_bvars(r, 1, 1);\n            }",
    "note": "mk_binding: abstract, then lower_loose_bvars(r, 1, 1) for a dead let (range_abstract, lower_eq_instantiate)."
  },
  {
    "id": "K426",
    "source": "lean4-470d5ce-replace_fn",
    "file": "trusted-base/sources/lean4-470d5ce-replace_fn/excerpt.txt",
    "sha256": "e33f1c8f23b2835d2ffe8500c000b3e14a25d7b7bde92cce283a86585f484141",
    "start": 220,
    "end": 2143,
    "quote": "expr apply(expr const & e, unsigned offset) {\n        bool shared = false;\n        if (m_use_cache && !is_likely_unshared(e)) {\n            auto it = m_cache.find(mk_pair(e.raw(), offset));\n            if (it != m_cache.end())\n                return it->second;\n            shared = true;\n        }\n        if (optional<expr> r = m_f(e, offset)) {\n            return save_result(e, offset, std::move(*r), shared);\n        } else {\n            switch (e.kind()) {\n            case expr_kind::Const: case expr_kind::Sort:\n            case expr_kind::BVar:  case expr_kind::Lit:\n            case expr_kind::MVar:  case expr_kind::FVar:\n                return save_result(e, offset, e, shared);\n            case expr_kind::MData: {\n                expr new_e = apply(mdata_expr(e), offset);\n                return save_result(e, offset, update_mdata(e, new_e), shared);\n            }\n            case expr_kind::Proj: {\n                expr new_e = apply(proj_expr(e), offset);\n                return save_result(e, offset, update_proj(e, new_e), shared);\n            }\n            case expr_kind::App: {\n                expr new_f = apply(app_fn(e), offset);\n                expr new_a = apply(app_arg(e), offset);\n                return save_result(e, offset, update_app(e, new_f, new_a), shared);\n            }\n            case expr_kind::Pi: case expr_kind::Lambda: {\n                expr new_d = apply(binding_domain(e), offset);\n                expr new_b = apply(binding_body(e), offset+1);\n                return save_result(e, offset, update_binding(e, new_d, new_b), shared);\n            }\n            case expr_kind::Let: {\n                expr new_t = apply(let_type(e), offset);\n                expr new_v = apply(let_value(e), offset);\n                expr new_b = apply(let_body(e), offset+1);\n                return save_result(e, offset, update_let(e, new_t, new_v, new_b), shared);\n            }\n            }",
    "note": "replace_rec_fn::apply: callback at each subterm with the offset, children otherwise, binder bodies at offset + 1 (replaceOff, replaceOff_eq)."
  },
  {
    "id": "K427",
    "source": "lean4-470d5ce-inductive",
    "file": "trusted-base/sources/lean4-470d5ce-inductive/excerpt-debruijn.txt",
    "sha256": "ff9d53046b4a5776c110b18d48f43b213ce56eb42539f1e0e128a5afad620905",
    "start": 220,
    "end": 312,
    "quote": "return instantiate_rev(abstract(e, As.size(), As.data()), m_params.size(), m_params.data());",
    "note": "replace_params: instantiate_rev of abstract over the parameters (instantiateRev_abstract, abstract_instantiateRev)."
  },
  {
    "id": "K430",
    "source": "lean4-470d5ce-type_checker",
    "file": "trusted-base/sources/lean4-470d5ce-type_checker/excerpt-whnf.txt",
    "sha256": "805515255f242cc39d1b3e7c2250e6d1432aff85576787c62c949ca600823a1d",
    "start": 736,
    "end": 864,
    "quote": "if (env().is_quot_initialized()) {\n        if (optional<expr> r = quot_reduce_rec(e, [&](expr const & e) { return whnf(e); })) {",
    "note": "reduce_recursor: quot_reduce_rec first, only when Quot is initialized, always with the full whnf (quotStep, reduceRecursor_quot)."
  },
  {
    "id": "K431",
    "source": "lean4-470d5ce-type_checker",
    "file": "trusted-base/sources/lean4-470d5ce-type_checker/excerpt-whnf.txt",
    "sha256": "805515255f242cc39d1b3e7c2250e6d1432aff85576787c62c949ca600823a1d",
    "start": 1009,
    "end": 1099,
    "quote": "[&](expr const & e) { return cheap_rec ? whnf_core(e, cheap_rec, cheap_proj) : whnf(e); },",
    "note": "reduce_recursor: inductive_reduce_rec receives whnf_core when cheap_rec, whnf otherwise (recWhnf)."
  },
  {
    "id": "K432",
    "source": "lean4-470d5ce-type_checker",
    "file": "trusted-base/sources/lean4-470d5ce-type_checker/excerpt-whnf.txt",
    "sha256": "805515255f242cc39d1b3e7c2250e6d1432aff85576787c62c949ca600823a1d",
    "start": 1548,
    "end": 1689,
    "quote": "if (optional<expr> const & v = decl->get_value()) {\n            /* zeta-reduction */\n            return whnf_core(*v, cheap_rec, cheap_proj);",
    "note": "whnf_fvar: a let free variable reduces to whnf_core of its value (core_fvar_let)."
  },
  {
    "id": "K433",
    "source": "lean4-470d5ce-type_checker",
    "file": "trusted-base/sources/lean4-470d5ce-type_checker/excerpt-whnf.txt",
    "sha256": "805515255f242cc39d1b3e7c2250e6d1432aff85576787c62c949ca600823a1d",
    "start": 2138,
    "end": 2328,
    "quote": "if (mk_val.get_induct() != sname)\n        return none_expr();\n    unsigned nparams = mk_val.get_nparams();\n    if (nparams + idx < args.size())\n        return some_expr(args[nparams + idx]);",
    "note": "reduce_proj_core: only a constructor of the projection's structure, and the field is argument nparams + idx (reduceProjCore_eq_some_iff, reduceProjCore_ctorApp, reduceProjCore_other)."
  },
  {
    "id": "K434",
    "source": "lean4-470d5ce-type_checker",
    "file": "trusted-base/sources/lean4-470d5ce-type_checker/excerpt-whnf.txt",
    "sha256": "805515255f242cc39d1b3e7c2250e6d1432aff85576787c62c949ca600823a1d",
    "start": 2656,
    "end": 2772,
    "quote": "if (cheap_proj)\n        c = whnf_core(proj_expr(e), cheap_rec, cheap_proj);\n    else\n        c = whnf(proj_expr(e));",
    "note": "reduce_proj: the structure through whnf_core when cheap_proj, whnf otherwise (projWhnf)."
  },
  {
    "id": "K435",
    "source": "lean4-470d5ce-type_checker",
    "file": "trusted-base/sources/lean4-470d5ce-type_checker/excerpt-whnf.txt",
    "sha256": "805515255f242cc39d1b3e7c2250e6d1432aff85576787c62c949ca600823a1d",
    "start": 220,
    "end": 287,
    "quote": "if (v > std::numeric_limits<unsigned>::max())\n        return false;",
    "note": "to_proj_idx: indices above UINT_MAX are refused (toProjIdx)."
  },
  {
    "id": "K436",
    "source": "lean4-470d5ce-type_checker",
    "file": "trusted-base/sources/lean4-470d5ce-type_checker/excerpt-whnf.txt",
    "sha256": "805515255f242cc39d1b3e7c2250e6d1432aff85576787c62c949ca600823a1d",
    "start": 3221,
    "end": 3307,
    "quote": "case expr_kind::MData:\n        return whnf_core(mdata_expr(e), cheap_rec, cheap_proj);",
    "note": "whnf_core: metadata is stripped (core_mdata)."
  },
  {
    "id": "K437",
    "source": "lean4-470d5ce-type_checker",
    "file": "trusted-base/sources/lean4-470d5ce-type_checker/excerpt-whnf.txt",
    "sha256": "805515255f242cc39d1b3e7c2250e6d1432aff85576787c62c949ca600823a1d",
    "start": 3541,
    "end": 3643,
    "quote": "auto it = m_st->m_whnf_core.find(e);\n    if (it != m_st->m_whnf_core.end())\n        return it->second;",
    "note": "whnf_core: the cache is read by every call, keyed on the term alone, whatever the cheap flags (cachedCore)."
  },
  {
    "id": "K438",
    "source": "lean4-470d5ce-type_checker",
    "file": "trusted-base/sources/lean4-470d5ce-type_checker/excerpt-whnf.txt",
    "sha256": "805515255f242cc39d1b3e7c2250e6d1432aff85576787c62c949ca600823a1d",
    "start": 4092,
    "end": 4216,
    "quote": "while (is_lambda(binding_body(f)) && m < num_args) {\n                f = binding_body(f);\n                m++;\n            }",
    "note": "whnf_core beta: as many leading lambdas as there are arguments (beta, DeBruijn.peel)."
  },
  {
    "id": "K439",
    "source": "lean4-470d5ce-type_checker",
    "file": "trusted-base/sources/lean4-470d5ce-type_checker/excerpt-whnf.txt",
    "sha256": "805515255f242cc39d1b3e7c2250e6d1432aff85576787c62c949ca600823a1d",
    "start": 4269,
    "end": 4384,
    "quote": "r = whnf_core(mk_rev_app(instantiate(binding_body(f), m, args.data() + (num_args - m)), num_args - m, args.data()),",
    "note": "whnf_core beta: instantiate the body with the consumed arguments, re-apply the rest (beta, beta_lams)."
  },
  {
    "id": "K440",
    "source": "lean4-470d5ce-type_checker",
    "file": "trusted-base/sources/lean4-470d5ce-type_checker/excerpt-whnf.txt",
    "sha256": "805515255f242cc39d1b3e7c2250e6d1432aff85576787c62c949ca600823a1d",
    "start": 4443,
    "end": 4534,
    "quote": "} else if (f == f0) {\n            if (auto r = reduce_recursor(e, cheap_rec, cheap_proj)) {",
    "note": "whnf_core: recursor and quotient reduction only when the head did not change (core_iota, core_stuck)."
  },
  {
    "id": "K441",
    "source": "lean4-470d5ce-type_checker",
    "file": "trusted-base/sources/lean4-470d5ce-type_checker/excerpt-whnf.txt",
    "sha256": "805515255f242cc39d1b3e7c2250e6d1432aff85576787c62c949ca600823a1d",
    "start": 4946,
    "end": 5024,
    "quote": "r = whnf_core(mk_rev_app(f, args.size(), args.data()), cheap_rec, cheap_proj);",
    "note": "whnf_core: a changed head re-applied to the arguments (core_head)."
  },
  {
    "id": "K442",
    "source": "lean4-470d5ce-type_checker",
    "file": "trusted-base/sources/lean4-470d5ce-type_checker/excerpt-whnf.txt",
    "sha256": "805515255f242cc39d1b3e7c2250e6d1432aff85576787c62c949ca600823a1d",
    "start": 5089,
    "end": 5166,
    "quote": "r = whnf_core(instantiate(let_body(e), let_value(e)), cheap_rec, cheap_proj);",
    "note": "whnf_core: zeta through instantiate (core_let, zeta_subst)."
  },
  {
    "id": "K443",
    "source": "lean4-470d5ce-type_checker",
    "file": "trusted-base/sources/lean4-470d5ce-type_checker/excerpt-whnf.txt",
    "sha256": "805515255f242cc39d1b3e7c2250e6d1432aff85576787c62c949ca600823a1d",
    "start": 5193,
    "end": 5274,
    "quote": "if (!cheap_rec && !cheap_proj) {\n        m_st->m_whnf_core.insert(mk_pair(e, r));",
    "note": "whnf_core: the cache is written only with both cheap flags off (FullCache, cachedCore_cases)."
  },
  {
    "id": "K444",
    "source": "lean4-470d5ce-type_checker",
    "file": "trusted-base/sources/lean4-470d5ce-type_checker/excerpt-whnf.txt",
    "sha256": "805515255f242cc39d1b3e7c2250e6d1432aff85576787c62c949ca600823a1d",
    "start": 5723,
    "end": 5799,
    "quote": "if (info->has_value() && length(const_levels(f)) == info->get_num_lparams())",
    "note": "is_delta: a constant with a value and the right number of universe levels (isDelta, unfold_eq_some_iff, unfold_levels)."
  },
  {
    "id": "K445",
    "source": "lean4-470d5ce-type_checker",
    "file": "trusted-base/sources/lean4-470d5ce-type_checker/excerpt-whnf.txt",
    "sha256": "805515255f242cc39d1b3e7c2250e6d1432aff85576787c62c949ca600823a1d",
    "start": 6228,
    "end": 6424,
    "quote": "auto it = m_st->m_unfold.find(e);\n                if (it != m_st->m_unfold.end())\n                    return some_expr(it->second);\n                expr result = instantiate_value_lparams(*d, us);",
    "note": "unfold_definition_core: the unfold cache, keyed on the constant (unfoldCoreCached, unfoldCache_eq)."
  },
  {
    "id": "K446",
    "source": "lean4-470d5ce-type_checker",
    "file": "trusted-base/sources/lean4-470d5ce-type_checker/excerpt-whnf.txt",
    "sha256": "805515255f242cc39d1b3e7c2250e6d1432aff85576787c62c949ca600823a1d",
    "start": 6841,
    "end": 7006,
    "quote": "if (auto f  = unfold_definition_core(f0)) {\n            buffer<expr> args;\n            get_app_rev_args(e, args);\n            return some_expr(mk_rev_app(*f, args));",
    "note": "unfold_definition: the head unfolded, the arguments re-applied (unfoldDefinition)."
  },
  {
    "id": "K447",
    "source": "lean4-470d5ce-type_checker",
    "file": "trusted-base/sources/lean4-470d5ce-type_checker/excerpt-whnf.txt",
    "sha256": "805515255f242cc39d1b3e7c2250e6d1432aff85576787c62c949ca600823a1d",
    "start": 7932,
    "end": 8149,
    "quote": "expr t1 = whnf_core(t);\n        if (auto v = reduce_nat(t1)) {\n            m_st->m_whnf.insert(mk_pair(e, *v));\n            return *v;\n        } else if (auto next_t = unfold_definition(t1)) {\n            t = *next_t;",
    "note": "whnf: the loop of whnf_core, reduce_nat and unfold_definition (loopStep, whnf_nf)."
  },
  {
    "id": "K448",
    "source": "lean4-470d5ce-type_checker",
    "file": "trusted-base/sources/lean4-470d5ce-type_checker/excerpt-whnf.txt",
    "sha256": "805515255f242cc39d1b3e7c2250e6d1432aff85576787c62c949ca600823a1d",
    "start": 7455,
    "end": 7513,
    "quote": "case expr_kind::MData:\n        return whnf(mdata_expr(e));",
    "note": "whnf: the easy cases, metadata stripped (whnfStep)."
  },
  {
    "id": "K449",
    "source": "lean4-470d5ce-declaration_h",
    "file": "trusted-base/sources/lean4-470d5ce-declaration_h/excerpt-whnf.txt",
    "sha256": "284449213c39eb46156fddf0b3d83c79d488e30c626825cdce0abb4ba6b3105d",
    "start": 220,
    "end": 350,
    "quote": "bool has_value(bool allow_opaque = false) const {\n        return is_theorem() || is_definition() || (allow_opaque && is_opaque());",
    "note": "has_value: theorems and definitions, opaque constants only on request, which is_delta never makes (Kind.hasValue, unfold_kind, unfold_opaque, unfold_thm)."
  },
  {
    "id": "K450",
    "source": "lean4-470d5ce-quot_h",
    "file": "trusted-base/sources/lean4-470d5ce-quot_h/excerpt.txt",
    "sha256": "3a5bc3dce416240c193a74a3bdf1a027aff8c8225f083b9f33d136c4fad29553",
    "start": 220,
    "end": 415,
    "quote": "if (const_name(fn) == *quot_consts::g_quot_lift) {\n        mk_pos  = 5;\n        arg_pos = 3;\n    } else if (const_name(fn) == *quot_consts::g_quot_ind) {\n        mk_pos  = 4;\n        arg_pos = 3;",
    "note": "quot_reduce_rec: Quot.lift has its premise at 5 and its function at 3, Quot.ind at 4 and 3 (quotPos, quotPos_eq_some_iff)."
  },
  {
    "id": "K451",
    "source": "lean4-470d5ce-quot_h",
    "file": "trusted-base/sources/lean4-470d5ce-quot_h/excerpt.txt",
    "sha256": "3a5bc3dce416240c193a74a3bdf1a027aff8c8225f083b9f33d136c4fad29553",
    "start": 577,
    "end": 753,
    "quote": "expr mk = whnf(args[mk_pos]);\n    expr const & mk_fn = get_app_fn(mk);\n    if (!is_constant(mk_fn) || const_name(mk_fn) != *quot_consts::g_quot_mk || get_app_num_args(mk) != 3)",
    "note": "quot_reduce_rec: the premise through whnf must be Quot.mk with exactly three arguments (isQuotMk_iff)."
  },
  {
    "id": "K452",
    "source": "lean4-470d5ce-quot_h",
    "file": "trusted-base/sources/lean4-470d5ce-quot_h/excerpt.txt",
    "sha256": "3a5bc3dce416240c193a74a3bdf1a027aff8c8225f083b9f33d136c4fad29553",
    "start": 823,
    "end": 891,
    "quote": "expr r = mk_app(f, app_arg(mk));\n    unsigned elim_arity = mk_pos+1;",
    "note": "quot_reduce_rec: the function applied to Quot.mk's last argument, then the arguments after the premise (quotReduce_eq_some_iff)."
  },
  {
    "id": "K453",
    "source": "lean4-470d5ce-quot",
    "file": "trusted-base/sources/lean4-470d5ce-quot/excerpt.txt",
    "sha256": "05dda1f641003a2738a191a8024f39c85f29743f2883ff2b2e151d82a558b010",
    "start": 220,
    "end": 272,
    "quote": "quot_consts::g_quot_lift = new name{\"Quot\", \"lift\"};",
    "note": "The quotient constants are named Quot, Quot.mk, Quot.lift, Quot.ind (quotLiftN, quotIndN, quotMkN)."
  },
  {
    "id": "K454",
    "source": "lean4-470d5ce-instantiate",
    "file": "trusted-base/sources/lean4-470d5ce-instantiate/excerpt-whnf.txt",
    "sha256": "3b1bfb47f86a3309606bc1b6bfa6ac0a57dba8fdec6eabf35829048c4e92b397",
    "start": 220,
    "end": 379,
    "quote": "if (is_nil(ls) || !has_param_univ(info.get_value()))\n        return info.get_value();\n    return instantiate_lparams(info.get_value(), info.get_lparams(), ls);",
    "note": "instantiate_value_lparams: the value at the constant's levels; the two shortcuts are identities (instantiateValue, instantiateValue_eq)."
  },
  {
    "id": "K460",
    "source": "lean4-470d5ce-type_checker",
    "file": "trusted-base/sources/lean4-470d5ce-type_checker/excerpt-infer.txt",
    "sha256": "96e2656425a62e0dd0dbafd8853c55829964554d79df9e548e67a3ce8ce2ed9f",
    "start": 220,
    "end": 461,
    "quote": "expr type_checker::ensure_pi_core(expr e, expr const & s) {\n    if (is_pi(e))\n        return e;\n    auto new_e = whnf(e);\n    if (is_pi(new_e)) {\n        return new_e;\n    } else {\n        throw function_expected_exception(env(), m_lctx, s);",
    "note": "ensure_pi_core: the term itself if it is a Pi, else its whnf if that is, else a throw (ensurePi)."
  },
  {
    "id": "K461",
    "source": "lean4-470d5ce-type_checker",
    "file": "trusted-base/sources/lean4-470d5ce-type_checker/excerpt-infer.txt",
    "sha256": "96e2656425a62e0dd0dbafd8853c55829964554d79df9e548e67a3ce8ce2ed9f",
    "start": 471,
    "end": 595,
    "quote": "void type_checker::check_level(level const & l) {\n    if (m_lparams) {\n        if (auto n2 = get_undef_param(l, *m_lparams))",
    "note": "check_level: only when the checker has level parameters, no parameter outside them (checkLevel, undefParam)."
  },
  {
    "id": "K462",
    "source": "lean4-470d5ce-type_checker",
    "file": "trusted-base/sources/lean4-470d5ce-type_checker/excerpt-infer.txt",
    "sha256": "96e2656425a62e0dd0dbafd8853c55829964554d79df9e548e67a3ce8ce2ed9f",
    "start": 1044,
    "end": 1146,
    "quote": "if (!infer_only) {\n        if (info.is_unsafe() && m_definition_safety != definition_safety::unsafe) {",
    "note": "infer_constant: the unsafe check runs only in checking mode (safetyOK; constCheck against constOnly)."
  },
  {
    "id": "K463",
    "source": "lean4-470d5ce-type_checker",
    "file": "trusted-base/sources/lean4-470d5ce-type_checker/excerpt-infer.txt",
    "sha256": "96e2656425a62e0dd0dbafd8853c55829964554d79df9e548e67a3ce8ce2ed9f",
    "start": 1333,
    "end": 1481,
    "quote": "if (info.is_definition() && info.to_definition_val().get_safety() == definition_safety::partial && m_definition_safety == definition_safety::safe) {",
    "note": "infer_constant: the partial check, checking mode only (safetyOK)."
  },
  {
    "id": "K464",
    "source": "lean4-470d5ce-type_checker",
    "file": "trusted-base/sources/lean4-470d5ce-type_checker/excerpt-infer.txt",
    "sha256": "96e2656425a62e0dd0dbafd8853c55829964554d79df9e548e67a3ce8ce2ed9f",
    "start": 1695,
    "end": 1761,
    "quote": "for (level const & l : ls) {\n            check_level(l);\n        }",
    "note": "infer_constant: check_level on every level, checking mode only (constCheck)."
  },
  {
    "id": "K465",
    "source": "lean4-470d5ce-type_checker",
    "file": "trusted-base/sources/lean4-470d5ce-type_checker/excerpt-infer.txt",
    "sha256": "96e2656425a62e0dd0dbafd8853c55829964554d79df9e548e67a3ce8ce2ed9f",
    "start": 2093,
    "end": 2186,
    "quote": "if (!infer_only) {\n            ensure_sort_core(infer_type_core(d, infer_only), d);\n        }",
    "note": "infer_lambda: the binder domain must have a sort as type, checking mode only (lamStepCheck against lamStepOnly)."
  },
  {
    "id": "K466",
    "source": "lean4-470d5ce-type_checker",
    "file": "trusted-base/sources/lean4-470d5ce-type_checker/excerpt-infer.txt",
    "sha256": "96e2656425a62e0dd0dbafd8853c55829964554d79df9e548e67a3ce8ce2ed9f",
    "start": 2635,
    "end": 2697,
    "quote": "expr t1 = ensure_sort_core(infer_type_core(d, infer_only), d);",
    "note": "infer_pi: the domain is inferred and ensure_sort-ed in both modes, because its level is needed (piStep has no mode condition)."
  },
  {
    "id": "K467",
    "source": "lean4-470d5ce-type_checker",
    "file": "trusted-base/sources/lean4-470d5ce-type_checker/excerpt-infer.txt",
    "sha256": "96e2656425a62e0dd0dbafd8853c55829964554d79df9e548e67a3ce8ce2ed9f",
    "start": 2900,
    "end": 3171,
    "quote": "e = instantiate_rev(e, fvars.size(), fvars.data());\n    expr s  = ensure_sort_core(infer_type_core(e, infer_only), e);\n    level r = sort_level(s);\n    unsigned i = fvars.size();\n    while (i > 0) {\n        --i;\n        r = mk_imax(us[i], r);\n    }\n    return mk_sort(r);",
    "note": "infer_pi: Sort of mk_imax folded from the last domain level out over the codomain level (piEnd, us.foldr mkImax l; pi_imax_example)."
  },
  {
    "id": "K468",
    "source": "lean4-470d5ce-type_checker",
    "file": "trusted-base/sources/lean4-470d5ce-type_checker/excerpt-infer.txt",
    "sha256": "96e2656425a62e0dd0dbafd8853c55829964554d79df9e548e67a3ce8ce2ed9f",
    "start": 3434,
    "end": 3642,
    "quote": "if (!infer_only) {\n        expr f_type = ensure_pi_core(infer_type_core(app_fn(e), infer_only), e);\n        expr a_type = infer_type_core(app_arg(e), infer_only);\n        expr d_type = binding_domain(f_type);",
    "note": "infer_app, checking path: the function type through ensure_pi, the argument inferred (appCheck)."
  },
  {
    "id": "K469",
    "source": "lean4-470d5ce-type_checker",
    "file": "trusted-base/sources/lean4-470d5ce-type_checker/excerpt-infer.txt",
    "sha256": "96e2656425a62e0dd0dbafd8853c55829964554d79df9e548e67a3ce8ce2ed9f",
    "start": 3975,
    "end": 4168,
    "quote": "} else if (!is_def_eq(a_type, d_type)) {\n            throw app_type_mismatch_exception(env(), m_lctx, e, f_type, a_type);\n        }\n        return instantiate(binding_body(f_type), app_arg(e));",
    "note": "infer_app, checking path: the argument type is_def_eq to the domain, the result the body instantiated with the argument (appCheck, app_check_iff)."
  },
  {
    "id": "K470",
    "source": "lean4-470d5ce-type_checker",
    "file": "trusted-base/sources/lean4-470d5ce-type_checker/excerpt-infer.txt",
    "sha256": "96e2656425a62e0dd0dbafd8853c55829964554d79df9e548e67a3ce8ce2ed9f",
    "start": 4265,
    "end": 4807,
    "quote": "expr f_type    = infer_type_core(f, true);\n        unsigned j        = 0;\n        unsigned nargs    = args.size();\n        for (unsigned i = 0; i < nargs; i++) {\n            if (is_pi(f_type)) {\n                f_type = binding_body(f_type);\n            } else {\n                f_type = instantiate_rev(f_type, i-j, args.data()+j);\n                f_type = ensure_pi_core(f_type, e);\n                f_type = binding_body(f_type);\n                j = i;\n            }\n        }\n        return instantiate_rev(f_type, nargs-j, args.data()+j);",
    "note": "infer_app, infer-only path: one pass over the spine, the arguments never inferred, the codomain instantiated in batches (appLoop, appOnlyType; appOnly_snoc)."
  },
  {
    "id": "K471",
    "source": "lean4-470d5ce-type_checker",
    "file": "trusted-base/sources/lean4-470d5ce-type_checker/excerpt-infer.txt",
    "sha256": "96e2656425a62e0dd0dbafd8853c55829964554d79df9e548e67a3ce8ce2ed9f",
    "start": 5159,
    "end": 5356,
    "quote": "if (!infer_only) {\n            ensure_sort_core(infer_type_core(type, infer_only), type);\n            expr val_type = infer_type_core(val, infer_only);\n            if (!is_def_eq(val_type, type)) {",
    "note": "infer_let: the declared type has a sort as type and the value type is_def_eq to it, checking mode only (letStepCheck)."
  },
  {
    "id": "K472",
    "source": "lean4-470d5ce-type_checker",
    "file": "trusted-base/sources/lean4-470d5ce-type_checker/excerpt-infer.txt",
    "sha256": "96e2656425a62e0dd0dbafd8853c55829964554d79df9e548e67a3ce8ce2ed9f",
    "start": 5805,
    "end": 5940,
    "quote": "r = cheap_beta_reduce(r); // use `cheap_beta_reduce` (to try) to reduce number of dependencies\n    return m_lctx.mk_pi(fvars, r, true);",
    "note": "infer_let: mk_pi with remove_dead_let, so a let the type does not use is dropped (letEnd, let_type)."
  },
  {
    "id": "K473",
    "source": "lean4-470d5ce-type_checker",
    "file": "trusted-base/sources/lean4-470d5ce-type_checker/excerpt-infer.txt",
    "sha256": "96e2656425a62e0dd0dbafd8853c55829964554d79df9e548e67a3ce8ce2ed9f",
    "start": 6361,
    "end": 6428,
    "quote": "if (v > std::numeric_limits<unsigned>::max())\n        return false;",
    "note": "to_proj_idx: the field index must fit in 32 bits (the premise idx < 2^32 of Derive.proj)."
  },
  {
    "id": "K474",
    "source": "lean4-470d5ce-type_checker",
    "file": "trusted-base/sources/lean4-470d5ce-type_checker/excerpt-infer.txt",
    "sha256": "96e2656425a62e0dd0dbafd8853c55829964554d79df9e548e67a3ce8ce2ed9f",
    "start": 6557,
    "end": 6617,
    "quote": "expr type = whnf(infer_type_core(proj_expr(e), infer_only));",
    "note": "infer_proj: the projected term is inferred in the current mode and its type whnf-ed (Derive.proj)."
  },
  {
    "id": "K475",
    "source": "lean4-470d5ce-type_checker",
    "file": "trusted-base/sources/lean4-470d5ce-type_checker/excerpt-infer.txt",
    "sha256": "96e2656425a62e0dd0dbafd8853c55829964554d79df9e548e67a3ce8ce2ed9f",
    "start": 6929,
    "end": 7013,
    "quote": "if (I_name != proj_sname(e))\n        throw invalid_proj_exception(env(), m_lctx, e);",
    "note": "infer_proj: the head constant must be the projection structure (I = s)."
  },
  {
    "id": "K476",
    "source": "lean4-470d5ce-type_checker",
    "file": "trusted-base/sources/lean4-470d5ce-type_checker/excerpt-infer.txt",
    "sha256": "96e2656425a62e0dd0dbafd8853c55829964554d79df9e548e67a3ce8ce2ed9f",
    "start": 7205,
    "end": 7302,
    "quote": "if (length(I_val.get_cnstrs()) != 1 || args.size() != I_val.get_nparams() + I_val.get_nindices())",
    "note": "infer_proj: one constructor, and all parameters and indices applied (ind.ctors = [k], the length premise)."
  },
  {
    "id": "K477",
    "source": "lean4-470d5ce-type_checker",
    "file": "trusted-base/sources/lean4-470d5ce-type_checker/excerpt-infer.txt",
    "sha256": "96e2656425a62e0dd0dbafd8853c55829964554d79df9e548e67a3ce8ce2ed9f",
    "start": 7428,
    "end": 7731,
    "quote": "expr r = instantiate_type_lparams(c_info, const_levels(I));\n    for (unsigned i = 0; i < I_val.get_nparams(); i++) {\n        lean_assert(i < args.size());\n        r = whnf(r);\n        if (!is_pi(r)) throw invalid_proj_exception(env(), m_lctx, e);\n        r = instantiate(binding_body(r), args[i]);\n    }",
    "note": "infer_proj: the constructor type at the structure levels, instantiated with the parameters (paramsLoop)."
  },
  {
    "id": "K478",
    "source": "lean4-470d5ce-type_checker",
    "file": "trusted-base/sources/lean4-470d5ce-type_checker/excerpt-infer.txt",
    "sha256": "96e2656425a62e0dd0dbafd8853c55829964554d79df9e548e67a3ce8ce2ed9f",
    "start": 7912,
    "end": 8216,
    "quote": "if (has_loose_bvars(binding_body(r))) {\n            if (is_prop_type && !is_prop(binding_domain(r)))\n                throw invalid_proj_exception(env(), m_lctx, e);\n            r = instantiate(binding_body(r), mk_proj(I_name, i, proj_expr(e)));\n        } else {\n            r = binding_body(r);\n        }",
    "note": "infer_proj: a dependent earlier field is replaced by its projection, and out of a proof it must be a proof (fieldsDep, fieldsNonDep; proj_example)."
  },
  {
    "id": "K479",
    "source": "lean4-470d5ce-type_checker",
    "file": "trusted-base/sources/lean4-470d5ce-type_checker/excerpt-infer.txt",
    "sha256": "96e2656425a62e0dd0dbafd8853c55829964554d79df9e548e67a3ce8ce2ed9f",
    "start": 8227,
    "end": 8333,
    "quote": "r = whnf(r);\n    if (!is_pi(r)) throw invalid_proj_exception(env(), m_lctx, e);\n    r = binding_domain(r);",
    "note": "infer_proj: the answer is the domain of the remaining Pi (Derive.proj, proj_inv)."
  },
  {
    "id": "K480",
    "source": "lean4-470d5ce-type_checker",
    "file": "trusted-base/sources/lean4-470d5ce-type_checker/excerpt-infer.txt",
    "sha256": "96e2656425a62e0dd0dbafd8853c55829964554d79df9e548e67a3ce8ce2ed9f",
    "start": 8782,
    "end": 8952,
    "quote": "if (has_loose_bvars(e))\n        throw kernel_exception(env(), \"type checker does not support loose bound variables, replace them with free variables before invoking it\");",
    "note": "infer_type_core: a term with a loose bound variable is rejected at entry (the range premise of every non-atomic rule)."
  },
  {
    "id": "K481",
    "source": "lean4-470d5ce-type_checker",
    "file": "trusted-base/sources/lean4-470d5ce-type_checker/excerpt-infer.txt",
    "sha256": "96e2656425a62e0dd0dbafd8853c55829964554d79df9e548e67a3ce8ce2ed9f",
    "start": 9223,
    "end": 9483,
    "quote": "case expr_kind::Lit:      r = infer_lit(e); break;\n    case expr_kind::MData:    r = infer_type_core(mdata_expr(e), infer_only); break;\n    case expr_kind::Proj:     r = infer_proj(e, infer_only); break;\n    case expr_kind::FVar:     r = infer_fvar(e);  break;",
    "note": "The dispatch: literals, metadata (transparent, same mode), projections, free variables (lit, mdata, proj, fvar)."
  },
  {
    "id": "K482",
    "source": "lean4-470d5ce-type_checker",
    "file": "trusted-base/sources/lean4-470d5ce-type_checker/excerpt-infer.txt",
    "sha256": "96e2656425a62e0dd0dbafd8853c55829964554d79df9e548e67a3ce8ce2ed9f",
    "start": 9677,
    "end": 9811,
    "quote": "case expr_kind::Sort:\n        if (!infer_only) check_level(sort_level(e));\n        r = mk_sort(mk_succ(sort_level(e)));\n        break;",
    "note": "Sort l : Sort (succ l); check_level only in checking mode (sortCheck against sortOnly)."
  },
  {
    "id": "K483",
    "source": "lean4-470d5ce-type_checker",
    "file": "trusted-base/sources/lean4-470d5ce-type_checker/excerpt-infer.txt",
    "sha256": "96e2656425a62e0dd0dbafd8853c55829964554d79df9e548e67a3ce8ce2ed9f",
    "start": 9816,
    "end": 10201,
    "quote": "case expr_kind::Const:    r = infer_constant(e, infer_only);       break;\n    case expr_kind::Lambda:   r = infer_lambda(e, infer_only);         break;\n    case expr_kind::Pi:       r = infer_pi(e, infer_only);             break;\n    case expr_kind::App:      r = infer_app(e, infer_only);            break;\n    case expr_kind::Let:      r = infer_let(e, infer_only);            break;",
    "note": "The dispatch: constants, lambdas, Pis, applications and lets, the mode passed down (const, lam, pi, app, letIn)."
  },
  {
    "id": "K484",
    "source": "lean4-470d5ce-type_checker",
    "file": "trusted-base/sources/lean4-470d5ce-type_checker/excerpt-infer.txt",
    "sha256": "96e2656425a62e0dd0dbafd8853c55829964554d79df9e548e67a3ce8ce2ed9f",
    "start": 10284,
    "end": 10370,
    "quote": "expr type_checker::infer_type(expr const & e) {\n    return infer_type_core(e, true);\n}",
    "note": "infer_type is the infer-only mode (is_prop, proof irrelevance and the inductive module call it)."
  },
  {
    "id": "K485",
    "source": "lean4-470d5ce-type_checker",
    "file": "trusted-base/sources/lean4-470d5ce-type_checker/excerpt-infer.txt",
    "sha256": "96e2656425a62e0dd0dbafd8853c55829964554d79df9e548e67a3ce8ce2ed9f",
    "start": 10522,
    "end": 10679,
    "quote": "expr type_checker::check_ignore_undefined_universes(expr const & e) {\n    flet<names const *> updt(m_lparams, nullptr);\n    return infer_type_core(e, false);",
    "note": "check_ignore_undefined_universes: checking mode with no level parameters, so check_level passes (Checker.lparams = none)."
  },
  {
    "id": "K486",
    "source": "lean4-470d5ce-type_checker_h",
    "file": "trusted-base/sources/lean4-470d5ce-type_checker_h/excerpt-infer.txt",
    "sha256": "829dd151356175673946260f4c42f7859685a623158e574f47df8933c36ee6f4",
    "start": 220,
    "end": 294,
    "quote": "expr check(expr const & t) { return check_ignore_undefined_universes(t); }",
    "note": "check(e) with no level parameters is check_ignore_undefined_universes (what Lean.Kernel.check reaches)."
  },
  {
    "id": "K487",
    "source": "lean4-470d5ce-elab_environment",
    "file": "trusted-base/sources/lean4-470d5ce-elab_environment/excerpt.txt",
    "sha256": "85669383e486e06a02c9af7196345585fc831a45303c19aea8cf3a04cc743c5d",
    "start": 765,
    "end": 846,
    "quote": "return type_checker(env.to_kernel_env(), local_ctx(lctx)).check(expr(a)).steal();",
    "note": "Lean.Kernel.check builds a fresh checker over the given context and calls check(e): checking mode, no level parameters, safe (tests/InferDiff.lean)."
  },
  {
    "id": "K488",
    "source": "lean4-470d5ce-elab_environment",
    "file": "trusted-base/sources/lean4-470d5ce-elab_environment/excerpt.txt",
    "sha256": "85669383e486e06a02c9af7196345585fc831a45303c19aea8cf3a04cc743c5d",
    "start": 220,
    "end": 316,
    "quote": "return lean_box(type_checker(env.to_kernel_env(), local_ctx(lctx)).is_def_eq(expr(a), expr(b)));",
    "note": "Lean.Kernel.isDefEq: a fresh checker, is_def_eq; the oracle of the differential test and its probe of the infer-only path through proof irrelevance."
  },
  {
    "id": "K489",
    "source": "lean4-470d5ce-Expr_lean",
    "file": "trusted-base/sources/lean4-470d5ce-Expr_lean/excerpt-infer.txt",
    "sha256": "e4c9f170d4e069799055bd08089c7f4cb051f5a002c9b02f1d9e1e4f94018a5b",
    "start": 220,
    "end": 316,
    "quote": "def Literal.type : Literal → Expr\n  | .natVal _ => mkConst `Nat\n  | .strVal _ => mkConst `String",
    "note": "lit_type: Nat for a Nat literal, String for a string literal (natType; string literals are not modelled)."
  },
  {
    "id": "K490",
    "source": "lean4-470d5ce-type_checker",
    "file": "trusted-base/sources/lean4-470d5ce-type_checker/excerpt-defeq.txt",
    "sha256": "eefa8afa4548cecfaa18131a7a96ea661cf091fc7a1e1d6037c2bccaee831199",
    "start": 1690,
    "end": 1750,
    "quote": "if (t == s || succeeded_before(t, s))\n        return l_true;",
    "note": "quick_is_def_eq: structural equality or the success cache answers true (quick)."
  },
  {
    "id": "K491",
    "source": "lean4-470d5ce-type_checker",
    "file": "trusted-base/sources/lean4-470d5ce-type_checker/excerpt-defeq.txt",
    "sha256": "eefa8afa4548cecfaa18131a7a96ea661cf091fc7a1e1d6037c2bccaee831199",
    "start": 1819,
    "end": 1916,
    "quote": "case expr_kind::Lambda: case expr_kind::Pi:\n            return to_lbool(is_def_eq_binding(t, s));",
    "note": "quick_is_def_eq: two lambdas or two pis go to is_def_eq_binding (quick, bindLoop)."
  },
  {
    "id": "K492",
    "source": "lean4-470d5ce-type_checker",
    "file": "trusted-base/sources/lean4-470d5ce-type_checker/excerpt-defeq.txt",
    "sha256": "eefa8afa4548cecfaa18131a7a96ea661cf091fc7a1e1d6037c2bccaee831199",
    "start": 1959,
    "end": 2016,
    "quote": "return to_lbool(is_def_eq(sort_level(t), sort_level(s)));",
    "note": "quick_is_def_eq: two sorts by is_def_eq on levels, that is is_equivalent (quick, Deriv.sort)."
  },
  {
    "id": "K493",
    "source": "lean4-470d5ce-type_checker",
    "file": "trusted-base/sources/lean4-470d5ce-type_checker/excerpt-defeq.txt",
    "sha256": "eefa8afa4548cecfaa18131a7a96ea661cf091fc7a1e1d6037c2bccaee831199",
    "start": 2465,
    "end": 2511,
    "quote": "return to_lbool(lit_value(t) == lit_value(s));",
    "note": "quick_is_def_eq: two literals by value (quick)."
  },
  {
    "id": "K494",
    "source": "lean4-470d5ce-type_checker",
    "file": "trusted-base/sources/lean4-470d5ce-type_checker/excerpt-defeq.txt",
    "sha256": "eefa8afa4548cecfaa18131a7a96ea661cf091fc7a1e1d6037c2bccaee831199",
    "start": 220,
    "end": 265,
    "quote": "if (binding_domain(t) != binding_domain(s)) {",
    "note": "is_def_eq_binding: domains compared only when structurally different (domEq)."
  },
  {
    "id": "K495",
    "source": "lean4-470d5ce-type_checker",
    "file": "trusted-base/sources/lean4-470d5ce-type_checker/excerpt-defeq.txt",
    "sha256": "eefa8afa4548cecfaa18131a7a96ea661cf091fc7a1e1d6037c2bccaee831199",
    "start": 714,
    "end": 813,
    "quote": "subst.push_back(m_lctx.mk_local_decl(m_st->m_ngen, binding_name(s), *var_s_type, binding_info(s)));",
    "note": "is_def_eq_binding: a fresh free variable typed by the instantiated domain of s (bindOne)."
  },
  {
    "id": "K496",
    "source": "lean4-470d5ce-type_checker",
    "file": "trusted-base/sources/lean4-470d5ce-type_checker/excerpt-defeq.txt",
    "sha256": "eefa8afa4548cecfaa18131a7a96ea661cf091fc7a1e1d6037c2bccaee831199",
    "start": 843,
    "end": 887,
    "quote": "subst.push_back(*g_dont_care); // don't care",
    "note": "is_def_eq_binding: dontcare when neither body has a loose bound variable (bindOne, BindVar)."
  },
  {
    "id": "K497",
    "source": "lean4-470d5ce-type_checker",
    "file": "trusted-base/sources/lean4-470d5ce-type_checker/excerpt-defeq.txt",
    "sha256": "eefa8afa4548cecfaa18131a7a96ea661cf091fc7a1e1d6037c2bccaee831199",
    "start": 1336,
    "end": 1415,
    "quote": "is_def_eq(head(ls1), head(ls2)) &&\n            is_def_eq(tail(ls1), tail(ls2));",
    "note": "is_def_eq on level lists: pointwise is_equivalent (levelsEq)."
  },
  {
    "id": "K498",
    "source": "lean4-470d5ce-type_checker",
    "file": "trusted-base/sources/lean4-470d5ce-type_checker/excerpt-defeq.txt",
    "sha256": "eefa8afa4548cecfaa18131a7a96ea661cf091fc7a1e1d6037c2bccaee831199",
    "start": 2960,
    "end": 3075,
    "quote": "expr new_s  = mk_lambda(binding_name(s_type), binding_domain(s_type), mk_app(s, mk_bvar(0)), binding_info(s_type));",
    "note": "try_eta_expansion_core: s, whose type reduces to a pi, is expanded (etaCore, Deriv.eta)."
  },
  {
    "id": "K499",
    "source": "lean4-470d5ce-type_checker",
    "file": "trusted-base/sources/lean4-470d5ce-type_checker/excerpt-defeq.txt",
    "sha256": "eefa8afa4548cecfaa18131a7a96ea661cf091fc7a1e1d6037c2bccaee831199",
    "start": 3524,
    "end": 3655,
    "quote": "if (!is_non_rec_structure(env(), f_val.get_induct())) return false;\n    if (!is_def_eq(infer_type(t), infer_type(s))) return false;",
    "note": "try_eta_struct_core: a non-recursive structure, and the types equal (etaStructCore)."
  },
  {
    "id": "K500",
    "source": "lean4-470d5ce-type_checker",
    "file": "trusted-base/sources/lean4-470d5ce-type_checker/excerpt-defeq.txt",
    "sha256": "eefa8afa4548cecfaa18131a7a96ea661cf091fc7a1e1d6037c2bccaee831199",
    "start": 3787,
    "end": 3855,
    "quote": "expr proj = mk_proj(f_val.get_induct(), i - f_val.get_nparams(), t);",
    "note": "try_eta_struct_core: each field against the projection of t (fieldsLoop)."
  },
  {
    "id": "K501",
    "source": "lean4-470d5ce-type_checker",
    "file": "trusted-base/sources/lean4-470d5ce-type_checker/excerpt-defeq.txt",
    "sha256": "eefa8afa4548cecfaa18131a7a96ea661cf091fc7a1e1d6037c2bccaee831199",
    "start": 4304,
    "end": 4366,
    "quote": "if (is_def_eq(t_fn, s_fn) && t_args.size() == s_args.size()) {",
    "note": "is_def_eq_app: heads, then argument counts, then the arguments (defEqApp)."
  },
  {
    "id": "K502",
    "source": "lean4-470d5ce-type_checker",
    "file": "trusted-base/sources/lean4-470d5ce-type_checker/excerpt-defeq.txt",
    "sha256": "eefa8afa4548cecfaa18131a7a96ea661cf091fc7a1e1d6037c2bccaee831199",
    "start": 4815,
    "end": 4893,
    "quote": "expr t_type = infer_type(t);\n    if (!is_prop(t_type))\n        return l_undef;",
    "note": "is_def_eq_proof_irrel: only when is_prop holds for t's inferred type (proofIrrel, proofIrrel_fires)."
  },
  {
    "id": "K503",
    "source": "lean4-470d5ce-type_checker",
    "file": "trusted-base/sources/lean4-470d5ce-type_checker/excerpt-defeq.txt",
    "sha256": "eefa8afa4548cecfaa18131a7a96ea661cf091fc7a1e1d6037c2bccaee831199",
    "start": 5342,
    "end": 5388,
    "quote": "if (auto s_n_new = try_unfold_proj_app(s_n)) {",
    "note": "lazy_delta_reduction_step: with only t a delta target, a projection-headed s is reduced first (lazyStepG)."
  },
  {
    "id": "K504",
    "source": "lean4-470d5ce-type_checker",
    "file": "trusted-base/sources/lean4-470d5ce-type_checker/excerpt-defeq.txt",
    "sha256": "eefa8afa4548cecfaa18131a7a96ea661cf091fc7a1e1d6037c2bccaee831199",
    "start": 5837,
    "end": 5977,
    "quote": "int c = compare(d_t->get_hints(), d_s->get_hints());\n        if (c < 0) {\n            t_n = whnf_core(*unfold_definition(t_n), false, true);",
    "note": "lazy_delta_reduction_step: compare of the hints; c < 0 unfolds t (lazyStepG_lt)."
  },
  {
    "id": "K505",
    "source": "lean4-470d5ce-type_checker",
    "file": "trusted-base/sources/lean4-470d5ce-type_checker/excerpt-defeq.txt",
    "sha256": "eefa8afa4548cecfaa18131a7a96ea661cf091fc7a1e1d6037c2bccaee831199",
    "start": 6102,
    "end": 6190,
    "quote": "if (is_app(t_n) && is_app(s_n) && is_eqp(*d_t, *d_s) && d_t->get_hints().is_regular()) {",
    "note": "lazy_delta_reduction_step: the argument shortcut on the same regular definition (lazyArgs)."
  },
  {
    "id": "K506",
    "source": "lean4-470d5ce-type_checker",
    "file": "trusted-base/sources/lean4-470d5ce-type_checker/excerpt-defeq.txt",
    "sha256": "eefa8afa4548cecfaa18131a7a96ea661cf091fc7a1e1d6037c2bccaee831199",
    "start": 6460,
    "end": 6491,
    "quote": "if (!failed_before(t_n, s_n)) {",
    "note": "lazy_delta_reduction_step: the shortcut is skipped on a pair that failed before (lazyArgs)."
  },
  {
    "id": "K507",
    "source": "lean4-470d5ce-type_checker",
    "file": "trusted-base/sources/lean4-470d5ce-type_checker/excerpt-defeq.txt",
    "sha256": "eefa8afa4548cecfaa18131a7a96ea661cf091fc7a1e1d6037c2bccaee831199",
    "start": 6940,
    "end": 7029,
    "quote": "switch (quick_is_def_eq(t_n, s_n)) {\n    case l_true:  return reduction_status::DefEqual;",
    "note": "lazy_delta_reduction_step: quick_is_def_eq after the step (afterStep)."
  },
  {
    "id": "K508",
    "source": "lean4-470d5ce-type_checker",
    "file": "trusted-base/sources/lean4-470d5ce-type_checker/excerpt-defeq.txt",
    "sha256": "eefa8afa4548cecfaa18131a7a96ea661cf091fc7a1e1d6037c2bccaee831199",
    "start": 7688,
    "end": 7748,
    "quote": "if (is_nat_zero(t) && is_nat_zero(s))\n        return l_true;",
    "note": "is_def_eq_offset: zero against zero (offset, Deriv.natZero)."
  },
  {
    "id": "K509",
    "source": "lean4-470d5ce-type_checker",
    "file": "trusted-base/sources/lean4-470d5ce-type_checker/excerpt-defeq.txt",
    "sha256": "eefa8afa4548cecfaa18131a7a96ea661cf091fc7a1e1d6037c2bccaee831199",
    "start": 7478,
    "end": 7541,
    "quote": "if (get_app_fn(t) == *g_nat_succ && get_app_num_args(t) == 1) {",
    "note": "is_nat_succ: Nat.succ applied to one argument (isNatSucc)."
  },
  {
    "id": "K510",
    "source": "lean4-470d5ce-type_checker",
    "file": "trusted-base/sources/lean4-470d5ce-type_checker/excerpt-defeq.txt",
    "sha256": "eefa8afa4548cecfaa18131a7a96ea661cf091fc7a1e1d6037c2bccaee831199",
    "start": 8167,
    "end": 8226,
    "quote": "if ((!has_fvar(t_n) && !has_fvar(s_n)) || m_eager_reduce) {",
    "note": "lazy_delta_reduction: reduce_nat only without free variables or under eagerReduce (natStep)."
  },
  {
    "id": "K511",
    "source": "lean4-470d5ce-type_checker",
    "file": "trusted-base/sources/lean4-470d5ce-type_checker/excerpt-defeq.txt",
    "sha256": "eefa8afa4548cecfaa18131a7a96ea661cf091fc7a1e1d6037c2bccaee831199",
    "start": 8675,
    "end": 8722,
    "quote": "if (auto t = reduce_proj_core(t_n, sname, i)) {",
    "note": "lazy_delta_proj_reduction: the fields when both structures project (projFallback)."
  },
  {
    "id": "K512",
    "source": "lean4-470d5ce-type_checker",
    "file": "trusted-base/sources/lean4-470d5ce-type_checker/excerpt-defeq.txt",
    "sha256": "eefa8afa4548cecfaa18131a7a96ea661cf091fc7a1e1d6037c2bccaee831199",
    "start": 9062,
    "end": 9127,
    "quote": "if (is_string_lit(t) && is_app(s) && app_fn(s) == *g_string_mk) {",
    "note": "try_string_lit_expansion_core: a string literal against String.ofList (strCore)."
  },
  {
    "id": "K513",
    "source": "lean4-470d5ce-type_checker",
    "file": "trusted-base/sources/lean4-470d5ce-type_checker/excerpt-defeq.txt",
    "sha256": "eefa8afa4548cecfaa18131a7a96ea661cf091fc7a1e1d6037c2bccaee831199",
    "start": 9576,
    "end": 9680,
    "quote": "if (ctor_val.get_nfields() != 0)\n        return false;\n    return is_def_eq_core(t_type, infer_type(s));",
    "note": "is_def_eq_unit_like: a field-less constructor, then t's reduced type against s's type (unitLike)."
  },
  {
    "id": "K514",
    "source": "lean4-470d5ce-type_checker",
    "file": "trusted-base/sources/lean4-470d5ce-type_checker/excerpt-defeq.txt",
    "sha256": "eefa8afa4548cecfaa18131a7a96ea661cf091fc7a1e1d6037c2bccaee831199",
    "start": 10129,
    "end": 10200,
    "quote": "if ((!has_fvar(t) || m_eager_reduce) && is_constant(s, *g_bool_true)) {",
    "note": "is_def_eq_core: the Bool.true shortcut reads only s (boolTrueStep)."
  },
  {
    "id": "K515",
    "source": "lean4-470d5ce-type_checker",
    "file": "trusted-base/sources/lean4-470d5ce-type_checker/excerpt-defeq.txt",
    "sha256": "eefa8afa4548cecfaa18131a7a96ea661cf091fc7a1e1d6037c2bccaee831199",
    "start": 10649,
    "end": 10686,
    "quote": "expr t_n = whnf_core(t, false, true);",
    "note": "is_def_eq_core: whnf_core with cheap projections before lazy delta (coreStep)."
  },
  {
    "id": "K516",
    "source": "lean4-470d5ce-type_checker",
    "file": "trusted-base/sources/lean4-470d5ce-type_checker/excerpt-defeq.txt",
    "sha256": "eefa8afa4548cecfaa18131a7a96ea661cf091fc7a1e1d6037c2bccaee831199",
    "start": 11135,
    "end": 11216,
    "quote": "if (is_constant(t_n) && is_constant(s_n) && const_name(t_n) == const_name(s_n) &&",
    "note": "is_def_eq_core: equal constants with equivalent levels (atomSame)."
  },
  {
    "id": "K517",
    "source": "lean4-470d5ce-type_checker",
    "file": "trusted-base/sources/lean4-470d5ce-type_checker/excerpt-defeq.txt",
    "sha256": "eefa8afa4548cecfaa18131a7a96ea661cf091fc7a1e1d6037c2bccaee831199",
    "start": 11582,
    "end": 11654,
    "quote": "if (lazy_delta_proj_reduction(t_c, s_c, proj_sname(t_n), proj_idx(t_n)))",
    "note": "is_def_eq_core: two projections of the same field (projCase)."
  },
  {
    "id": "K518",
    "source": "lean4-470d5ce-type_checker",
    "file": "trusted-base/sources/lean4-470d5ce-type_checker/excerpt-defeq.txt",
    "sha256": "eefa8afa4548cecfaa18131a7a96ea661cf091fc7a1e1d6037c2bccaee831199",
    "start": 11834,
    "end": 11926,
    "quote": "if (!is_eqp(t_n_n, t_n) || !is_eqp(s_n_n, s_n))\n        return is_def_eq_core(t_n_n, s_n_n);",
    "note": "is_def_eq_core: whnf_core with full projections, restart if either side changed (afterLazy)."
  },
  {
    "id": "K519",
    "source": "lean4-470d5ce-type_checker",
    "file": "trusted-base/sources/lean4-470d5ce-type_checker/excerpt-defeq.txt",
    "sha256": "eefa8afa4548cecfaa18131a7a96ea661cf091fc7a1e1d6037c2bccaee831199",
    "start": 12154,
    "end": 12204,
    "quote": "if (try_eta_struct(t_n, s_n))\n        return true;",
    "note": "is_def_eq_core: structure eta after eta (tail)."
  },
  {
    "id": "K520",
    "source": "lean4-470d5ce-type_checker",
    "file": "trusted-base/sources/lean4-470d5ce-type_checker/excerpt-defeq.txt",
    "sha256": "eefa8afa4548cecfaa18131a7a96ea661cf091fc7a1e1d6037c2bccaee831199",
    "start": 12442,
    "end": 12512,
    "quote": "bool r = is_def_eq_core(t, s);\n    if (r)\n        cache_success(t, s);",
    "note": "is_def_eq: core, then cache_success on success (isDefEqOf)."
  },
  {
    "id": "K521",
    "source": "lean4-470d5ce-type_checker_h",
    "file": "trusted-base/sources/lean4-470d5ce-type_checker_h/excerpt-defeq.txt",
    "sha256": "c721372bb1cf621805e53b86f64dce70ba4131aeb9d2266a173b950990c94e41",
    "start": 220,
    "end": 288,
    "quote": "return try_eta_expansion_core(t, s) || try_eta_expansion_core(s, t);",
    "note": "try_eta_expansion: both orders (eta, eta_both)."
  },
  {
    "id": "K522",
    "source": "lean4-470d5ce-type_checker_h",
    "file": "trusted-base/sources/lean4-470d5ce-type_checker_h/excerpt-defeq.txt",
    "sha256": "c721372bb1cf621805e53b86f64dce70ba4131aeb9d2266a173b950990c94e41",
    "start": 423,
    "end": 485,
    "quote": "return try_eta_struct_core(t, s) || try_eta_struct_core(s, t);",
    "note": "try_eta_struct: both orders (etaStruct, etaStruct_both)."
  },
  {
    "id": "K523",
    "source": "lean4-470d5ce-declaration",
    "file": "trusted-base/sources/lean4-470d5ce-declaration/excerpt-defeq.txt",
    "sha256": "0bd1dc5012864fb0106f1cd40b775913d8c6470c9323df7602014398fda2c8d5",
    "start": 220,
    "end": 402,
    "quote": "if (h1.get_height() == h2.get_height())\n                return 0; /* unfold both */\n            else if (h1.get_height() > h2.get_height())\n                return -1; /* unfold f1 */",
    "note": "compare: two regular hints, the greater height unfolded first, both on a tie (cmpHints, cmpHints_regular)."
  },
  {
    "id": "K524",
    "source": "lean4-470d5ce-declaration",
    "file": "trusted-base/sources/lean4-470d5ce-declaration/excerpt-defeq.txt",
    "sha256": "0bd1dc5012864fb0106f1cd40b775913d8c6470c9323df7602014398fda2c8d5",
    "start": 551,
    "end": 640,
    "quote": "if (h1.kind() == reducibility_hints_kind::Opaque) {\n            return 1; /* reduce f2 */",
    "note": "compare: opaque hints are unfolded last (cmpHints)."
  },
  {
    "id": "K525",
    "source": "lean4-470d5ce-declaration",
    "file": "trusted-base/sources/lean4-470d5ce-declaration/excerpt-defeq.txt",
    "sha256": "0bd1dc5012864fb0106f1cd40b775913d8c6470c9323df7602014398fda2c8d5",
    "start": 1089,
    "end": 1228,
    "quote": "if (is_definition())\n        return static_cast<reducibility_hints const &>(cnstr_get_ref(to_val(), 2));\n    else\n        return *g_opaque;",
    "note": "get_hints: a theorem's hints are opaque (hintsOf, hintsOf_thm)."
  },
  {
    "id": "K530",
    "source": "lean4-470d5ce-environment",
    "file": "trusted-base/sources/lean4-470d5ce-environment/excerpt-env.txt",
    "sha256": "28f48b0f1c7b8d5e387af103ab58f1b21a270c342f6d1906a7e2749650f3a4f7",
    "start": 220,
    "end": 356,
    "quote": "static void check_name(environment const & env, name const & n) {\n    if (env.find(n))\n        throw already_declared_exception(env, n);",
    "note": "check_name: a name already in the environment is rejected; the only name check of the add paths (Header.fresh; no reserved-name test here)."
  },
  {
    "id": "K531",
    "source": "lean4-470d5ce-environment",
    "file": "trusted-base/sources/lean4-470d5ce-environment/excerpt-env.txt",
    "sha256": "28f48b0f1c7b8d5e387af103ab58f1b21a270c342f6d1906a7e2749650f3a4f7",
    "start": 620,
    "end": 673,
    "quote": "if (std::find(ls.begin(), ls.end(), p) != ls.end()) {",
    "note": "check_duplicated_univ_params: each parameter must not occur again in the rest of the list (noDupParams, noDupParams_iff)."
  },
  {
    "id": "K532",
    "source": "lean4-470d5ce-environment",
    "file": "trusted-base/sources/lean4-470d5ce-environment/excerpt-env.txt",
    "sha256": "28f48b0f1c7b8d5e387af103ab58f1b21a270c342f6d1906a7e2749650f3a4f7",
    "start": 1039,
    "end": 1179,
    "quote": "static void check_constant_val(environment const & env, constant_val const & v, type_checker & checker) {\n    check_name(env, v.get_name());",
    "note": "check_constant_val starts with check_name against the environment the checker was built over (checkConstVal, Header)."
  },
  {
    "id": "K533",
    "source": "lean4-470d5ce-environment",
    "file": "trusted-base/sources/lean4-470d5ce-environment/excerpt-env.txt",
    "sha256": "28f48b0f1c7b8d5e387af103ab58f1b21a270c342f6d1906a7e2749650f3a4f7",
    "start": 1303,
    "end": 1405,
    "quote": "expr sort = checker.check(v.get_type(), v.get_lparams());\n    checker.ensure_sort(sort, v.get_type());",
    "note": "check_constant_val: the type is checked with the declaration's universe parameters and its type must be a sort through ensure_sort (Header.sort)."
  },
  {
    "id": "K534",
    "source": "lean4-470d5ce-environment",
    "file": "trusted-base/sources/lean4-470d5ce-environment/excerpt-env.txt",
    "sha256": "28f48b0f1c7b8d5e387af103ab58f1b21a270c342f6d1906a7e2749650f3a4f7",
    "start": 1842,
    "end": 1958,
    "quote": "void environment::add_core(constant_info const & info) {\n    m_obj = lean_environment_add(m_obj, info.to_obj_arg());",
    "note": "add_core inserts into the constant map without a check of its own (Env.add, addAll)."
  },
  {
    "id": "K535",
    "source": "lean4-470d5ce-environment",
    "file": "trusted-base/sources/lean4-470d5ce-environment/excerpt-env.txt",
    "sha256": "28f48b0f1c7b8d5e387af103ab58f1b21a270c342f6d1906a7e2749650f3a4f7",
    "start": 2297,
    "end": 2372,
    "quote": "check_constant_val(*this, v.to_constant_val(), diag.get(), !d.is_unsafe());",
    "note": "add_axiom: the header only, in safe mode unless the axiom is unsafe (addDecl, axiomD)."
  },
  {
    "id": "K536",
    "source": "lean4-470d5ce-environment",
    "file": "trusted-base/sources/lean4-470d5ce-environment/excerpt-env.txt",
    "sha256": "28f48b0f1c7b8d5e387af103ab58f1b21a270c342f6d1906a7e2749650f3a4f7",
    "start": 2607,
    "end": 2746,
    "quote": "if (v.is_unsafe()) {\n        /* Meta definition can be recursive.\n           So, we check the header, add, and then type check the body. */",
    "note": "add_definition: an unsafe definition is added before its value is checked, so the value may refer to it (the unsafeS branch; Admissible checks the value in E.add (defnInfo d))."
  },
  {
    "id": "K537",
    "source": "lean4-470d5ce-environment",
    "file": "trusted-base/sources/lean4-470d5ce-environment/excerpt-env.txt",
    "sha256": "28f48b0f1c7b8d5e387af103ab58f1b21a270c342f6d1906a7e2749650f3a4f7",
    "start": 2935,
    "end": 3158,
    "quote": "environment new_env = add(constant_info(d));\n        if (check) {\n            type_checker checker(new_env, diag.get(), definition_safety::unsafe);\n            check_no_metavar_no_fvar(new_env, v.get_name(), v.get_value());",
    "note": "add_definition, unsafe: closure check and value check in the extended environment, unsafe mode (checkValue at E.add (defnInfo d), .unsafeOk)."
  },
  {
    "id": "K538",
    "source": "lean4-470d5ce-environment",
    "file": "trusted-base/sources/lean4-470d5ce-environment/excerpt-env.txt",
    "sha256": "28f48b0f1c7b8d5e387af103ab58f1b21a270c342f6d1906a7e2749650f3a4f7",
    "start": 3425,
    "end": 3650,
    "quote": "} else {\n        if (check) {\n            type_checker checker(*this, diag.get());\n            check_constant_val(*this, v.to_constant_val(), checker);\n            check_no_metavar_no_fvar(*this, v.get_name(), v.get_value());",
    "note": "add_definition, safe and partial: one checker with the default (safe) mode over the old environment, header then closure of the value (the non-unsafe branch)."
  },
  {
    "id": "K539",
    "source": "lean4-470d5ce-environment",
    "file": "trusted-base/sources/lean4-470d5ce-environment/excerpt-env.txt",
    "sha256": "28f48b0f1c7b8d5e387af103ab58f1b21a270c342f6d1906a7e2749650f3a4f7",
    "start": 4099,
    "end": 4431,
    "quote": "check_constant_val(*this, v.to_constant_val(), checker);\n        if (!checker.is_prop(type))\n            throw theorem_type_is_not_prop(*this, v.get_name(), type);\n        check_no_metavar_no_fvar(*this, v.get_name(), val);\n        expr val_type = checker.check(val, v.get_lparams());\n        if (!checker.is_def_eq(val_type, type))",
    "note": "add_theorem: header, is_prop of the type, closure of the value, value check, is_def_eq with the type (thmD; thm_prop, thm_value)."
  },
  {
    "id": "K540",
    "source": "lean4-470d5ce-environment",
    "file": "trusted-base/sources/lean4-470d5ce-environment/excerpt-env.txt",
    "sha256": "28f48b0f1c7b8d5e387af103ab58f1b21a270c342f6d1906a7e2749650f3a4f7",
    "start": 4688,
    "end": 4795,
    "quote": "opaque_val const & v = d.to_opaque_val();\n    if (check) {\n        type_checker checker(*this, diag.get());",
    "note": "add_opaque: the checker is built in the default safe mode whatever the opaque's unsafe flag, so an unsafe opaque cannot use unsafe constants (opaqueD; tests/EnvDiff.lean part C)."
  },
  {
    "id": "K541",
    "source": "lean4-470d5ce-environment",
    "file": "trusted-base/sources/lean4-470d5ce-environment/excerpt-env.txt",
    "sha256": "28f48b0f1c7b8d5e387af103ab58f1b21a270c342f6d1906a7e2749650f3a4f7",
    "start": 5244,
    "end": 5332,
    "quote": "if (empty(vs))\n        throw kernel_exception(*this, \"invalid empty mutual definition\");",
    "note": "add_mutual: an empty block is rejected, checks on or off (addMutual [])."
  },
  {
    "id": "K542",
    "source": "lean4-470d5ce-environment",
    "file": "trusted-base/sources/lean4-470d5ce-environment/excerpt-env.txt",
    "sha256": "28f48b0f1c7b8d5e387af103ab58f1b21a270c342f6d1906a7e2749650f3a4f7",
    "start": 5391,
    "end": 5542,
    "quote": "if (safety == definition_safety::safe)\n        throw kernel_exception(*this, \"invalid mutual definition, declaration is not tagged as unsafe/partial\");",
    "note": "add_mutual: a block whose first member is safe is rejected, checks on or off."
  },
  {
    "id": "K543",
    "source": "lean4-470d5ce-environment",
    "file": "trusted-base/sources/lean4-470d5ce-environment/excerpt-env.txt",
    "sha256": "28f48b0f1c7b8d5e387af103ab58f1b21a270c342f6d1906a7e2749650f3a4f7",
    "start": 5787,
    "end": 5816,
    "quote": "if (v.get_safety() != safety)",
    "note": "add_mutual: every member has the first member's safety (mutualHeaders)."
  },
  {
    "id": "K544",
    "source": "lean4-470d5ce-environment",
    "file": "trusted-base/sources/lean4-470d5ce-environment/excerpt-env.txt",
    "sha256": "28f48b0f1c7b8d5e387af103ab58f1b21a270c342f6d1906a7e2749650f3a4f7",
    "start": 5956,
    "end": 5987,
    "quote": "if (v.get_lparams() != lparams)",
    "note": "add_mutual: every member has the first member's universe parameters (mutualHeaders; BUG-14608)."
  },
  {
    "id": "K545",
    "source": "lean4-470d5ce-environment",
    "file": "trusted-base/sources/lean4-470d5ce-environment/excerpt-env.txt",
    "sha256": "28f48b0f1c7b8d5e387af103ab58f1b21a270c342f6d1906a7e2749650f3a4f7",
    "start": 6341,
    "end": 6413,
    "quote": "Otherwise every member but the last would be added and then overwritten.",
    "note": "add_mutual: check_name sees only the old environment, so a repeated name inside the block needs its own check (mutualHeaders found; mutualDup_refuted)."
  },
  {
    "id": "K546",
    "source": "lean4-470d5ce-environment",
    "file": "trusted-base/sources/lean4-470d5ce-environment/excerpt-env.txt",
    "sha256": "28f48b0f1c7b8d5e387af103ab58f1b21a270c342f6d1906a7e2749650f3a4f7",
    "start": 6429,
    "end": 6462,
    "quote": "if (found.contains(v.get_name()))",
    "note": "add_mutual: the block-internal duplicate check (nameIn found)."
  },
  {
    "id": "K547",
    "source": "lean4-470d5ce-environment",
    "file": "trusted-base/sources/lean4-470d5ce-environment/excerpt-env.txt",
    "sha256": "28f48b0f1c7b8d5e387af103ab58f1b21a270c342f6d1906a7e2749650f3a4f7",
    "start": 6800,
    "end": 6920,
    "quote": "environment new_env = *this;\n    for (definition_val const & v : vs) {\n        new_env.add_core(constant_info(v));\n    }",
    "note": "add_mutual: every member is added before any value is checked (addAll E (ds.map defnInfo))."
  },
  {
    "id": "K548",
    "source": "lean4-470d5ce-environment",
    "file": "trusted-base/sources/lean4-470d5ce-environment/excerpt-env.txt",
    "sha256": "28f48b0f1c7b8d5e387af103ab58f1b21a270c342f6d1906a7e2749650f3a4f7",
    "start": 7369,
    "end": 7872,
    "quote": "case declaration_kind::Axiom:            return add_axiom(d, check);\n    case declaration_kind::Definition:       return add_definition(d, check);\n    case declaration_kind::Theorem:          return add_theorem(d, check);\n    case declaration_kind::Opaque:           return add_opaque(d, check);\n    case declaration_kind::MutualDefinition: return add_mutual(d, check);\n    case declaration_kind::Quot:             return add_quot();\n    case declaration_kind::Inductive:        return add_inductive(d);",
    "note": "environment::add: the dispatch; add_quot and add_inductive receive no check flag (addDecl)."
  },
  {
    "id": "K549",
    "source": "lean4-470d5ce-environment",
    "file": "trusted-base/sources/lean4-470d5ce-environment/excerpt-env.txt",
    "sha256": "28f48b0f1c7b8d5e387af103ab58f1b21a270c342f6d1906a7e2749650f3a4f7",
    "start": 8321,
    "end": 8374,
    "quote": "return environment(env).add(declaration(decl, true));",
    "note": "lean_add_decl (Kernel.Environment.addDecl, addDeclCore) passes check = true."
  },
  {
    "id": "K550",
    "source": "lean4-470d5ce-environment",
    "file": "trusted-base/sources/lean4-470d5ce-environment/excerpt-env.txt",
    "sha256": "28f48b0f1c7b8d5e387af103ab58f1b21a270c342f6d1906a7e2749650f3a4f7",
    "start": 8552,
    "end": 8612,
    "quote": "return environment(env).add(declaration(decl, true), false);",
    "note": "lean_add_decl_without_checking passes check = false: no check at all on axioms, definitions, theorems and opaques (addDecl_unchecked, unchecked_overwrites)."
  },
  {
    "id": "K551",
    "source": "lean4-470d5ce-quot",
    "file": "trusted-base/sources/lean4-470d5ce-quot/excerpt-env.txt",
    "sha256": "04329e576ca8630ae26ba792330b79ae6e8b8f1b3e3055443a21e5e3bf100e8f",
    "start": 1809,
    "end": 1883,
    "quote": "if (is_quot_initialized())\n        return *this;\n    check_eq_type(*this);",
    "note": "add_quot: a no-op once Quot is initialized; otherwise Eq is checked first (addQuot, quot_idem)."
  },
  {
    "id": "K552",
    "source": "lean4-470d5ce-quot",
    "file": "trusted-base/sources/lean4-470d5ce-quot/excerpt-env.txt",
    "sha256": "04329e576ca8630ae26ba792330b79ae6e8b8f1b3e3055443a21e5e3bf100e8f",
    "start": 220,
    "end": 291,
    "quote": "constant_info eq_info = env.get(\"Eq\");\n    if (!eq_info.is_inductive())",
    "note": "check_eq_type: Eq must exist (env.get throws) and be an inductive type (eqTypeOK, EqOK)."
  },
  {
    "id": "K553",
    "source": "lean4-470d5ce-quot",
    "file": "trusted-base/sources/lean4-470d5ce-quot/excerpt-env.txt",
    "sha256": "04329e576ca8630ae26ba792330b79ae6e8b8f1b3e3055443a21e5e3bf100e8f",
    "start": 442,
    "end": 481,
    "quote": "if (length(eq_info.get_lparams()) != 1)",
    "note": "check_eq_type: Eq has exactly one universe parameter."
  },
  {
    "id": "K554",
    "source": "lean4-470d5ce-quot",
    "file": "trusted-base/sources/lean4-470d5ce-quot/excerpt-env.txt",
    "sha256": "04329e576ca8630ae26ba792330b79ae6e8b8f1b3e3055443a21e5e3bf100e8f",
    "start": 598,
    "end": 635,
    "quote": "if (length(eq_val.get_cnstrs()) != 1)",
    "note": "check_eq_type: Eq has exactly one constructor."
  },
  {
    "id": "K555",
    "source": "lean4-470d5ce-quot",
    "file": "trusted-base/sources/lean4-470d5ce-quot/excerpt-env.txt",
    "sha256": "04329e576ca8630ae26ba792330b79ae6e8b8f1b3e3055443a21e5e3bf100e8f",
    "start": 952,
    "end": 1091,
    "quote": "expr expected_eq_type = lctx.mk_pi(alpha, mk_arrow(alpha, mk_arrow(alpha, mk_Prop())));\n        if (expected_eq_type != eq_info.get_type())",
    "note": "check_eq_type: Eq.{u} : {α : Sort u} → α → α → Prop, compared with expr == (binder names and information ignored) (eqType)."
  },
  {
    "id": "K556",
    "source": "lean4-470d5ce-quot",
    "file": "trusted-base/sources/lean4-470d5ce-quot/excerpt-env.txt",
    "sha256": "04329e576ca8630ae26ba792330b79ae6e8b8f1b3e3055443a21e5e3bf100e8f",
    "start": 1204,
    "end": 1335,
    "quote": "constant_info eq_refl_info = env.get(head(eq_val.get_cnstrs()));\n        level u = mk_univ_param(head(eq_refl_info.get_lparams()));",
    "note": "check_eq_type: the constructor, whatever its name, at its own first universe parameter (eqReflType u'; the name is not checked)."
  },
  {
    "id": "K557",
    "source": "lean4-470d5ce-quot",
    "file": "trusted-base/sources/lean4-470d5ce-quot/excerpt-env.txt",
    "sha256": "04329e576ca8630ae26ba792330b79ae6e8b8f1b3e3055443a21e5e3bf100e8f",
    "start": 1484,
    "end": 1581,
    "quote": "expr expected_eq_refl_type = lctx.mk_pi({alpha, a}, mk_app(mk_constant(\"Eq\", {u}), alpha, a, a));",
    "note": "check_eq_type: the constructor's type is {α : Sort u} → (a : α) → @Eq α a a (eqReflType)."
  },
  {
    "id": "K558",
    "source": "lean4-470d5ce-quot",
    "file": "trusted-base/sources/lean4-470d5ce-quot/excerpt-env.txt",
    "sha256": "04329e576ca8630ae26ba792330b79ae6e8b8f1b3e3055443a21e5e3bf100e8f",
    "start": 1888,
    "end": 2096,
    "quote": "/* The `add_core` calls below overwrite, so a name already taken would be silently replaced,\n       leaving any declaration checked against the old constant ill typed. */\n    check_name(*quot_consts::g_quot);",
    "note": "add_quot: check_name on the four names before any add_core (quot_installs; Quot taken and Quot.ind taken in tests/EnvDiff.lean part B)."
  },
  {
    "id": "K559",
    "source": "lean4-470d5ce-quot",
    "file": "trusted-base/sources/lean4-470d5ce-quot/excerpt-env.txt",
    "sha256": "04329e576ca8630ae26ba792330b79ae6e8b8f1b3e3055443a21e5e3bf100e8f",
    "start": 2545,
    "end": 2668,
    "quote": "new_env.add_core(constant_info(quot_val(*quot_consts::g_quot, {u_name}, lctx.mk_pi({alpha, r}, Sort_u), quot_kind::Type)));",
    "note": "add_quot: Quot.{u} : {α : Sort u} → (α → α → Prop) → Sort u (quotType)."
  },
  {
    "id": "K560",
    "source": "lean4-470d5ce-quot",
    "file": "trusted-base/sources/lean4-470d5ce-quot/excerpt-env.txt",
    "sha256": "04329e576ca8630ae26ba792330b79ae6e8b8f1b3e3055443a21e5e3bf100e8f",
    "start": 2897,
    "end": 3024,
    "quote": "new_env.add_core(constant_info(quot_val(*quot_consts::g_quot_mk, {u_name}, lctx.mk_pi({alpha, r, a}, quot_r), quot_kind::Mk)));",
    "note": "add_quot: Quot.mk.{u} : {α : Sort u} → (r : α → α → Prop) → α → @Quot α r (quotMkType)."
  },
  {
    "id": "K561",
    "source": "lean4-470d5ce-quot",
    "file": "trusted-base/sources/lean4-470d5ce-quot/excerpt-env.txt",
    "sha256": "04329e576ca8630ae26ba792330b79ae6e8b8f1b3e3055443a21e5e3bf100e8f",
    "start": 3473,
    "end": 3539,
    "quote": "expr sanity     = lctx.mk_pi({a, b}, mk_arrow(r_a_b, f_a_eq_f_b));",
    "note": "add_quot: the soundness premise of Quot.lift, ∀ a b, r a b → f a = f b, at Eq.{v} (sanity)."
  },
  {
    "id": "K562",
    "source": "lean4-470d5ce-quot",
    "file": "trusted-base/sources/lean4-470d5ce-quot/excerpt-env.txt",
    "sha256": "04329e576ca8630ae26ba792330b79ae6e8b8f1b3e3055443a21e5e3bf100e8f",
    "start": 3851,
    "end": 3945,
    "quote": "lctx.mk_pi({alpha, r, beta, f}, mk_arrow(sanity, mk_arrow(quot_r, beta))), quot_kind::Lift)));",
    "note": "add_quot: Quot.lift.{u, v} (quotLiftType)."
  },
  {
    "id": "K563",
    "source": "lean4-470d5ce-quot",
    "file": "trusted-base/sources/lean4-470d5ce-quot/excerpt-env.txt",
    "sha256": "04329e576ca8630ae26ba792330b79ae6e8b8f1b3e3055443a21e5e3bf100e8f",
    "start": 4394,
    "end": 4488,
    "quote": "lctx.mk_pi({alpha, r, beta}, mk_pi(\"mk\", all_quot, lctx.mk_pi(q, beta_q))), quot_kind::Ind)));",
    "note": "add_quot: Quot.ind.{u} (quotIndType)."
  },
  {
    "id": "K564",
    "source": "lean4-470d5ce-quot",
    "file": "trusted-base/sources/lean4-470d5ce-quot/excerpt-env.txt",
    "sha256": "04329e576ca8630ae26ba792330b79ae6e8b8f1b3e3055443a21e5e3bf100e8f",
    "start": 4493,
    "end": 4545,
    "quote": "new_env.mark_quot_initialized();\n    return new_env;",
    "note": "add_quot: the flag is set after the four constants are added (quot_installs)."
  },
  {
    "id": "K565",
    "source": "lean4-470d5ce-type_checker_h",
    "file": "trusted-base/sources/lean4-470d5ce-type_checker_h/excerpt-env.txt",
    "sha256": "740f99bb00cc8014361880386b532bca4c72513f5c94abc20e0396fadf4c2f82",
    "start": 220,
    "end": 379,
    "quote": "type_checker(environment const & env, diagnostics * diag = nullptr, definition_safety ds = definition_safety::safe):type_checker(env, local_ctx(), diag, ds) {}",
    "note": "A checker built without a safety argument is in safe mode: add_definition (safe and partial), add_theorem and add_opaque (DSafety.mode, Safety.safe)."
  },
  {
    "id": "K566",
    "source": "lean4-470d5ce-Environment_lean",
    "file": "trusted-base/sources/lean4-470d5ce-Environment_lean/excerpt.txt",
    "sha256": "a919dd300431cfb01cf58e2e7cfb5539f567faead2b7e7a7c5d367344197642b",
    "start": 850,
    "end": 1022,
    "quote": "@[export lean_environment_add]\nprivate def add (env : Environment) (cinfo : ConstantInfo) : Environment :=\n  { env with constants := env.constants.insert cinfo.name cinfo }",
    "note": "lean_environment_add is a map insert: a second constant of the same name replaces the first (Env.add; no add path relies on it, addDecl_extends)."
  },
  {
    "id": "K567",
    "source": "lean4-470d5ce-Environment_lean",
    "file": "trusted-base/sources/lean4-470d5ce-Environment_lean/excerpt.txt",
    "sha256": "a919dd300431cfb01cf58e2e7cfb5539f567faead2b7e7a7c5d367344197642b",
    "start": 220,
    "end": 401,
    "quote": "@[export lean_environment_find]\ndef find? (env : Environment) (n : Name) : Option ConstantInfo :=\n  /- It is safe to use `find'` because we never overwrite imported declarations. -/",
    "note": "environment::find reads the same map; its comment relies on no overwrite (Env.find, addDecl_preserves)."
  },
  {
    "id": "K600",
    "source": "lean4-470d5ce-inductive",
    "file": "trusted-base/sources/lean4-470d5ce-inductive/excerpt-positivity.txt",
    "sha256": "7ffd7970c951520744ccdf6ea7d40f8a4517351c2b9a86fb137039113dd2d328",
    "start": 220,
    "end": 335,
    "quote": "return m_lctx.mk_local_decl(m_ngen, binding_name(t), consume_type_annotations(binding_domain(t)), binding_info(t));",
    "note": "mk_local_decl_for: a fresh local from the name generator, its type the domain with type annotations consumed (mkLocal, Oracles.fresh, Oracles.annot)."
  },
  {
    "id": "K601",
    "source": "lean4-470d5ce-inductive",
    "file": "trusted-base/sources/lean4-470d5ce-inductive/excerpt-positivity.txt",
    "sha256": "7ffd7970c951520744ccdf6ea7d40f8a4517351c2b9a86fb137039113dd2d328",
    "start": 784,
    "end": 999,
    "quote": "m_env.check_name(ind_type.get_name());\n            m_env.check_name(mk_rec_name(ind_type.get_name()));\n            check_no_metavar_no_fvar(m_env, ind_type.get_name(), type);\n            tc().check(type, m_lparams);",
    "note": "check_inductive_types: check_name of the type and its recursor, no free variable, the type checks (checkType)."
  },
  {
    "id": "K602",
    "source": "lean4-470d5ce-inductive",
    "file": "trusted-base/sources/lean4-470d5ce-inductive/excerpt-positivity.txt",
    "sha256": "7ffd7970c951520744ccdf6ea7d40f8a4517351c2b9a86fb137039113dd2d328",
    "start": 1077,
    "end": 1312,
    "quote": "type = whnf(type);\n            while (is_pi(type)) {\n                if (i < m_nparams) {\n                    if (first) {\n                        expr param = mk_local_decl_for(type);\n                        m_params.push_back(param);",
    "note": "check_inductive_types: whnf before the loop; the first type's leading binders create the parameters (typeLoop, ParamsMade)."
  },
  {
    "id": "K603",
    "source": "lean4-470d5ce-inductive",
    "file": "trusted-base/sources/lean4-470d5ce-inductive/excerpt-positivity.txt",
    "sha256": "7ffd7970c951520744ccdf6ea7d40f8a4517351c2b9a86fb137039113dd2d328",
    "start": 1437,
    "end": 1681,
    "quote": "if (!is_def_eq(binding_domain(type), get_param_type(i)))\n                            throw kernel_exception(m_env, \"parameters of all inductive datatypes must match\");\n                        type = instantiate(binding_body(type), m_params[i]);",
    "note": "check_inductive_types: a later type's leading binders are is_def_eq to the parameters and replaced by them (ParamsMatch)."
  },
  {
    "id": "K604",
    "source": "lean4-470d5ce-inductive",
    "file": "trusted-base/sources/lean4-470d5ce-inductive/excerpt-positivity.txt",
    "sha256": "7ffd7970c951520744ccdf6ea7d40f8a4517351c2b9a86fb137039113dd2d328",
    "start": 1774,
    "end": 1972,
    "quote": "expr local = mk_local_decl_for(type);\n                    type = instantiate(binding_body(type), local);\n                    m_nindices.back()++;\n                }\n                type = whnf(type);",
    "note": "check_inductive_types: further binders are indices; whnf after every step (Indices)."
  },
  {
    "id": "K605",
    "source": "lean4-470d5ce-inductive",
    "file": "trusted-base/sources/lean4-470d5ce-inductive/excerpt-positivity.txt",
    "sha256": "7ffd7970c951520744ccdf6ea7d40f8a4517351c2b9a86fb137039113dd2d328",
    "start": 1999,
    "end": 2176,
    "quote": "if (i != m_nparams)\n                throw kernel_exception(m_env, \"number of parameters mismatch in inductive datatype declaration\");\n\n            type = tc().ensure_sort(type);",
    "note": "check_inductive_types: exactly nparams parameter binders, then ensure_sort of the end (checkType)."
  },
  {
    "id": "K606",
    "source": "lean4-470d5ce-inductive",
    "file": "trusted-base/sources/lean4-470d5ce-inductive/excerpt-positivity.txt",
    "sha256": "7ffd7970c951520744ccdf6ea7d40f8a4517351c2b9a86fb137039113dd2d328",
    "start": 2328,
    "end": 2496,
    "quote": "} else if (!is_equivalent(sort_level(type), m_result_level)) {\n                throw kernel_exception(m_env, \"mutually inductive types must live in the same universe\");",
    "note": "check_inductive_types: a later type's level is_equivalent to the first's (isEquivalentK; checkInductiveTypes_sound through isEquivalentK_sound)."
  },
  {
    "id": "K607",
    "source": "lean4-470d5ce-inductive",
    "file": "trusted-base/sources/lean4-470d5ce-inductive/excerpt-positivity.txt",
    "sha256": "7ffd7970c951520744ccdf6ea7d40f8a4517351c2b9a86fb137039113dd2d328",
    "start": 2945,
    "end": 3170,
    "quote": "if (I != m_ind_cnsts[i] || args.size() != m_nparams + m_nindices[i])\n            return false;\n        for (unsigned i = 0; i < m_nparams; i++) {\n            if (m_params[i] != args[i])\n                return false;\n        }",
    "note": "is_valid_ind_app(t, i): the head is the type's constant at the declaration's levels, nparams + nindices arguments, the first nparams the parameters (validIndAppAt, ValidIndAppAt)."
  },
  {
    "id": "K608",
    "source": "lean4-470d5ce-inductive",
    "file": "trusted-base/sources/lean4-470d5ce-inductive/excerpt-positivity.txt",
    "sha256": "7ffd7970c951520744ccdf6ea7d40f8a4517351c2b9a86fb137039113dd2d328",
    "start": 3433,
    "end": 3563,
    "quote": "for (unsigned i = m_nparams; i < args.size(); i++) {\n            if (has_ind_occ(args[i]))\n                return false;\n        }",
    "note": "is_valid_ind_app(t, i): no index mentions a type of the block, lean4#2125 (indexOcc_rejected)."
  },
  {
    "id": "K609",
    "source": "lean4-470d5ce-inductive",
    "file": "trusted-base/sources/lean4-470d5ce-inductive/excerpt-positivity.txt",
    "sha256": "7ffd7970c951520744ccdf6ea7d40f8a4517351c2b9a86fb137039113dd2d328",
    "start": 3778,
    "end": 3925,
    "quote": "for (unsigned i = 0; i < m_ind_types.size(); i++) {\n            if (is_valid_ind_app(t, i))\n                return optional<unsigned>(i);\n        }",
    "note": "is_valid_ind_app(t): the first type of which t is a valid application (validIndApp, findIdx)."
  },
  {
    "id": "K610",
    "source": "lean4-470d5ce-inductive",
    "file": "trusted-base/sources/lean4-470d5ce-inductive/excerpt-positivity.txt",
    "sha256": "7ffd7970c951520744ccdf6ea7d40f8a4517351c2b9a86fb137039113dd2d328",
    "start": 4152,
    "end": 4292,
    "quote": "std::any_of(m_ind_cnsts.begin(), m_ind_cnsts.end(),\n                        [&](expr const & c) { return const_name(e) == const_name(c); });",
    "note": "is_ind_occ: a constant named like a type of the block, levels ignored (hasIndOcc, OccAt.const)."
  },
  {
    "id": "K611",
    "source": "lean4-470d5ce-inductive",
    "file": "trusted-base/sources/lean4-470d5ce-inductive/excerpt-positivity.txt",
    "sha256": "7ffd7970c951520744ccdf6ea7d40f8a4517351c2b9a86fb137039113dd2d328",
    "start": 4741,
    "end": 4932,
    "quote": "t = whnf(t);\n        while (is_pi(t)) {\n            expr local = mk_local_decl_for(t);\n            t = whnf(instantiate(binding_body(t), local));\n        }\n        return is_valid_ind_app(t);",
    "note": "is_rec_argument: open the whnf telescope, answer is_valid_ind_app of its end (isRecArg, isRecArg_sound)."
  },
  {
    "id": "K612",
    "source": "lean4-470d5ce-inductive",
    "file": "trusted-base/sources/lean4-470d5ce-inductive/excerpt-positivity.txt",
    "sha256": "7ffd7970c951520744ccdf6ea7d40f8a4517351c2b9a86fb137039113dd2d328",
    "start": 5132,
    "end": 5291,
    "quote": "t = whnf(t);\n        if (!has_ind_occ(t)) {\n            // nonrecursive argument\n        } else if (is_pi(t)) {\n            if (has_ind_occ(binding_domain(t)))",
    "note": "check_positivity: whnf first; no occurrence accepts; a Pi rejects an occurrence in its domain (checkPos, StrictlyPositive)."
  },
  {
    "id": "K613",
    "source": "lean4-470d5ce-inductive",
    "file": "trusted-base/sources/lean4-470d5ce-inductive/excerpt-positivity.txt",
    "sha256": "7ffd7970c951520744ccdf6ea7d40f8a4517351c2b9a86fb137039113dd2d328",
    "start": 5573,
    "end": 5741,
    "quote": "check_positivity(instantiate(binding_body(t), local), cnstr_name, arg_idx);\n        } else if (is_valid_ind_app(t)) {\n            // recursive argument\n        } else {",
    "note": "check_positivity: recurse into the opened body; otherwise only a valid application of a block type (checkPos_iff)."
  },
  {
    "id": "K614",
    "source": "lean4-470d5ce-inductive",
    "file": "trusted-base/sources/lean4-470d5ce-inductive/excerpt-positivity.txt",
    "sha256": "7ffd7970c951520744ccdf6ea7d40f8a4517351c2b9a86fb137039113dd2d328",
    "start": 6190,
    "end": 6424,
    "quote": "expr t = constructor_type(cnstr);\n                m_env.check_name(n);\n                check_no_metavar_no_fvar(m_env, n, t);\n                tc().check(t, m_lparams);\n                unsigned i = 0;\n                while (is_pi(t)) {",
    "note": "check_constructors: check_name, no free variable, the type checks, then a syntactic binder loop with no whnf (checkCtor, ctorLoop; noFVarCheck_refuted)."
  },
  {
    "id": "K615",
    "source": "lean4-470d5ce-inductive",
    "file": "trusted-base/sources/lean4-470d5ce-inductive/excerpt-positivity.txt",
    "sha256": "7ffd7970c951520744ccdf6ea7d40f8a4517351c2b9a86fb137039113dd2d328",
    "start": 6490,
    "end": 6833,
    "quote": "if (!is_def_eq(binding_domain(t), get_param_type(i)))\n                            throw kernel_exception(m_env, sstream() << \"arg #\" << (i + 1) << \" of '\" << n << \"' \"\n                                                   << \"does not match inductive datatypes parameters'\");\n                        t = instantiate(binding_body(t), m_params[i]);",
    "note": "check_constructors: the first nparams domains is_def_eq to the parameter types, the parameter substituted (ParamsTele)."
  },
  {
    "id": "K616",
    "source": "lean4-470d5ce-inductive",
    "file": "trusted-base/sources/lean4-470d5ce-inductive/excerpt-positivity.txt",
    "sha256": "7ffd7970c951520744ccdf6ea7d40f8a4517351c2b9a86fb137039113dd2d328",
    "start": 6887,
    "end": 6932,
    "quote": "expr s = tc().ensure_type(binding_domain(t));",
    "note": "check_constructors: each field domain through ensure_type (ensureType, FieldsTele)."
  },
  {
    "id": "K617",
    "source": "lean4-470d5ce-inductive",
    "file": "trusted-base/sources/lean4-470d5ce-inductive/excerpt-positivity.txt",
    "sha256": "7ffd7970c951520744ccdf6ea7d40f8a4517351c2b9a86fb137039113dd2d328",
    "start": 7381,
    "end": 7469,
    "quote": "if (!m_is_unsafe)\n                            check_positivity(binding_domain(t), n, i);",
    "note": "check_constructors: positivity of each field unless the declaration is unsafe (FieldsTele)."
  },
  {
    "id": "K618",
    "source": "lean4-470d5ce-inductive",
    "file": "trusted-base/sources/lean4-470d5ce-inductive/excerpt-positivity.txt",
    "sha256": "7ffd7970c951520744ccdf6ea7d40f8a4517351c2b9a86fb137039113dd2d328",
    "start": 7675,
    "end": 7810,
    "quote": "if (!is_valid_ind_app(t, idx))\n                    throw kernel_exception(m_env, sstream() << \"invalid return type for '\" << n << \"'\");",
    "note": "check_constructors: the end, not whnf-ed, is a valid application of the constructor's own type (checkCtor_sound; PId (T a) is rejected in the test)."
  },
  {
    "id": "K619",
    "source": "lean4-470d5ce-inductive",
    "file": "trusted-base/sources/lean4-470d5ce-inductive/excerpt-positivity.txt",
    "sha256": "7ffd7970c951520744ccdf6ea7d40f8a4517351c2b9a86fb137039113dd2d328",
    "start": 8259,
    "end": 8348,
    "quote": "check_inductive_types();\n        declare_inductive_types();\n        check_constructors();",
    "note": "add_inductive_fn: the types are checked, declared, then the constructors checked (checkDecl; the test's axioms for the constructor phase)."
  },
  {
    "id": "K620",
    "source": "lean4-470d5ce-type_checker_h",
    "file": "trusted-base/sources/lean4-470d5ce-type_checker_h/excerpt-positivity.txt",
    "sha256": "6b981fc7362e85dca4b75bc12da84be97f2e39b10b85246992ab80e7b31b84de",
    "start": 220,
    "end": 289,
    "quote": "expr ensure_type(expr const & e) { return ensure_sort(infer(e), e); }",
    "note": "ensure_type: ensure_sort of the inferred type, infer-only (ensureType)."
  },
  {
    "id": "K700",
    "source": "lean4-470d5ce-inductive",
    "file": "trusted-base/sources/lean4-470d5ce-inductive/excerpt-nested.txt",
    "sha256": "5fab8131dd09e3d03bdee99271773c5f983d1d27d4415fbce395f4a3dd2e0392",
    "start": 220,
    "end": 259,
    "quote": "m_aux2nested.insert(p.second, p.first);",
    "note": "elim_nested_inductive_result: m_aux2nested maps each auxiliary name to its nested occurrence over m_params (RestoreCtx.aux2nested; hinv)."
  },
  {
    "id": "K701",
    "source": "lean4-470d5ce-inductive",
    "file": "trusted-base/sources/lean4-470d5ce-inductive/excerpt-nested.txt",
    "sha256": "5fab8131dd09e3d03bdee99271773c5f983d1d27d4415fbce395f4a3dd2e0392",
    "start": 708,
    "end": 859,
    "quote": "As.push_back(lctx.mk_local_decl(m_ngen, binding_name(e), binding_domain(e), binding_info(e)));\n            e = instantiate(binding_body(e), As.back());",
    "note": "restore_nested: the parameters are opened as fresh free variables As, pi or lambda binders (openBinders true; As' in restore_eliminateCtor)."
  },
  {
    "id": "K702",
    "source": "lean4-470d5ce-inductive",
    "file": "trusted-base/sources/lean4-470d5ce-inductive/excerpt-nested.txt",
    "sha256": "5fab8131dd09e3d03bdee99271773c5f983d1d27d4415fbce395f4a3dd2e0392",
    "start": 941,
    "end": 1133,
    "quote": "if (is_constant(t)) {\n                    if (name const * rec_name = aux_rec_name_map.find(const_name(t))) {\n                        return some_expr(mk_constant(*rec_name, const_levels(t)));",
    "note": "restore_nested: the recursor-name map is consulted first, on a bare constant (restoreStep viaRec; recMap_breaks, the reason for hrecAux)."
  },
  {
    "id": "K703",
    "source": "lean4-470d5ce-inductive",
    "file": "trusted-base/sources/lean4-470d5ce-inductive/excerpt-nested.txt",
    "sha256": "5fab8131dd09e3d03bdee99271773c5f983d1d27d4415fbce395f4a3dd2e0392",
    "start": 1582,
    "end": 1805,
    "quote": "expr new_t = instantiate_rev(abstract(*nested, m_params.size(), m_params.data()), As.size(), As.data());\n                        return some_expr(mk_app(new_t, args.size() - m_params.size(), args.data() + m_params.size()));",
    "note": "restore_nested: an auxiliary application becomes the nested occurrence, m_params replaced by As, applied to the arguments after the parameters (restoreStep; restore_rewritten)."
  },
  {
    "id": "K704",
    "source": "lean4-470d5ce-inductive",
    "file": "trusted-base/sources/lean4-470d5ce-inductive/excerpt-nested.txt",
    "sha256": "5fab8131dd09e3d03bdee99271773c5f983d1d27d4415fbce395f4a3dd2e0392",
    "start": 2254,
    "end": 2308,
    "quote": "return pi ? lctx.mk_pi(As, e) : lctx.mk_lambda(As, e);",
    "note": "restore_nested: closed again over As, pi if the input was a pi (closeBinders isPi)."
  },
  {
    "id": "K705",
    "source": "lean4-470d5ce-inductive",
    "file": "trusted-base/sources/lean4-470d5ce-inductive/excerpt-nested.txt",
    "sha256": "5fab8131dd09e3d03bdee99271773c5f983d1d27d4415fbce395f4a3dd2e0392",
    "start": 3020,
    "end": 3234,
    "quote": "expr replace_params(expr const & e, buffer<expr> const & As) {\n        lean_assert(m_params.size() == As.size());\n        return instantiate_rev(abstract(e, As.size(), As.data()), m_params.size(), m_params.data());",
    "note": "replace_params: a term over the constructor's As re-expressed over m_params (replaceParams; the first two of the three passes)."
  },
  {
    "id": "K706",
    "source": "lean4-470d5ce-inductive",
    "file": "trusted-base/sources/lean4-470d5ce-inductive/excerpt-nested.txt",
    "sha256": "5fab8131dd09e3d03bdee99271773c5f983d1d27d4415fbce395f4a3dd2e0392",
    "start": 3683,
    "end": 3890,
    "quote": "if (loose_bvars)\n            throw kernel_exception(m_env, sstream() << \"invalid nested inductive datatype '\" << const_name(fn) << \"', nested inductive datatypes parameters cannot contain local variables.\");",
    "note": "is_nested_inductive_app: the parametric arguments Ds of a nested occurrence have no loose bound variable, else it throws (isNestedApp; the premise of the parameter round trip)."
  },
  {
    "id": "K707",
    "source": "lean4-470d5ce-inductive",
    "file": "trusted-base/sources/lean4-470d5ce-inductive/excerpt-nested.txt",
    "sha256": "5fab8131dd09e3d03bdee99271773c5f983d1d27d4415fbce395f4a3dd2e0392",
    "start": 4339,
    "end": 4378,
    "quote": "expr Iparams = replace_params(IAs, As);",
    "note": "replace_if_nested: the key is I Ds over m_params (nestedKey)."
  },
  {
    "id": "K708",
    "source": "lean4-470d5ce-inductive",
    "file": "trusted-base/sources/lean4-470d5ce-inductive/excerpt-nested.txt",
    "sha256": "5fab8131dd09e3d03bdee99271773c5f983d1d27d4415fbce395f4a3dd2e0392",
    "start": 4798,
    "end": 4884,
    "quote": "if (p.first == Iparams) {\n                auxI_name = p.second;\n                break;",
    "note": "replace_if_nested: the first table entry structurally equal to the key (find? with exprEq)."
  },
  {
    "id": "K709",
    "source": "lean4-470d5ce-inductive",
    "file": "trusted-base/sources/lean4-470d5ce-inductive/excerpt-nested.txt",
    "sha256": "5fab8131dd09e3d03bdee99271773c5f983d1d27d4415fbce395f4a3dd2e0392",
    "start": 4946,
    "end": 5126,
    "quote": "expr auxI = mk_constant(*auxI_name, m_lvls);\n            auxI      = mk_app(auxI, As);\n            return some_expr(mk_app(auxI, args.size() - I_nparams, args.data() + I_nparams));",
    "note": "replace_if_nested: the occurrence I Ds is becomes Iaux As is at the declaration's levels (replaceIfNested)."
  },
  {
    "id": "K710",
    "source": "lean4-470d5ce-inductive",
    "file": "trusted-base/sources/lean4-470d5ce-inductive/excerpt-nested.txt",
    "sha256": "5fab8131dd09e3d03bdee99271773c5f983d1d27d4415fbce395f4a3dd2e0392",
    "start": 2757,
    "end": 2793,
    "quote": "name r = n.append_after(m_next_idx);",
    "note": "mk_unique_name: auxiliary type names end in _<idx>, so never in .rec (why hrecAux holds for recursors too)."
  },
  {
    "id": "K711",
    "source": "lean4-470d5ce-inductive",
    "file": "trusted-base/sources/lean4-470d5ce-inductive/excerpt-nested.txt",
    "sha256": "5fab8131dd09e3d03bdee99271773c5f983d1d27d4415fbce395f4a3dd2e0392",
    "start": 5575,
    "end": 5667,
    "quote": "return replace(e, [&](expr const & e, unsigned) { return replace_if_nested(lctx, As, e); });",
    "note": "replace_all_nested: top-down replace with replace_if_nested; a rewritten node is not descended into (replaceM)."
  },
  {
    "id": "K712",
    "source": "lean4-470d5ce-inductive",
    "file": "trusted-base/sources/lean4-470d5ce-inductive/excerpt-nested.txt",
    "sha256": "5fab8131dd09e3d03bdee99271773c5f983d1d27d4415fbce395f4a3dd2e0392",
    "start": 6000,
    "end": 6174,
    "quote": "params.push_back(lctx.mk_local_decl(m_ngen, binding_name(type), binding_domain(type), binding_info(type)));\n            type = instantiate(binding_body(type), params.back());",
    "note": "get_params: nparams pi binders opened as fresh free variables, else it throws (openBinders false)."
  },
  {
    "id": "K713",
    "source": "lean4-470d5ce-inductive",
    "file": "trusted-base/sources/lean4-470d5ce-inductive/excerpt-nested.txt",
    "sha256": "5fab8131dd09e3d03bdee99271773c5f983d1d27d4415fbce395f4a3dd2e0392",
    "start": 6623,
    "end": 6878,
    "quote": "cnstr_type = get_params(cnstr_type, d_nparams, lctx, As);\n                lean_assert(As.size() == d_nparams);\n                expr new_cnstr_type = replace_all_nested(lctx, As, cnstr_type);\n                new_cnstr_type = lctx.mk_pi(As, new_cnstr_type);",
    "note": "elimination loop: each constructor type is opened over fresh As, its nested occurrences replaced, closed over As (eliminateCtor)."
  },
  {
    "id": "K714",
    "source": "lean4-470d5ce-inductive",
    "file": "trusted-base/sources/lean4-470d5ce-inductive/excerpt-nested.txt",
    "sha256": "5fab8131dd09e3d03bdee99271773c5f983d1d27d4415fbce395f4a3dd2e0392",
    "start": 7327,
    "end": 7453,
    "quote": "old_rec_names.push_back(mk_rec_name(ind_name));\n            name new_rec_name = mk_rec_name(main_name).append_after(next_idx);",
    "note": "mk_aux_rec_name_map: the map's keys are X.rec for auxiliary X (hrecAux holds for recursor restoration)."
  },
  {
    "id": "K715",
    "source": "lean4-470d5ce-inductive",
    "file": "trusted-base/sources/lean4-470d5ce-inductive/excerpt-nested.txt",
    "sha256": "5fab8131dd09e3d03bdee99271773c5f983d1d27d4415fbce395f4a3dd2e0392",
    "start": 7902,
    "end": 7969,
    "quote": "expr new_type = res.restore_nested(cnstr_info.get_type(), aux_env);",
    "note": "add_inductive: constructor types are restored with the default, empty recursor-name map (hrecAux holds trivially for constructor types)."
  },
  {
    "id": "K650",
    "source": "lean4-470d5ce-inductive",
    "file": "trusted-base/sources/lean4-470d5ce-inductive/excerpt-recbuild.txt",
    "sha256": "16fd28eaf75a7fe557f9c66454a2d1bc95e9a330b71563ecaba63567635a5cfa",
    "start": 220,
    "end": 282,
    "quote": "name mk_rec_name(name const & I) {\n    return I + name(\"rec\");",
    "note": "mk_rec_name: the recursor of I is I.rec (recName)."
  },
  {
    "id": "K651",
    "source": "lean4-470d5ce-inductive",
    "file": "trusted-base/sources/lean4-470d5ce-inductive/excerpt-recbuild.txt",
    "sha256": "16fd28eaf75a7fe557f9c66454a2d1bc95e9a330b71563ecaba63567635a5cfa",
    "start": 731,
    "end": 904,
    "quote": "expr mk_local_decl(name const & n, expr const & t, binder_info const & bi = binder_info()) {\n        return m_lctx.mk_local_decl(m_ngen, n, consume_type_annotations(t), bi);",
    "note": "mk_local_decl: a fresh free variable from m_ngen whose type has its annotations consumed (mkLocal, cta)."
  },
  {
    "id": "K652",
    "source": "lean4-470d5ce-inductive",
    "file": "trusted-base/sources/lean4-470d5ce-inductive/excerpt-recbuild.txt",
    "sha256": "16fd28eaf75a7fe557f9c66454a2d1bc95e9a330b71563ecaba63567635a5cfa",
    "start": 1353,
    "end": 1634,
    "quote": "if (elim_only_at_universe_zero()) {\n            m_elim_level = mk_level_zero();\n        } else {\n            name u(\"u\");\n            int i = 1;\n            while (std::find(m_lparams.begin(), m_lparams.end(), u) != m_lparams.end()) {\n                u = name(\"u\").append_after(i);",
    "note": "init_elim_level: zero when the gate says Prop only, else the first of u, u_1, u_2, … not among the parameters (elimLevel, elimName, specElim_gate)."
  },
  {
    "id": "K653",
    "source": "lean4-470d5ce-inductive",
    "file": "trusted-base/sources/lean4-470d5ce-inductive/excerpt-recbuild.txt",
    "sha256": "16fd28eaf75a7fe557f9c66454a2d1bc95e9a330b71563ecaba63567635a5cfa",
    "start": 2083,
    "end": 2200,
    "quote": "for (unsigned i = m_nparams; i < all_args.size(); i++)\n            indices.push_back(all_args[i]);\n        return *r;",
    "note": "get_I_indices: the arguments after the parameters, and the type found by is_valid_ind_app (getIIndices)."
  },
  {
    "id": "K654",
    "source": "lean4-470d5ce-inductive",
    "file": "trusted-base/sources/lean4-470d5ce-inductive/excerpt-recbuild.txt",
    "sha256": "16fd28eaf75a7fe557f9c66454a2d1bc95e9a330b71563ecaba63567635a5cfa",
    "start": 2649,
    "end": 2732,
    "quote": "expr idx = mk_local_decl_for(t);\n                    info.m_indices.push_back(idx);",
    "note": "mk_rec_infos, first loop: the parameters substituted, a fresh variable per index, whnf at every step (typeWalk)."
  },
  {
    "id": "K655",
    "source": "lean4-470d5ce-inductive",
    "file": "trusted-base/sources/lean4-470d5ce-inductive/excerpt-recbuild.txt",
    "sha256": "16fd28eaf75a7fe557f9c66454a2d1bc95e9a330b71563ecaba63567635a5cfa",
    "start": 2886,
    "end": 3133,
    "quote": "info.m_major = mk_local_decl(\"t\", mk_app(mk_app(m_ind_cnsts[d_idx], m_params), info.m_indices));\n            expr C_ty = mk_sort(m_elim_level);\n            C_ty      = mk_pi(info.m_major, C_ty);\n            C_ty      = mk_pi(info.m_indices, C_ty);",
    "note": "mk_rec_infos: the major premise I params indices and the motive Π indices (t : I params indices), Sort elim (mkInfo, motiveTy)."
  },
  {
    "id": "K656",
    "source": "lean4-470d5ce-inductive",
    "file": "trusted-base/sources/lean4-470d5ce-inductive/excerpt-recbuild.txt",
    "sha256": "16fd28eaf75a7fe557f9c66454a2d1bc95e9a330b71563ecaba63567635a5cfa",
    "start": 3582,
    "end": 3794,
    "quote": "expr C_app      = mk_app(m_rec_infos[it_idx].m_C, it_indices);\n                expr intro_app  = mk_app(mk_app(mk_constant(cnstr_name, m_levels), m_params), b_u);\n                C_app = mk_app(C_app, intro_app);",
    "note": "mk_rec_infos: the minor premise concludes motive_j res (c params fields), j the constructor's own type (mkMinor, minorTy)."
  },
  {
    "id": "K657",
    "source": "lean4-470d5ce-inductive",
    "file": "trusted-base/sources/lean4-470d5ce-inductive/excerpt-recbuild.txt",
    "sha256": "16fd28eaf75a7fe557f9c66454a2d1bc95e9a330b71563ecaba63567635a5cfa",
    "start": 4243,
    "end": 4375,
    "quote": "expr u_app  = mk_app(u_i, xs);\n                    C_app = mk_app(C_app, u_app);\n                    expr v_i_ty = mk_pi(xs, C_app);",
    "note": "mk_rec_infos: one inductive hypothesis per recursive field, Π xs, motive_k is (u xs), over u's whnf telescope (mkIHs, ihTy)."
  },
  {
    "id": "K658",
    "source": "lean4-470d5ce-inductive",
    "file": "trusted-base/sources/lean4-470d5ce-inductive/excerpt-recbuild.txt",
    "sha256": "16fd28eaf75a7fe557f9c66454a2d1bc95e9a330b71563ecaba63567635a5cfa",
    "start": 4647,
    "end": 4693,
    "quote": "expr minor_ty   = mk_pi(b_u, mk_pi(v, C_app));",
    "note": "mk_rec_infos: the minor premise binds the fields, then the hypotheses (mkMinor, minorTy)."
  },
  {
    "id": "K659",
    "source": "lean4-470d5ce-inductive",
    "file": "trusted-base/sources/lean4-470d5ce-inductive/excerpt-recbuild.txt",
    "sha256": "16fd28eaf75a7fe557f9c66454a2d1bc95e9a330b71563ecaba63567635a5cfa",
    "start": 5055,
    "end": 5133,
    "quote": "if (is_param(m_elim_level))\n            return levels(m_elim_level, m_levels);",
    "note": "get_rec_levels: the elimination level first when it is a parameter (recLevels)."
  },
  {
    "id": "K660",
    "source": "lean4-470d5ce-inductive",
    "file": "trusted-base/sources/lean4-470d5ce-inductive/excerpt-recbuild.txt",
    "sha256": "16fd28eaf75a7fe557f9c66454a2d1bc95e9a330b71563ecaba63567635a5cfa",
    "start": 5330,
    "end": 5378,
    "quote": "return names(param_id(m_elim_level), m_lparams);",
    "note": "get_rec_lparams: the elimination parameter first (recLParams)."
  },
  {
    "id": "K661",
    "source": "lean4-470d5ce-inductive",
    "file": "trusted-base/sources/lean4-470d5ce-inductive/excerpt-recbuild.txt",
    "sha256": "16fd28eaf75a7fe557f9c66454a2d1bc95e9a330b71563ecaba63567635a5cfa",
    "start": 5744,
    "end": 5841,
    "quote": "for (unsigned i = 0; i < m_ind_types.size(); i++)\n            ms.append(m_rec_infos[i].m_minors);",
    "note": "collect_minor_premises: the minor premises of all types, in type order (mkMinorsAll, D.ctors)."
  },
  {
    "id": "K662",
    "source": "lean4-470d5ce-inductive",
    "file": "trusted-base/sources/lean4-470d5ce-inductive/excerpt-recbuild.txt",
    "sha256": "16fd28eaf75a7fe557f9c66454a2d1bc95e9a330b71563ecaba63567635a5cfa",
    "start": 6290,
    "end": 6460,
    "quote": "rec_app         = mk_app(mk_app(mk_app(mk_app(mk_app(rec_app, m_params), Cs), minors), it_indices), mk_app(u_i, xs));\n                v.push_back(mk_lambda(xs, rec_app));",
    "note": "mk_rec_rules: the recursive call fun xs => I_k.rec params Cs minors is (u xs) (mkRecArg, ihVal)."
  },
  {
    "id": "K663",
    "source": "lean4-470d5ce-inductive",
    "file": "trusted-base/sources/lean4-470d5ce-inductive/excerpt-recbuild.txt",
    "sha256": "16fd28eaf75a7fe557f9c66454a2d1bc95e9a330b71563ecaba63567635a5cfa",
    "start": 6487,
    "end": 6545,
    "quote": "expr e_app    = mk_app(mk_app(minors[minor_idx], b_u), v);",
    "note": "mk_rec_rules: the minor premise applied to the fields and the recursive calls (mkRule, ruleRhs)."
  },
  {
    "id": "K664",
    "source": "lean4-470d5ce-inductive",
    "file": "trusted-base/sources/lean4-470d5ce-inductive/excerpt-recbuild.txt",
    "sha256": "16fd28eaf75a7fe557f9c66454a2d1bc95e9a330b71563ecaba63567635a5cfa",
    "start": 6664,
    "end": 6767,
    "quote": "rules.push_back(recursor_rule(constructor_name(cnstr), b_u.size(), comp_rhs));\n            minor_idx++;",
    "note": "mk_rec_rules: one rule per constructor with its number of fields; the minor index advances (mkRules, rules_shape)."
  },
  {
    "id": "K665",
    "source": "lean4-470d5ce-inductive",
    "file": "trusted-base/sources/lean4-470d5ce-inductive/excerpt-recbuild.txt",
    "sha256": "16fd28eaf75a7fe557f9c66454a2d1bc95e9a330b71563ecaba63567635a5cfa",
    "start": 7216,
    "end": 7680,
    "quote": "expr C_app            = mk_app(mk_app(info.m_C, info.m_indices), info.m_major);\n            expr rec_ty           = mk_pi(info.m_major, C_app);\n            rec_ty                = mk_pi(info.m_indices, rec_ty);\n            rec_ty                = mk_pi(minors, rec_ty);\n            rec_ty                = mk_pi(Cs, rec_ty);\n            rec_ty                = mk_pi(m_params, rec_ty);\n            rec_ty                = infer_implicit(rec_ty, true /* strict */);",
    "note": "declare_recursors: the recursor type Π params Cs minors indices (t : I params indices), C indices t; infer_implicit changes binder information only (declRecs, recTy)."
  },
  {
    "id": "K666",
    "source": "lean4-470d5ce-inductive",
    "file": "trusted-base/sources/lean4-470d5ce-inductive/excerpt-recbuild.txt",
    "sha256": "16fd28eaf75a7fe557f9c66454a2d1bc95e9a330b71563ecaba63567635a5cfa",
    "start": 7908,
    "end": 8025,
    "quote": "m_env.check_name(rec_name);\n            m_env.add_core(constant_info(recursor_val(rec_name, rec_lparams, rec_ty, all,",
    "note": "declare_recursors: the recursor is installed with add_core after check_name (declRecs; TB-K-ENV)."
  },
  {
    "id": "K667",
    "source": "lean4-470d5ce-inductive",
    "file": "trusted-base/sources/lean4-470d5ce-inductive/excerpt-recbuild.txt",
    "sha256": "16fd28eaf75a7fe557f9c66454a2d1bc95e9a330b71563ecaba63567635a5cfa",
    "start": 8838,
    "end": 8961,
    "quote": "init_elim_level();\n        init_K_target();\n        mk_rec_infos();\n        declare_recursors();\n        check_recursors();",
    "note": "add_inductive_fn: the order of the phases; check_recursors re-checks what declare_recursors installed (build)."
  },
  {
    "id": "K668",
    "source": "lean4-470d5ce-inductive",
    "file": "trusted-base/sources/lean4-470d5ce-inductive/excerpt-recbuild.txt",
    "sha256": "16fd28eaf75a7fe557f9c66454a2d1bc95e9a330b71563ecaba63567635a5cfa",
    "start": 8307,
    "end": 8389,
    "quote": "`add_core` installs a recursor and its computation rules without re-checking them.",
    "note": "check_recursors: the defensive re-check of the generated recursor types and rules (residual of TB-K-RECBUILD)."
  },
  {
    "id": "K669",
    "source": "lean4-470d5ce-inductive",
    "file": "trusted-base/sources/lean4-470d5ce-inductive/excerpt-recbuild.txt",
    "sha256": "16fd28eaf75a7fe557f9c66454a2d1bc95e9a330b71563ecaba63567635a5cfa",
    "start": 9410,
    "end": 9502,
    "quote": "expr new_rec_type      = res.restore_nested(rec_info.get_type(), aux_env, aux_rec_name_map);",
    "note": "add_inductive: for nested declarations the recursors of the auxiliary declaration are restored afterwards (not covered: TB-K-INDUCTIVE's restoration floor)."
  },
  {
    "id": "K670",
    "source": "lean4-470d5ce-expr",
    "file": "trusted-base/sources/lean4-470d5ce-expr/excerpt-recbuild.txt",
    "sha256": "3b9b488da4723b00fea2fe17f9d1a7b8174dc4f20e23ab7a5734a5610d23038f",
    "start": 220,
    "end": 374,
    "quote": "} else if (has_loose_bvars_in_domain(new_body, 0, strict)) {\n            return update_binding(t, binding_domain(t), new_body, mk_implicit_binder_info());",
    "note": "infer_implicit changes only binder information, which the term mirror does not carry."
  },
  {
    "id": "K671",
    "source": "lean4-470d5ce-Expr_lean",
    "file": "trusted-base/sources/lean4-470d5ce-Expr_lean/excerpt-recbuild.txt",
    "sha256": "4ff2cd78f177a9f5818fad01ec79b010039e4e154f0025bdb0788fff49fdc321",
    "start": 220,
    "end": 502,
    "quote": "@[export lean_expr_consume_type_annotations]\npartial def consumeTypeAnnotations (e : Expr) : Expr :=\n  if e.isOptParam || e.isAutoParam then\n    consumeTypeAnnotations e.appFn!.appArg!\n  else if e.isOutParam || e.isSemiOutParam then\n    consumeTypeAnnotations e.appArg!\n  else\n    e",
    "note": "consume_type_annotations strips optParam _ _, autoParam _ _, outParam _ and semiOutParam _ at the head (cta)."
  },
  {
    "id": "K900",
    "source": "conleche-b46cb0e-MainTheorem",
    "file": "trusted-base/sources/conleche-b46cb0e-MainTheorem/excerpt.txt",
    "sha256": "74a7f4bfe0969442aebb255702ca358d30fe23f2eed7cf31e76a27a64c69380d",
    "start": 828,
    "end": 1037,
    "quote": "theorem no_proof_of_False (V : Type w) [SetTheory V]\n    (ds : List DeclC) (env : Env)\n    (accepted : checkDecls .verified ds = .ok env) :\n    ¬ ∃ c ∈ env.consts, c.toConstantVal.type = .const falseName [] :=",
    "note": "con-leche's headline theorem at b46cb0e: an environment the verified mode accepts holds no constant of type False, for any V with SetTheory V."
  },
  {
    "id": "K901",
    "source": "conleche-b46cb0e-MainTheorem",
    "file": "trusted-base/sources/conleche-b46cb0e-MainTheorem/excerpt.txt",
    "sha256": "74a7f4bfe0969442aebb255702ca358d30fe23f2eed7cf31e76a27a64c69380d",
    "start": 476,
    "end": 537,
    "quote": "The axioms used are exactly `propext`, `Classical.choice` and",
    "note": "Its stated axiom footprint, guarded by a test module (built here: reports/2026-10-13-global-theorem-routes.md)."
  },
  {
    "id": "K902",
    "source": "conleche-b46cb0e-MainTheorem",
    "file": "trusted-base/sources/conleche-b46cb0e-MainTheorem/excerpt.txt",
    "sha256": "74a7f4bfe0969442aebb255702ca358d30fe23f2eed7cf31e76a27a64c69380d",
    "start": 220,
    "end": 290,
    "quote": "* `False` is built in: the checker installs it from its own pin, and a",
    "note": "False is pinned, so the theorem's False is the standard empty inductive."
  },
  {
    "id": "K903",
    "source": "conleche-b46cb0e-README",
    "file": "trusted-base/sources/conleche-b46cb0e-README/excerpt.txt",
    "sha256": "e03fbb5d1bbfce1fad528a2d4b1b2e188c356f14dee37d0c9df95b7b747a31cd",
    "start": 804,
    "end": 912,
    "quote": "In anticipation of [lean4#14896](https://github.com/leanprover/lean4/pull/14896), theorem bodies are opaque.",
    "note": "By design con-leche never unfolds a theorem body, so it rejects declarations the official kernel accepts by unfolding one."
  },
  {
    "id": "K904",
    "source": "conleche-b46cb0e-README",
    "file": "trusted-base/sources/conleche-b46cb0e-README/excerpt.txt",
    "sha256": "e03fbb5d1bbfce1fad528a2d4b1b2e188c356f14dee37d0c9df95b7b747a31cd",
    "start": 220,
    "end": 355,
    "quote": "It was implemented and proven to be consistent by Claude (Fable and Opus), under heavy supervision by Joachim Breitner at the Lean FRO.",
    "note": "Provenance of the checker and its proof: AI-generated under supervision (TB-THREAT applies to it as to this repository)."
  },
  {
    "id": "K905",
    "source": "conleche-b46cb0e-README",
    "file": "trusted-base/sources/conleche-b46cb0e-README/excerpt.txt",
    "sha256": "e03fbb5d1bbfce1fad528a2d4b1b2e188c356f14dee37d0c9df95b7b747a31cd",
    "start": 1361,
    "end": 1545,
    "quote": "The idea of the consistency proof is that we define a model in set theory, classical and extensional, and show that our checker only accepts Lean terms that have a model in that world.",
    "note": "The proof is a set-theoretic model of what the checker accepts, not a declarative typing judgment."
  },
  {
    "id": "K906",
    "source": "conleche-dd695ca-REFERENCES",
    "file": "trusted-base/sources/conleche-dd695ca-REFERENCES/excerpt.txt",
    "sha256": "1aabef09a2d5bd46b079326a74f079d8bb81bd5b48022a8cd17b70f6144ec9c0",
    "start": 576,
    "end": 691,
    "quote": "Completeness with respect to the official kernel is measured\n  empirically (the kernel arena, Mathlib), not proved.",
    "note": "con-leche claims only the accepting direction; agreement with the official kernel is empirical."
  },
  {
    "id": "K907",
    "source": "conleche-dd695ca-REFERENCES",
    "file": "trusted-base/sources/conleche-dd695ca-REFERENCES/excerpt.txt",
    "sha256": "1aabef09a2d5bd46b079326a74f079d8bb81bd5b48022a8cd17b70f6144ec9c0",
    "start": 220,
    "end": 428,
    "quote": "Nothing of the form \"accepted ⇒ derivable\"\n  is stated, so no metatheory of the abstract calculus (confluence,\n  subject reduction, normalisation, transitivity of definitional\n  equality) is needed or proved.",
    "note": "Why con-leche needs no Pi-injectivity or subject reduction: it targets a model, not a typing judgment."
  },
  {
    "id": "K908",
    "source": "lean4-470d5ce-src-cmake",
    "file": "trusted-base/sources/lean4-470d5ce-src-cmake/excerpt-conleche.txt",
    "sha256": "c627d953435d63fea6e9518124ffb5c5503bd7e0d098e56db420cfb375caee90",
    "start": 220,
    "end": 327,
    "quote": "GIT_REPOSITORY https://github.com/leanprover/con-leche\n    GIT_TAG b46cb0e6138d975e657857526839a3c7d8a1df20",
    "note": "The pinned toolchain bundles con-leche at b46cb0e, the commit whose main theorem K900 quotes."
  },
  {
    "id": "K909",
    "source": "lean4-v4.35.0-src-cmake",
    "file": "trusted-base/sources/lean4-v4.35.0-src-cmake/excerpt.txt",
    "sha256": "824c93cd4419fa95f5d271691ed69ac42c0401c2e59e35a2c290bc10eb503a71",
    "start": 220,
    "end": 327,
    "quote": "GIT_REPOSITORY https://github.com/leanprover/con-leche\n    GIT_TAG 67f04630d88718e81aa4d07ab64501f68f105398",
    "note": "v4.35.0 bundles con-leche 67f0463, whose lean-toolchain is v4.35.0-rc3: the OB-1 runtime gap is closed upstream (also at v4.35.0-rc4)."
  },
  {
    "id": "K910",
    "source": "lean4-470d5ce-lake-check-cli",
    "file": "trusted-base/sources/lean4-470d5ce-lake-check-cli/excerpt-conleche.txt",
    "sha256": "44c22567548e2dc752ee80d628e03a7ddcae41d2d8576e0dc2f7c1ea11a5bfc4",
    "start": 220,
    "end": 265,
    "quote": "(\"con-leche\", #[(exe \"con-leche\").toString]),",
    "note": "The paranoid gate runs con-leche with no mode flag, so in its default verified mode."
  },
  {
    "id": "K911",
    "source": "conleche-b46cb0e-MainTheorem",
    "file": "trusted-base/sources/conleche-b46cb0e-MainTheorem/excerpt-mode.txt",
    "sha256": "5db3fae9853a3a28bd348d1838507866e77ea8b98252714f1b31ea9613caacfa",
    "start": 220,
    "end": 254,
    "quote": "`.verified` is the\n  default mode.",
    "note": "The mode the theorem is about is con-leche's default, the one the gate runs (K910)."
  }
];

module.exports = { RECEIPTS };
