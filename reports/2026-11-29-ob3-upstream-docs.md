# OB-3 upstream: the comparator's trust boundary is now documented

Date 2026-11-29. Evidence marks: **read**, **secondary**, **inferred**, **recalled**, **unknown**. Verdicts: confirmed, marginal, plausible, needs refinement, dead. Written by a session at the owner's ask ("look more into the findings anyways; I think the big one ended up being more of a documentation lapse"), to decide whether this repository can be made public. Nothing here was sent, and no status in `OUTBOUND.md` is changed by this report.

## What OB-3 said

`lake comparator` in its default mode builds the challenge from the solver's project, so the project's lakefile (B1: `srcDir`) or a shipped `.lake` cache (B2) chooses the challenge statement, and all six kernels certify the weakened statement (`reports/2026-10-03-comparator-audit.md`, rows B1 and B2). At the pinned toolchain the help text called the project "untrusted input". The review of 2026-10-13 (`reports/2026-10-13-outbound-review.md`, on the unmerged branch `claude/outbound-review`, draft pull request 13) found the reference manual's Validating Proofs page silent on where the challenge is built, and kept OB-3 confirmed and security-sensitive.

## What upstream says now

Read in `src/lake/Lake/CLI/Help.lean` of leanprover/lean4, fetched raw at each tag on 2026-11-29:

| Tag | Comparator help |
|---|---|
| v4.35.0-rc3 (this repository's pin), v4.35.0-rc4, v4.35.0, v4.36.0-rc1, v4.36.0-rc2, v4.36.0 | "The project is untrusted input: its configuration is evaluated, and its code built and exported, inside a `bwrap` sandbox" |
| v4.37.0-rc1 and `master` | a REQUIREMENTS list: "Comparator is only able to provide these guarantees under the following assumptions", among them "2. `lakefile.toml`/`lakefile.lean` and `lake-manifest.json` as well as all the dependencies they require are trusted." and "3. The project operates from a clean build, that is, there is no pre-existing `.lake` directory." |

On `master` (file sha256 prefix `d05aeae1f390b877`), the sentence "The project is untrusted input" survives only in `helpCheck`, the help for `lake check` (line 581), and no longer in `helpComparator` (from line 417).

## Verdict

**OB-3 as a security report: dead from v4.37.0-rc1.** B1 violates requirement 2 and B2 violates requirement 3, so both attacks now sit outside the documented guarantees. The owner's reading holds: the gap was a documentation lapse, and upstream has closed it in the help text. For v4.35.0 to v4.36.0 the lapse stands as described, since those releases promise what the default mode does not deliver; a user on those versions who follows the help text can be fooled (**inferred** from the audit's runs at the pin and the unchanged help through v4.36.0).

Not checked here: whether the reference manual's Validating Proofs page was changed to match (**unknown**), and the commit that changed the help (the GitHub API was not open to this session; the tag comparison bounds it between v4.36.0 and v4.37.0-rc1).

## What is left

1. **A lead, untested: `lake check`.** Its help still says the project is untrusted input. The audit attacked only `lake comparator`. Whether a shipped `.lake` cache or a lakefile can make `lake check` replay something other than what the sources state is **unknown**; B2's shape is the test to try first. If it holds, it is a new finding for `OUTBOUND.md`, held as OB-3 was.
2. **This repository's own wording.** TB-COMPARATOR and the gold standard (`scripts/gold.sh`, the README) build the challenge from a judge-built export with `--challenge-from-export`, which meets the new requirements and goes beyond them. Their explanations of why can now cite the upstream requirements instead of an undocumented attack.
3. **The negative controls stay.** `tests/negative/comparator-attacks.sh` shows what happens when requirements 2 and 3 are broken, which is a check worth publishing.

## For publication

With OB-3 documented upstream, and the 2026-10-13 review's rulings closing OB-1 and withdrawing OB-4 to OB-6 (OB-5 declined upstream as #13620; OB-6's panic noted upstream in 2022), the held material left in this repository is OB-2 (a positive patch, comment drafted), OB-7 (an older-kernel consequence, inferred and unreproduced; current kernels reject it) and the `lake check` lead above. The owner decides whether those block making the repository public; none is a live attack on a current release that this report found.
