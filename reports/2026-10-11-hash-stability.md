# Statement hashes across Mathlib versions

Date 2026-10-11. Evidence marks: **read**, **secondary**, **inferred**, **recalled**, **unknown**. Verdicts: confirmed, marginal, plausible, needs refinement, dead. Working files in `reports/hashstab/`.

## Question

A tool that decomposes a submitted Lean proof into statements, hashes them, and checks each against statements already known, needs the hash to identify a statement across Mathlib versions (Research_OS session, 2026-10-11). Two questions decide whether it can: (1) what fraction of Mathlib's theorems keep their statement hash across a few months, and (2) of those that do not, what fraction can be certified equivalent mechanically, by carrying the old definitions into the new version and checking definitional equality. The second was proposed in that session as the middle tier of matching (re-elaboration); this report tests the proposal.

## Method

**Versions.** Mathlib `a1566c2` (2026-07-01, toolchain v4.32.0-rc1) and `380f2aa` (2026-09-30, v4.35.0-rc3, the pin of A-Viable-Fork/Math_Map), each with its prebuilt build files from the Mathlib cache.

**Hashes** (`hashstab/hasher/StmtHash.lean`). For every constant in each environment (763,080 and 803,196), two 64-bit hashes:

- **deep:** each constant it mentions is replaced by that constant's own deep hash, recursively; a theorem is hashed by its statement alone (proof irrelevance), a definition by its type and value, an inductive by its type and constructor types; binder names, binder info and metadata are ignored, and universe parameters are numbered by position. A reference back into a declaration being hashed (a recursive inductive) hashes as a fixed marker.
- **shallow:** the same, with each mentioned constant kept by name.

The mixing function is written in UInt64 arithmetic in the file itself, so both toolchains compute the same function; core declarations (`Nat.add`, `Nat.rec`, `Eq`, `propext`, `Classical.choice`, `Nat.succ_le_iff`, `List.map`) hash identically in both (**read**, the two tables). Identical hashes for distinct auto-generated declarations (`_autoParam`, `_simp_1_3`, `_sparseCasesOn_1`) were inspected and are identical content.

**Population.** Public Mathlib theorems of the older version (252,496): kind theorem, module under `Mathlib.`, and no internal name component (`_`-prefixed, `proof_n`, `match_n`, `eq_n`, recursor and no-confusion machinery; the filter is in `hashstab/analyze.py`). Theorems are paired across versions by name.

**Roots.** A changed declaration (deep hash differs) is a root when its own text changed (shallow hash differs). A theorem whose own text is unchanged but whose deep hash changed inherited the change from roots in its dependency closure.

**Transport** (`hashstab/xport/Xport.lean`). For a sample of roots, each root's type, value (for a definition) and constructor types (for an inductive) are exported from the older environment as terms naming constants, rebuilt by name in the newer environment, and compared with the newer declaration of the same name by `isDefEq`. A root whose parts are all definitionally equal is certified relative to its dependencies. A changed theorem is certified when every root in its closure is (the argument is by induction on dependency order: **inferred**, not proved).

## Results

**Part 1: stability** (`hashstab/summary.json`, `hashstab/content-match.json`).

| Outcome for the 252,496 theorems | Count | Share |
|---|---|---|
| Same name, same deep hash | 15,533 | 6.2% |
| Own text unchanged, deep hash changed (cascade) | 190,507 | 75.5% |
| Own statement text changed | 44,049 | 17.4% |
| Name gone | 2,673 | 1.1% |

Matching by content regardless of name finds 15,686 (6.2%): renames account for almost none of the loss (266 theorems changed only in the names their statements mention, and 127 of the gone names reappear under another name). Across the whole environment 628,842 declarations changed, 96,414 of them roots; 16,316 roots reach the cascade, a changed theorem reaches a median of 29 of them, and none of the cascade is unexplained by a root.

The roots are concentrated (`hashstab/curve.json`, `hashstab/roots-top300.txt`):

| Roots certified by hand, most-reaching first | Cascaded theorems restored |
|---|---|
| 5 | 28,191 (14.8%) |
| 100 | 43,134 (22.6%) |
| 1,000 | 98,752 (51.8%) |
| 5,000 | 169,226 (88.8%) |
| all 16,316 | 190,507 |

The top roots are genuine restructurings (**read**, `#print` in each version): Lean core redefined `Decidable` between v4.32 and v4.35 from an inductive with constructors `isFalse` and `isTrue` into a structure of a `Bool` and a proof that it reflects the proposition, so `Decidable.decide`, `dite`, `ite` and `Nat.decLe` change with it (each reaches about 185,000 changed theorems); Mathlib flattened `Monoid` (no longer extending `Semigroup` first) and reordered its fields, and the additive and ring hierarchies change with it.

**Part 2: transport** (`hashstab/roots-check.tsv`; 1,495 roots exported, the 300 most-reaching and 1,200 drawn at random from the rest).

| Verdict | Top 300 | Random 1,200 |
|---|---|---|
| Definitionally equal (certified relative to dependencies) | 186 | 598 |
| A name it mentions is gone (renamed or removed) | 37 | 344 |
| Not definitionally equal (type, value or a constructor) | 55 | 197 |
| Old term ill-typed in the new version | 18 | 32 |
| Universe arity or constructor count changed | 3 | 22 |
| Not exported or not parsed | 1 | 7 |

Half or more of the roots carry over, but a theorem is restored only when all of its roots do (`hashstab/certify.json`): of the 56,582 cascaded theorems whose roots all lie in the top 300, **225 (0.4%)** have every root certified. The blockers are the same few roots: `Decidable` (constructor count changed; 55,389 of the 56,582), `Decidable.decide`, `dite` and `ite` (their old values, which case on the old constructors, are ill-typed in the new version), `Nat.decLe`, `AddMonoid`, `AddMonoid.toZero` and `Monoid` (not definitionally equal).

## Verdicts

- **Exact matching across versions: dead** for a three-month gap. 6.2% of theorems keep their hash. It works within one version, which is where a submission is checked.
- **Re-elaboration as the middle tier: dead.** It certifies cosmetic changes (half the roots) and nothing that rests on a real restructuring, and almost every theorem rests on one. The session that proposed it was told so; this report is the record.
- **Hand-written equivalences at the roots: plausible, needs refinement** (generation). A few bridges at the top cover most of the cascade. For `Decidable`: every instance of `Decidable p` is a subsingleton in both versions, so a statement that uses decidability only through instances should mean the same thing whatever definition sits beneath. For the `Monoid` family: an equivalence of the old and new structures, and a transport argument for statements about them. The gap is that Lean has no general transport along equivalences, so each bridge needs its own argument for why the statements above it carry over, and that argument is the thing to prove.

## Limits

One interval (three months, two toolchains); a shorter interval within one toolchain should be far more stable (**inferred**, untested). Pairing is by name, so renamed theorems count as gone unless their content matches. The population filter is a heuristic. A rename map (Mathlib's deprecation aliases) would move some "name gone" roots to certified; it was not tried. The transport argument is inferred, the sample is 1,495 of 16,316 reaching roots, and the hash is 64 bits (collisions negligible at this size, **inferred**).

## Reproduce

Clone Mathlib at each commit and run `lake exe cache get`. Build `hashstab/hasher` and `hashstab/xport` under each toolchain (copy the directory and set `lean-toolchain`). With `LEAN_PATH` covering the checkout's `.lake/build/lib/lean` and each package's, and the matching toolchain's `lean` first on `PATH`, run `stmthash hashA.tsv` (older) and `stmthash hashB.tsv` (newer); each takes about ten minutes and 7 GB and writes about 360 MB. Then, in a directory holding both tables and an output directory `hs/`: `python3 analyze.py hashA.tsv hashB.tsv hs`, `python3 curve.py hashA.tsv hashB.tsv hs`, `xport export hs/sample-roots.txt hs/roots-old.jsonl` (older), `xport check hs/roots-old.jsonl hs/roots-check.tsv` (newer), `python3 certify.py`. The hash tables are not kept here for their size.

## Next

Write the `Decidable` bridge as a Lean argument and measure how many theorems it restores together with the certified roots; then the `Monoid` family. Measure the same statistics across one month within one toolchain, the interval a working map would actually see.
