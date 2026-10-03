# Layer 2 scoping: what the map needs, and which libraries cover it

Date: 2026-10-03. Scopes README layer 2 (Libraries) against the map at commit 6eb58f8 (`builtFrom` in its MANIFEST.json). Data and scripts: `reports/layer2/`. Nothing here is pinned: `lakefile.toml` and `lean-toolchain` are unchanged. Every number is marked **measured** (a command was run, the script is in `reports/layer2/`) or **estimated** (a judgment or extrapolation). The clones used are deleted; each was a shallow fetch of the commit named in the tables.

## 1. The map's targets

The map has 1,965 entries. 329 are clone pointers resolved to another entry, which leaves 1,636 distinct entries ("homes"). By domain: D1 combinatorics 117, D2 algebra and algebraic geometry 174, D3 logic 153, D4 topology and geometry 374, D5 probability and information 89, D6 analysis 152, D7 category theory 428, D8 computation 149 (measured). 1,954 entries carry the status "Unformalized / Unvalidated / Unreviewed", and 10,992 of 11,790 fields are unchecked (the map's own counts).

What is already formal (measured, from map.json):

| Source | Entries | Claims | Pin |
|---|---|---|---|
| Mathlib links (`mapfill/formal.js`) | 58 | 105 links to 93 declarations; 65 graded exact | Mathlib 380f2aa |
| The map's own `lean/` project | 12 | 45, all proved, over 36 receipted definitions | same Mathlib, toolchain v4.35.0-rc3 |

So 70 of 1,965 entries (3.6%) touch a formal statement at all. No library other than Mathlib is referenced anywhere in the map. `lean/WISHLIST.md` names eight notions Mathlib lacks, ordered by the composites they would unlock.

The map also imports three sibling paper catalogues, which name the programs the map serves: `pnp` (1,325 papers, complexity theory and P vs NP), `physics` (278, quantum gravity and holography), `pde` (4, Navier-Stokes blow-up) (measured).

Two structural facts set the shape of the gap. First, 420 of the 1,636 homes have "transform" in their name or description, and the integral transforms are the most cloned entries in the map: D6-022 (Fourier) and fourteen others have six clone pointers each (measured). Second, centrality in the map is concentrated. `central.py` scores each home by clone in-degree, references from other entries, composite use, audit chain use, wishlist rows and bridge tags; 1,396 homes score 0 and 59 score 4 or more (measured).

## 2. Coverage by library

**Method.** Three passes. (a) A port of the map's own name matcher (`formal.mjs --candidates`) run against each library's module titles: a recall bound only, full of false friends (complexitylib "matches" 60 entries, none real). (b) Hand grades of a uniform random sample of 60 homes (seed 20261003) against every library. (c) Hand grades of the 59 central homes. A grade is full (the library states the entry's main claim), partial (it defines the operation and states some claims), definitions only, or none. Grades come from searching the pinned sources for the declarations, not from reading every proof, so they are judgments, like the map's match grades (**estimated**; per-entry grades and notes are in `coverage.json`).

Mathlib on the uniform sample: full 14 of 60, partial 8, definitions only 3, none 35. With 95% Wilson intervals, Mathlib states the main claim of 14% to 35% of homes and some claim of about 25% to 50%. Every other library added two partial grades between them: strong normalization of STLC in CSLib (D3-005), and the stochastic integral in the brownian-motion project (D6-077). On the central 59, Mathlib does worse: full 5, partial 4, definitions only 7, none 43. One more is partial in Carleson (Hilbert transform, D6-067). The map's own `lean/` covers five central entries that no library does.

| Library (commit) | Toolchain | Mathlib it pins | Size | Trust surface | Map coverage |
|---|---|---|---|---|---|
| Mathlib (380f2aa, the map's pin) | v4.35.0-rc3, matches | n/a | 583,213 declarations, 11,024 modules in `import Mathlib` | see below: clean | sample: 14 full, 8 partial, 3 definitions only; central: 5, 4, 7 |
| CSLib (tag v4.35.0-rc3, a91aaaf) | matches | c55e6e7 (rc3 tag) | 271 files, 42k lines | grep: 0 axioms, 0 `native_decide`, 0 `sorry`, 1 `addDecl` | sample: 1 partial, 1 definitions only; computability and lambda calculus |
| complexitylib (a7f3dad, no tags) | matches | c55e6e7, plus a CSLib fork (SamuelSchlesinger/cslib 2a4389b) | 2,465 files, 634k lines | grep: 0 axioms, 0 `sorry`; 12 `native_decide` in 4 `Validation` files, none in the root's import closure (import graph, measured) | 0 in sample; serves the pnp catalogue (Cook-Levin, PCP, hierarchies) |
| FLT (tag v4.35.0-rc3, 1f10207) | matches | 5e0c4e5 | 271 files, 59k lines | 3 axioms, one of them `knownin1980s {P : Prop} : P`; 60 `sorry` | 0 |
| PFR (tag v4.35.0-rc3, 3dc4c45) | matches | c55e6e7 | 76 files, 22k lines | 6 `sorry` | 0 (entropy, D5) |
| LeanCamCombi (tag v4.35.0-rc3) | matches | c55e6e7 | 21 files | 3 axioms of the form `{P : Prop} : P`; 29 `sorry` | 0 |
| sphere-eversion (df3e74a) | matches | 5e0c4e5 | 65 files, 15k lines | 6 `sorry` | 0 (h-principle, D4) |
| Carleson (493c9ec) | v4.34.0-rc2, no | b63493a | 121 files, 50k lines | 13 `sorry` | 1 central partial (D6-067) |
| PhysLean (d630c36) | v4.34.1, no | d13f23b | 1,000 files, 263k lines | 12 `native_decide` (SU(5) charge lemmas), 16 `sorry` | 0; serves the physics catalogue |
| infinity-cosmos (545d64b) | v4.34.0-rc1, no | 1fe0a51 | 32 files | grep clean | 0 graded |
| Foundation (7906b59) | v4.34.0, no | 5ed2965 | 301 files, 77k lines | grep clean | 0 in sample |
| brownian-motion (0d5b6eb) | v4.33.0-rc1, no | 0434c03 | 97 files | 25 `sorry` | 1 sample partial (D6-077) |
| circuit-complexity (9b19e6c) | v4.33.1, no | 0df444a | 107 files | grep clean | 0 |
| descriptive-complexity (a00117c) | v4.34.0, no | 5ed2965 | 728 files | grep clean | 0 |
| Lean-QuantumInfo (56e83a9) | v4.28.0, no | 8f9d9cf | 94 files | 53 `sorry` | 0 |
| lean4lean (8223d22) | v4.33.0-rc2, no | none | 112 files | 73 axioms, 112 `sorry` (a verification project) | 0; already in the toolchain as a checker |

Toolchains and pins are **measured** (`git ls-remote`, `lean-toolchain` and `lake-manifest.json` at the commit). The grep counts are **measured** but coarse: comments are stripped and test directories are included, so they bound the surface rather than describe a closure. Coverage is **estimated** as described above.

**Mathlib's trust surface, measured.** `TrustSurface.lean` imports all of Mathlib at 380f2aa and walks the environment (545 s, 803,196 constants). The 84 declared axioms are the standard three, `sorryAx`, eight compiler-internal axioms in `Init` (`lcProof`, `lcCast` and others) and 72 Lake build-configuration axioms. Mathlib, Batteries, Aesop, Qq, Plausible and ProofWidgets declare none, so no `native_decide` axiom is present. Of 588,500 safe theorems and definitions outside the core packages, exactly one reaches an axiom beyond the standard three: `ImportGraph.Lake.IO.getWorkspace` reaches `Lake.OpaqueConfigTarget.def`, a tooling definition. No Mathlib declaration reaches `sorryAx`. Inside the Mathlib package there are 70 unsafe, 1,069 partial and 31 `implemented_by` constants, and no `extern`. All are meta code. The kernel cannot let a safe declaration refer to an unsafe one, and partial and `implemented_by` definitions are opaque to it. They are part of the elaborator's trusted base, not the kernel's.

**Toolchain and Mathlib pins, measured.** Mathlib's tag `v4.35.0-rc3` is c55e6e7 (2026-09-24), and the map pins 380f2aa (2026-09-30). The tag is an ancestor of the map's pin, 133 commits earlier, and FLT's and sphere-eversion's 5e0c4e5 is 131 commits earlier. All three are on our toolchain. A Lake workspace holds one Mathlib, so pinning CSLib or complexitylib next to the map's Mathlib means building them against 380f2aa, or moving the Mathlib pin back to the tag. Whether they build against 380f2aa is not tested.

**Build and check cost, measured.** `lake exe cache get` at 380f2aa fetched 8,959 olean archives, 7.1 GB unpacked, in under 30 minutes on this container. The map's `lean/` project built against it in 112 s. `leanexport` of the closure of the map's 43 claim declarations took 13 s and gave 26,250 declarations (19,020 theorems, 6,442 definitions, 760 inductives, 3 axioms) in 150 MB. `lake check --from-export --paranoid` on that closure: all six kernels accept, axioms the standard three, 136 s. The same for the map's 93 linked Mathlib declarations: 92 export, giving a closure of 71,005 declarations (54,284 theorems) in 542 MB, exported in 133 s; all six kernels accept, axioms the standard three, 645 s. The 93rd, `SmoothBumpCovering.embeddingPiTangent_injective` (D4-427, graded related), is not in the environment under that name: `WhitneyEmbedding.lean` is a `module` file and the theorem sits outside a public section, so it is stored as `_private.Mathlib.Geometry.Manifold.WhitneyEmbedding.0.SmoothBumpCovering.embeddingPiTangent_injective`. The map's link is right about the source and wrong about what a downstream file can name. A probe theorem about Galois connections had a closure of 337 declarations, and all six kernels accepted it in 2 s. Building Mathlib from source without the cache was not measured (**estimated** at several hours on four cores).

## 3. What nothing covers

Ranked by summed centrality score over the 59 central homes (the score in `central.json`):

| Rank | Gap | Central homes | Score | Libraries |
|---|---|---|---|---|
| 1 | Integral transforms beyond Fourier and Mellin: wavelets, Laplace, Hankel, Hilbert, Radon, Gabor, short-time Fourier, the discrete sine, cosine and Hartley transforms, NTT and others | 35 | 184 (174 from clone pointers) | Mathlib has only the Fourier transform (continuous, on ZMod and on AddCircle) and Mellin; Carleson has the Hilbert kernel |
| 2 | Birational geometry of surfaces: blow-up, blow-down, strict transform, intersection numbers | 3 | 25 | none; wishlist row 1, the weakest links of three composites |
| 3 | Topos levels, the Aufhebung, the Doob h-transform, the topological cone | 3 | 18 | none; proved only in the map's `lean/` |
| 4 | Nerve theorem and face posets of simplicial complexes | 2 | 13 | none; Mathlib has simplicial complexes and the Cech nerve of an arrow |
| 5 | Littlewood-Paley theory and Duhamel's principle (C0 semigroups) | 2 | 12 | none, Carleson included |
| 6 | Hodge decomposition, curvature, parallel transport | 1 central, 2 in the sample | 9 | none; Mathlib has the Hodge star and covariant derivatives |
| 7 | Knot theory (Reidemeister moves, connected sum, ambient isotopy), chordal graphs, QR-type decompositions | 3 central, 4 in the sample | 13 | none |

The sample adds gaps of low centrality that no library touches at all: persistence and topological data analysis, contact and symplectic geometry, Poincare duality and the universal coefficient theorem, the Bockstein homomorphism, Weihrauch and Baire-class reductions, symmetric functions (Kostka numbers, evacuation), PROPs and dagger categories, Hochschild and cyclic homology. Applied to 1,636 homes, the sample's 35 of 60 with nothing in Mathlib puts roughly 950 homes (95% interval about 750 to 1,140) beyond every library checked (**estimated**).

Rank 1 dominates by a factor of seven, and most of it is one missing foundation repeated: an integral transform with a kernel, on a function space, with an inversion theorem. Mathlib's Fourier and Mellin files are the template. Rank 2 is the one the map's composites already wait on.

## 4. Recommendation

**Pin Mathlib first, at 380f2aa.** It is the only candidate with real coverage, it is already the map's pin, its toolchain is ours, and its trust surface is measured clean. Pin it in a new library target such as `Libraries/`, never inside `Formalization/Kernel/`. The probe closure above contains `Lean.Syntax`, the nested inductive that the omega-free work removed from the closed library, so Mathlib-backed theorems would trip `tests/KernelExposure.lean` if they shared its scope.

The audit pipeline for the pin, in order:

1. Pin check. `curl -sS https://raw.githubusercontent.com/leanprover-community/mathlib4/<rev>/lean-toolchain` must print `leanprover/lean4:v4.35.0-rc3`, and every package in our `lake-manifest.json` must carry the rev in Mathlib's manifest at the pin (batteries 950339c, aesop a92ed98, Qq 37b0ba0, plausible b7fb2b8, ProofWidgets 87dfe77, importGraph 103cd9a, LeanSearchClient c35806f, Cli 843844f).
2. Olean provenance. `lake exe cache get` trusts cache.mathlib.org for the content of every definition. The kernels check well-typedness, not that a definition is the one in the source. Once per pin, build from source (`lake build` with no cache) and compare `leanexport` output against the cache-based build. Until this is done, the oleans are an assumption on the ledger.
3. Environment census. `lake env lean --run reports/layer2/TrustSurface.lean`. Fail unless the declared axioms are a subset of {the standard three, `sorryAx`, the eight `Init` compiler axioms, `Lake.*`}, and unless no declaration in the `Mathlib` package reaches an axiom beyond the standard three.
4. Closure re-check per cited declaration. `lake env leanexport <Module> -- <decls> > x.ndjson`, then `lake check --from-export x.ndjson --paranoid`. Status "known" (CONTRACT.md) requires all six kernels to accept and the axioms to be the standard three. Done once in this scoping for the 43 claim declarations of the map's `lean/` and 92 of the 93 linked Mathlib declarations: accepted (section 2). It still has to run from a source-built Mathlib (step 2) before any of them is "known". Names that resolve only as `_private.*` are cited through a public theorem instead.
5. Definitions and fidelity. For each cited declaration, list the definitions in its statement (as the map's `scripts/lean.mjs --audit` does), and receipt the statement text at the pin (as `formal.mjs --verify` does, by file hash).
6. Non-degeneracy. For each cited theorem, a compiled example in `Libraries/` that instantiates the hypotheses on a concrete object, showing they are satisfiable and the conclusion is not vacuous.
7. Kernel exposure report. Record, per closure, whether it contains `Lean.Syntax`, `Nat.gcd` on literals, `Lean.Omega` or `Acc`. This decides which kernel bug classes in the ledger the citation inherits.

Graduated verdicts:

| Library | Verdict |
|---|---|
| Mathlib 380f2aa | **Pin first.** Coverage is real but partial: about a quarter of homes in full, a third with some claim, and under a fifth of the central ones. Trust surface measured clean. Holds as "known" only per declaration, after steps 2 to 6. |
| CSLib, complexitylib | **Pin second, for the pnp program, after reconciling the Mathlib pin.** Toolchain matches. Grep shows a clean default target, measured for complexitylib down to the import graph. They cover almost nothing on the map but the core of the pnp catalogue. complexitylib also depends on a CSLib fork, which has to be pinned and audited as a library of its own. |
| sphere-eversion, PFR | **Compatible, low value now.** On our toolchain and nearly clean, with no map node in either graded set. |
| FLT, LeanCamCombi | **Hold only as "stated".** Each declares a global axiom that proves any proposition, plus sorries. A citation is admissible only after its closure is shown free of these, and the default status is a liability. |
| Carleson, PhysLean, Foundation, infinity-cosmos, brownian-motion, circuit-complexity, descriptive-complexity, Lean-QuantumInfo | **Defer.** Each is on an older toolchain. Carleson (Hilbert transform) and PhysLean (the physics catalogue) are the first to revisit when they move to v4.35. |
| lean4lean | **Not a layer-2 library.** It is a checker, already inside `lake check --paranoid`, and belongs to layer 1. |

Section 3 says the larger result: no library pin closes most of the map. Rank 1 and rank 2 have to be built here, as blueprints on top of Mathlib.

## Limits

- The 60-entry sample has no D5 entry, so probability and information theory is graded only through the central set and the grep. PFR and brownian-motion may cover more of D5 than shown.
- Grades are by search, not by reading proofs, and the same grader made both sets. The map's blind second reading of its Mathlib grades agreed 71% (kappa 0.48), and an error rate of that size applies here too.
- Grep counts include tests and docstrings. Only Mathlib's surface and complexitylib's `native_decide` reachability were measured on the environment or the import graph.
- The two closure re-checks used the cache oleans, so they show the cached declarations are well typed, not that they match the source (step 2).
- `lake check` exports the default target. Whether it replays imported Mathlib modules or only the closure was not tested in a sandboxed build with a git dependency. The `--from-export` route above avoids the question.
