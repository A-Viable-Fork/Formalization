# Map intake stress test: what an entry captures, and what generation and LLM use need

Date: 2026-11-06. The operator's question: does the map's intake need more variety or more fidelity in what it captures, so that the map serves generation and language-model use? Read against A-Viable-Fork/Math_Map at `0a3c92b` (its `map.json` built from `dacfc7c`), Mathlib at `380f2aa` (the map's pin) and the toolchain `v4.35.0-rc3`. Working files are in `reports/intake/`; the Lean is `Bridges/Bridges/Laplace.lean`. Evidence marks follow the kit conventions: **measured** (a script in `reports/intake/` computes it), **read** (seen in the map at that commit), **inferred**, **recalled**, **compiled** (a Lean proof on the standard axioms, its closure accepted by the six kernels of `lake check --paranoid`; short of the ledger's "proved", which CONTRACT.md reserves for proofs that have passed the gold standard). Everything under "Proposals" is generation.

## Verdicts

| Question | Verdict |
|---|---|
| Is what an entry captures accurate? | **Marginal.** At the level of gist, mostly yes. As claims, rarely: every claim of the two Laplace entries needed hypotheses the entry does not state, and none of their 4 "preserved" items is an invariant of the object. |
| Does the schema hold the content generation runs on? | **Needs refinement; the largest gap.** One shape (an operation that preserves and breaks things) carries everything. The content that steers generation and route finding, which structure on one side becomes which on the other, how entries relate, what cannot be done, has no slot. |
| Does the intake keep what the landed map already had? | **No, for one layer: confirmed.** The landed map's relation metadata (isomorphism cluster, departure, clone status) is read by the parser and dropped from `map.json`: 513 entries. |
| Is the landed data clean? | **No, in D8: confirmed.** 13 unflagged D8 rows carry another entry's content, on top of the 7 already flagged. |
| Can a claim of the map be proved as written? | **Yes, once its hypotheses are supplied.** The Laplace entries D6-086 and D6-073 are stated and proved in Lean over Mathlib, 35 theorems on the standard axioms, accepted by six kernels. Since this report was first pushed, the 23 theorems it cites pass the gold standard (section 9). |

## 1. Measurements (measured: `reports/intake/measure.mjs`)

Over the 1,693 mathematical homes (D1 to D8, clones excluded):

| What | Count |
|---|---|
| Median words per field: description, input, output, preserved, broken | 13, 5, 4, 4, 3 |
| Items in preserved / broken (split on commas and semicolons) | 2,791 / 2,033 |
| Homes stating a hypothesis inline (if, when, provided, requires, for all, ...) | 207 |
| Entries with a structured `conditions` record | 10 |
| Homes with quantitative content (O(...), bounds, epsilon, error) / probabilistic content | 241 / 52 |
| Homes with an intertwining phrase (an arrow, "becomes", "maps X to", "corresponds to") in some field / in preserved | 244 / 17 |
| Homes stating a relation to another operation only in prose (inverse, dual, adjoint, generalizes, analogue, limit, discretization, composite) | 158 |
| Name-mention edges: a description naming another home | 148, from 127 homes |
| "X" and "Inverse X" both homes, linked by nothing but the name | 8 pairs |
| Groups of homes sharing a normalized name / of those, with divergent content | 94 / 82 |
| Homes typed with named invariants and kinds (usable by `compose.mjs`) | 20 |
| Landed entries whose status field is the same string | 1,954 of 1,954 |
| Homes whose complexity is N/A, "Depends", "Set-theoretic" or a pointer | 954 |

Two readings. The fields are short labels, not claims: four words cannot carry a hypothesis, a direction or a quantity, so where those exist they sit in the description or nowhere (207 inline hypotheses against 10 structured ones). And the map's relational content exists but lives in prose: 158 homes state a relation, 244 an intertwining, and only 20 are typed for the checker.

## 2. What preserved and broken actually hold (inferred: `sample.json`, `tally.mjs`)

A seeded sample (seed 20261106, six homes per domain, 48 entries, `draw.mjs`), each item of preserved and broken graded by what it is, not whether it is true. One grader, so these are leads with the bias of one reader.

| Preserved items (85) | Count |
|---|---|
| Invariant of the object, carried through | 40 (47%) |
| True of the output by construction (carries nothing) | 11 |
| Too vague to check | 10 |
| Named theorem or identity standing in for a claim | 9 |
| Intertwining (structure on one side becomes another on the other) | 7 |
| Property of the operator (linearity, functoriality) | 3 |
| Assumption placed in the field; approximate or probabilistic; universal property | 2, 2, 1 |

| Broken items (53) | Count |
|---|---|
| Too vague to check | 19 |
| An invariant lost | 12 |
| The representation itself (true of any representation change) | 6 |
| Changed by a definite rule | 5 |
| An intertwining or duality placed in broken | 4 |
| May fail; nothing; restates the input | 3, 3, 1 |

| Entry | Count of 48 |
|---|---|
| Is an operation | 33 |
| Is a theorem, an existence statement, a relation, a class of maps, or a composite | 5, 2, 2, 2, 1 |
| Unidentifiable, or misaligned (D8-220) | 2, 1 |
| A claim needs a hypothesis the entry never states | 11 |
| States a relation to another operation in prose | 9 |
| Input precise enough to state formally / partial / vague | 26 / 16 / 6 |
| Multi-input, parameterized, non-unique output, partial, dependent output | 5, 4, 3, 2, 1 |

Under half of "preserved" is what the field's name promises. The rest is the operator's own properties, theorems, restatements of the output, and intertwinings; and broken is vague more often than not. Intertwinings land on either side: D1-002 files "clique/independent set duality" under broken, D8-125 "products become sums" under broken, D6-032 "convolution -> multiplication" under preserved. One field name for several kinds of content is the fidelity problem in its plainest form, because a reader (a person, `compose.mjs`, or a model) cannot tell which reading applies. A quarter of the sampled entries are not operations at all, and the schema has no way to say so.

## 3. Route probe (read: `routes.json`)

Nineteen known solution routes, each checked for the entries it needs and for where the rule that makes it work sits:

| Where the rule sits | Routes |
|---|---|
| In a field | 8 (Brouwer by homology, Galois correspondence, Johnson-Lindenstrauss, Tseitin, sampling, characteristic functions, Curry-Howard, analytic continuation) |
| Misfiled or imprecise | 3 (FFT convolution is circular; log's "products become sums" filed as broken; Kramers-Wannier without its hypotheses) |
| Description only | 2 (matrix powers by diagonalization, the Legendre dictionary of mechanics) |
| Absent from the entry | 3 (Laplace's derivative rule, Fourier's derivative rule, the generating-function shift rule) |
| No entry | 3 (residue theorem, Wick rotation, Moebius inversion) |

Typed for `compose.mjs`: 1 route of 19 (the sampling addition). So an LLM using the map can find most entries by text, but it reaches the rule in under half the routes, and the checker can judge almost none of them. The absent rules are the derivative and shift rules of the transforms, which are why one reaches for a transform at all: the map says the Laplace transform "reduces ODEs to algebraic" and nowhere says how.

## 4. Formal probe: the Laplace entries (compiled: `Bridges/Bridges/Laplace.lean`)

Mathlib at the pin has no Laplace transform (read: no declaration by that name; the map's layer-2 scoping ranks integral transforms as the largest gap). The two-sided transform is the Mellin transform after `x = e^{-t}`, so Bromwich inversion follows from Mathlib's `mellinInv_mellin_eq`. Every claim of D6-086 and D6-073 that can be stated is stated and proved ("broken: time-domain structure" is too vague to state); each row says what the statement needed that the entry does not carry.

| Entry claim | Theorem | What the statement needed beyond the entry |
|---|---|---|
| D6-086 input "exponential growth bound", output "F(s) in region of convergence" | `laplaceConvergent_of_le_exp`, `LaplaceConvergent.mono_re` | measurability; the bound's constants; the region as a function of the input (`re s > a` for growth `e^{at}`): the output's type depends on the input |
| preserved "Linearity" | `laplace_add`, `laplace_sub`, `laplace_const_smul` | both transforms converging at `s`; it is a property of the operator, not an invariant of `f` |
| preserved "convolution->multiplication" | `laplace_conv`, `bilaplace_conv`, `conv_eq_integral_Ioo` | which convolution (one-sided, `∫_0^t`, the line convolution of functions vanishing on `t ≤ 0`); absolute convergence of both |
| preserved "initial/final value theorems" | `tendsto_mul_laplace_atTop`, `tendsto_mul_laplace_nhdsGT_zero` | these are theorems relating limits (`t → 0⁺` with `s → ∞`, `t → ∞` with `s → 0⁺`), one-way, needing the limit of `f` to exist and a bound; not invariants |
| description "Reduces ODEs to algebraic" | `laplace_deriv` | the rule itself, `L(f') = s L(f) - f(0)`, with differentiability on `(0, ∞)`, right-continuity at 0 and `e^{-st} f(t) → 0`; no field states it |
| broken "pointwise values" | `bromwich_laplace_of_pos`, `bromwich_laplace_of_neg` | imprecise: inversion recovers `f` at points of continuity; what is lost is the values at jumps and everything on `t < 0`, where the inverse returns 0 |
| D6-073 preserved "Exact inversion" | the same two, and `bromwich_bilaplace` | the line `re s = σ` inside the region; integrability of `F` along it (which fails for any `f` with a jump at 0, since then `F(s) ~ f(0⁺)/s`); continuity of `f` at `t` |
| D6-073 input "Laplace transform F(s)" | | the inverse takes a pair, `F` and `σ`: an input the field omits |

Each statement carries a non-degeneracy instance in the file: the convergence theorem on a constant, convolution on `e^{-t}` giving `L(t e^{-t}) = 1/(s+1)^2`, the derivative rule on `e^{-t}`, both value theorems on a constant, and inversion on `e^{-t} - e^{-2t}`, whose transform `1/((s+1)(s+2))` is integrable along `re s = 0`, so the Bromwich integral returns `f` for `t > 0` and 0 for `t < 0`. One instance is a counterexample to the entry's own wording: for `f(t) = e^{it}`, `s F(s) → 0` as `s → 0⁺` (`tendsto_mul_laplace_cexp_mul_I`) while `f` has no limit (`not_tendsto_cexp_mul_I`). The final value theorem has no converse, so "preserved: final value theorem" read as a two-way correspondence of limits is false.

Status: 35 theorems, no `sorry`, each depending only on `propext`, `Classical.choice` and `Quot.sound` (`#print axioms`). The closure of all 35 was exported with `leanexport` (327 MB) and replayed by `lake check --from-export --paranoid`; the result is in section 8. The Mathlib oleans come from the cache, so by the layer-2 scoping (its pipeline, step 2) Mathlib's definitions are an assumption until a source build is compared, and these theorems rest on it.

Score for the probe: of 8 claims, 8 needed a hypothesis or a precision the entry lacks. None of the 4 preserved items is an invariant of the object: one is a property of the operator (linearity), one an intertwining (convolution to product), one a pair of one-way theorems (initial and final value), one a property of the operator and its inverse (exact inversion). One rule the description promises is absent, one broken item is imprecise, and one input is incomplete.

## 5. What the intake drops, and data defects

**The relation layer is read and discarded (read).** Every landed entry carries `ISO / DEP / CS`: an isomorphism cluster id, departure metadata (what this domain's version adds or loses against its partners), and a clone status (Unlinked, Abstract Pattern, Confirmed Clone). 513 of the 1,954 landed entries have content there: 485 departure notes, 62 references to 29 clusters. Domain 1 ends with an isomorphism cluster index that types each relation ("abstraction hierarchy: graph operations abstract to matroid operations", "restricted isomorphism: planar graphic matroids only", "identical operation, different names") and says where each parallel departs. `scripts/mathmap.mjs` parses the field into `iso` and uses it only to resolve clone pointers; `map.json` carries it for 0 entries, so neither the MCP server nor `compose.mjs` sees it. This is the map's richest store of earned cross-domain parallels, with their departures, and it is the cheapest thing on this list to recover.

**Thirteen D8 rows describe another entry (read: `d8-misaligned.json`).** A name-against-content check (`misalign.mjs`) gave 15 leads in D8; 13 are misaligned, none flagged, all landed, unaudited and anchorable, none used by a clone, composite, link or correction. Most are a shift by one within an alphabetical run: D8-078 "Geometric hashing" carries the QZ decomposition of D8-077, D8-079 "Graph minor" carries geometric hashing, D8-082 "Haar transform" carries Groebner bases, D8-122 "Line graph" carries leverage-score sampling, D8-220 "Turing (Cook) reduction" carries the Tucker decomposition. With the 7 already flagged, 20 of D8's 76 landed rows are misaligned (26%). The sample in section 2 drew one of them blind (D8-220). Outside D8 the check's leads are mostly proper-noun names (Cholesky, Tseitin) and no misalignment was found in the D5 and D6 leads read; D5-094 ("Mixed-volume inequality" described as a Gaussian-process bound) is the one doubtful row.

**Same operation, divergent text (measured).** 94 groups of homes share a normalized name; 82 of them say different things (D1-001 and D8-217, the transpose graph, preserve different invariants). `mapfill/facets.js`, which would let one entry live in several domains, is empty. A reader querying by name gets several answers at different tiers with no link saying they are one operation.

## 6. Expressivity probe (generation)

Kinds of mathematical content tried against the schema, with how each lands today and what is lost. The examples are standard mathematics (recalled); the table is a judgment.

| Shape | Example | Lands today as | Lost |
|---|---|---|---|
| Transform with a dependent region | Laplace (D6-086), Z-transform (D8-234) | "F(s) in region of convergence" | the region as a function of the input; the inverse's extra parameter |
| Dictionary of intertwinings | Fourier: convolution to product, derivative to multiplication, translation to modulation | one or two pairs inside preserved | the rules that make the transform useful, and with them the routes |
| Adjoint pair | induction and restriction (D2-127, "right adjoint to restriction", in prose) | two entries and a sentence | the pairing, and the rule that right adjoints preserve limits, which yields claims for every pair |
| Duality with variance | Galois correspondence (D7-155, "reversed"), Gelfand (D6-054) | a Correspondence, prose | which way each side's order goes; the dictionary |
| Quantitative guarantee | Johnson-Lindenstrauss (D8-106), Gaussian sketch (D8-075) | prose | parameters, their dependence, success probability |
| Non-unique or choice-dependent output | group extension (D7-161), Stinespring (D5-134), Hahn-Banach | a Transformer, which reads as a function | uniqueness up to isomorphism, the need for choice |
| Obstruction | no retraction of the disk onto its boundary; Abel-Ruffini | nothing: entries are operations | walls that block routes, the negative knowledge a generator needs most |
| Universal construction | tensor product (D2-103) | preserved restates the definition | the universal property as the defining claim |
| Stochastic operation | random walk, Metropolis-Hastings (D5-093) | text | output is a distribution; composition is Chapman-Kolmogorov |
| Family with a limit | contraction of Lie algebras (DEFORM-001), fractional Fourier | tag `parameterized` | the parameter, the limit, what is lost at it |
| Conjecture or conditional result | Unique Games; hardness under it | a status field that is the same everywhere | whether the mathematics itself is proved, conjectured or conditional |
| Algorithm for an operation | FFT (D6-040, "same as DFT, implementation") | a separate entry | "implements"; complexity belongs to the algorithm, not the operation |
| Composite | inverse scattering (D6-075, three steps) | one entry | the chain, which `compose.mjs` could check |

## 7. Proposals (generation)

Ranked by what each unlocks for generation and for LLM use against its cost. They are proposals for Math_Map, where the operator rules; each keeps the map's rule that a claim carries its own evidence level.

1. **Carry `ISO / DEP / CS` into `map.json` and the MCP server.** Landed content, already parsed, evidence unchecked like any landed field. Parse Domain 1's cluster index into typed relations with their departures. Cost: small. Unlocks the relation layer below without authoring anything.
2. **Flag the 13 D8 rows, and run a name-against-content lead check in the gate.** The check lists leads for review and never flags on its own. Cost: small.
3. **An intertwining slot.** Per entry, a list of `{ from, to, direction, conditions, evidence }`: convolution to product under absolute convergence; derivative to `s F(s) - f(0)`; limits at infinity to limits at `0⁺`, one-way. Seed it from the 244 homes with intertwining phrases and the 17 in preserved, then the transforms, which the layer-2 scoping ranked first by centrality. This is the content route finding and generation run on; GEN-001's deepest result (variational integrators) came from two routes disagreeing on an invariant, which is a question about intertwinings.
4. **Typed relations between entries.** `inverse-of`, `adjoint-of` (with side), `dual-of`, `special-case-of`, `implements`, `discretizes`, `limit-of` (with parameter), `composite-of`, `same-as`, each with a departure note and evidence. Seed from proposal 1, the 158 prose relations, the 8 inverse pairs and the 94 same-name groups (`same-as` with one canonical home; `facets.js` then does the rest). A generator walks these edges; an LLM answers "what is this the discrete version of" from them instead of from memory.
5. **Claims, not labels.** Each item of preserved and broken becomes a claim with a kind (invariant, operator property, theorem, created, approximate), a direction (equal, implies, equivalent), its own conditions and quantities, and its own evidence. Today conditions are per entry, on 10 entries; the Laplace probe needed different hypotheses for every claim.
6. **What the entry is, and its shape.** A nature beside `kind` (operation, theorem, class, relation, existence, obstruction, conjecture, algorithm, composite) and shape flags (arity, parameters, partial, multi-valued, stochastic, dependent output, needs choice). A quarter of the sample is not an operation.
7. **The status of the mathematics, apart from the map's evidence.** Proved, folklore, conjectured, conditional on a named claim, refuted, independent. The landed status field carries one value for all 1,954 entries and can be derived instead.
8. **Uses.** Problem classes an entry solves ("linear constant-coefficient ODE initial value problems"), with an MCP query from a problem to entries and chains. Retrieval for LLMs runs on this, and today it can only match words.
9. **MCP:** `related(id, relation)`, `intertwinings(id)`, `routes(problem)`. Every proposal above is invisible to a model until the server exposes it.

**What not to add:** more free text. The landed map's text is the layer a language model already supplies: its corpus index names a Gemini consistency pass over the mapper reports (read), and whether the mapper reports were themselves model output is not stated (unknown). What the map can give a model that the model cannot give itself is structure with evidence: hypotheses, directions, relations with departures, flags, receipts, formal links and obstructions (inferred). Intake effort spent there compounds; effort spent on longer descriptions mostly repeats what a model would write anyway.

**A sketch, D6-086 under proposals 3 to 8** (generation; theorem names from section 4):

    nature: operation; shape: partial, dependent output (re s > a for growth e^{at})
    claims:
      converges absolutely on re s > a when |f(t)| <= C e^{at}, f measurable    formal: laplaceConvergent_of_le_exp
      operator property: linear, where both transforms converge                 formal: laplace_add
    intertwines:
      one-sided convolution -> product, absolute convergence of both            formal: laplace_conv
      d/dt -> s F(s) - f(0), f differentiable on (0, inf), e^{-st} f(t) -> 0    formal: laplace_deriv
      limit at infinity -> limit of s F(s) at 0+, one-way; converse fails (e^{it})   formal: tendsto_mul_laplace_nhdsGT_zero
    relations: inverse-of D6-073; restriction-of D2-028; discrete analogue D2-039; Mellin D6-100 by x = e^{-t}
    uses: linear constant-coefficient ODE initial value problems; convolution equations on [0, inf)

## 8. The Laplace library and its standing

`Bridges/` is a Lake workspace of its own requiring Mathlib at the map's pin, so Mathlib's closure (with `Lean.Syntax`, `omega` and GMP-backed `Nat.gcd`) stays out of the root workspace, where `tests/KernelExposure.lean` keeps the kernel proofs free of them. This is the first library target of layer 2, in the shape the layer-2 scoping recommended ("a library target of its own"), held in a separate workspace so the root's build, checks and CI are unchanged. Its manifest pins every package at the revisions the scoping's pin check lists (batteries `950339c`, aesop `a92ed98`, Qq `37b0ba0`, plausible `b7fb2b8`, ProofWidgets `87dfe77`, importGraph `103cd9a`, LeanSearchClient `c35806f`, Cli `843844f`).

Six-kernel replay of the exported closure (`reports/intake/kernel-check.txt`): the Lean paranoid kernel, lean4lean (48,815 declarations), nanoda, con-leche and con-ron (48,814 each, `Lean.Syntax` modelled in-process) and the Lean default kernel all accept; axioms `propext`, `Quot.sound`, `Classical.choice`; 4 minutes 31 seconds. In CONTRACT.md's ledger these theorems are not yet "proved": that status asks for the gold standard, hand-written challenges compared against the library by `lake comparator`, which `Bridges/` does not have yet. They also rest on the cache oleans until the source build of step 2 is compared.

Owed, in the order the layer-2 scoping set: a source build of Mathlib compared against the cache (step 2), the environment census (step 3), challenge files for the gold standard on these theorems, wiring `Bridges/` into `scripts/ci-local.mjs`, and a ruling on how a theorem proved here becomes a formal link in the map (Math_Map's `formal.js` links Mathlib only and its `lean.js` its own project; proposed links for D6-086, D6-073, D2-028 and D2-029 are in the draft note `reports/intake/to-math-map.md`).

## 9. The gold standard (added after the first push of this report)

Section 8 said the Laplace theorems were short of the ledger's "proved" for want of the gold standard. It now runs. `Bridges/challenges/` restates the definitions in full and the 23 theorems this report cites with `sorry` proofs (reviewed line by line against the entries' claims; the other 12 theorems of the file are helpers used inside proofs). `scripts/bridges-gold.sh` builds that package from a copy of the directory alone, exports it, and runs `lake comparator --challenge-from-export --paranoid` against Bridges: accepted, all six kernels (325 s). Two negative controls are rejected through the same path: `laplace_cexp_neg_mul` without its region hypothesis ("statement do not match") and `laplace` redefined with the kernel `e^{st}` ("Const does not match"). Log: `reports/intake/bridges-gold.txt`. So the 23 are proved in CONTRACT.md's sense, over the cache oleans: the challenge and the solution share Mathlib's packages, which is the olean-provenance assumption of the scoping's step 2 and the one thing this check does not settle. Still owed: step 2 itself, the census, and a CI step for `scripts/bridges-gold.sh`, which needs Mathlib's cache (about 7 GB) on the runner.

## Limits

- One grader for the sample and the routes, and the grader is a model of the kind that may have shaped the landed text. A blind second reading by a different grader would bound the error, as the map's own second reading did for its Mathlib grades (71% agreement).
- The route list was chosen by the same reader and leans toward textbook routes, which favours the map; routes from research practice would likely score lower.
- The regex counts in section 1 are recall-oriented leads; only the sample and the D8 rows were read.
- The formal probe covers two entries of one family. Transforms are where the map is densest, so the result likely generalizes there, and less to D1 or D3 entries whose claims are already crisp (Tseitin, the complement graph).
