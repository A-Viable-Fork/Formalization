# Contract

What a status in this repository means, and what has to be true before one is claimed. The concept-cluster definitions are the contract the machinery has to satisfy. Every script, check and ledger field answers to one of them.

## The definitions this binds to

These are the user's definitions, used here as the specification of the machinery.

**Point:** a compressed gradient. **Topology:** the shape a set of points funds. **Concept:** a topology compressed into a point. **Fixing:** the flow that funds a topology. **Definition:** the fixing of a point to see how other points float.

**Knowledge:** "The invariant left as the model is attenuated." **Truth:** "The price the substrate charges."

**Subsumption:** the funding of a topology within a topology. **Sublation:** a concept funding its next topology.

How the repository reads them:
- A Lean definition is a Definition in the user's sense. It fixes one point, and the theorems that follow show how the others float relative to it.
- Knowledge is what survives attenuation. Two attenuations are proposed here; the user has not ruled on this reading. The first is the source: a claim must survive being cut down to a quote at hashed offsets. The second is the type checker: a proof must survive being cut down to a term that independent kernels accept. A status records which attenuations a claim has survived.
- Truth is a price. A `sorry` is an unpaid price: a liability carried on the ledger with an owner and a floor, never an asset. A cited theorem is a price paid by someone else, recorded with the receipt that shows who paid it.

## Claim statuses (the ledger)

| Status | Has survived | Meaning |
|---|---|---|
| receipted | the source attenuation | quoted at hashed offsets in a landed source; not formalized |
| stated | the source attenuation, and the statement typechecks | the Lean statement exists and its proof is `sorry`; a liability |
| proved | both attenuations | the Lean proof passes the gold standard (TRUSTED-BASE.md, TB-PIPELINE) with only the three standard axioms |
| known | both, by reference | proved in a pinned external library, imported, and re-checked by our pipeline |
| verified, not digested | both, with no human digest | machine-checked, with no human-readable account of why it holds yet; the blueprint owes one |

The trusted base uses its own vocabulary (proved, redundant, receipted, assumed, open) because its question is different: whether a checker can be relied on, not whether a claim holds. Every claim status above rests on the whole trusted base. TRUSTED-BASE.md lists what that base still assumes.

## Floors

Every layer of a decomposition is compiled. A blueprint node becomes a Lean statement as soon as it is stated, with `sorry` at the layer below. Each layer that compiles certifies a floor: the statements fit together and typecheck, and the remaining debt sits exactly at the listed sorries. Going one layer deeper replaces a `sorry` with statements that carry their own sorries. The count can rise; the depth of the remaining debt falls.

Closed results and the blueprint live in separate libraries. `lake check` rejects any `sorry` (reports/2026-10-01-pipeline-smoke.md). Only the closed library is a default target, and it must pass the gold standard. The blueprint library is built and type-checked. Its sorries are enumerated by the check and rendered into the ledger as liabilities, each naming its node.

## The crux record

A proof certifies only its formal statement. A reader also needs to see how the hard part was handled. Every proved or stated theorem therefore names its hard step and one disposition:

| Disposition | Meaning |
|---|---|
| proved | the hard step is proved here |
| cited | the hard step is a theorem proved elsewhere, receipted and pinned |
| bypassed | the proof routes around the hard step; the record says how |
| pre-empted by choice of object | a choice made earlier (the object, the encoding, the generality) removes the hard step; the record names the choice |
| dissolved | the hard step was not legitimately required; the record says why the requirement was illegitimate |

A theorem whose record says only "proved" when the proof bypasses or pre-empts the hard step has a false crux record, and the check treats that as a defect, not a style issue.

## Statement fidelity

No checker reaches statement fidelity (TRUSTED-BASE.md, TB-STATEMENT). Every published statement carries:
- the informal statement it formalizes, receipted to its source;
- its definitions, each traced to a receipt or to a pinned library definition;
- a non-degeneracy check: a proof, or a receipted example, that the hypotheses are satisfiable and the conclusion is not vacuous.

## Subsumption and sublation

**Subsumption** is how this repository holds other libraries. complexitylib, formalcs/circuit-complexity, CSLib and the rest are imported by pinned revision. They are audited for pins, trust surface, definitions and non-degeneracy, and re-checked by our pipeline. Their topology is funded inside ours without being rewritten. Upstream contribution is not the route: their filters stand, and nothing here depends on passing them.

**Sublation** is what formalization does to a concept. A receipted paper's argument is compressed into a Lean statement. That statement becomes a point the next layer's topology is built on: the next decomposition, the next bridge, the next paper.

## Accountability

The author of a result here is accountable for the process: what was run, what was checked, what is assumed, and what is owed. Comprehension of the proof is not required of the author. The crux record and the blueprint make it presentable to a reader who wants it. DISCLOSURE.md records the tools and resources.

The user is not the "accountable human" in Mathlib's sense and does not act as one. Anything bound for an upstream library goes through a Lean-expert collaborator who takes on that role. Outward-facing actions, such as Zulip posts, upstream pull requests, errata to authors and Kernel Arena submissions, need the user's go-ahead each time.
