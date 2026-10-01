# Formalization

The Lean side of the map. This repository owns the toolchain (`lean-toolchain`); Math_Map will pin to it once repointed. The goal is to formalize as much of the map as possible on the way to its targets, including the papers the map rests on, with every layer compiled and every remaining gap carried as a named liability.

## Layers

**1. Trusted base** (`trusted-base/`, rendered to `TRUSTED-BASE.md`). Everything a Lean theorem here relies on, from the logic's consistency down to the runtime and the build pipeline. Each part has a status, the receipts behind it, and what it still assumes. A bug ledger records the kernel and runtime bugs in the two 2026 FRO postmortems and CVE-2026-72711, which checkers caught each, and the line at the pinned commit showing its fix. Everything else sits on this layer, so it comes first.

**2. Libraries** (planned). External Lean libraries held by subsumption. They are pinned and imported, then audited for trust surface, definitions and non-degeneracy, and re-checked by our pipeline.

**3. Bridges and blueprints** (planned). Decompositions of the map's results and of the papers behind them, compiled layer by layer. Closed results go in one library, which must pass the gold standard. Stated-but-owed results go in another, whose sorries are the ledger's liabilities (CONTRACT.md, Floors).

**4. Ledger** (planned). The claim statuses of CONTRACT.md for every node, generated from the libraries and the receipts.

## Documents

- `CONTRACT.md`: what each status means, the crux record, statement fidelity, subsumption and sublation, accountability.
- `DISCLOSURE.md`: tools and computational resources.
- `TRUSTED-BASE.md`: generated; do not edit.
- `reports/`: dated reports, starting with the pipeline smoke test.

## Scripts

| Script | Does |
|---|---|
| `scripts/land-source.py spec.json` | fetches a PDF, HTML page or text file, hashes it, writes an excerpt around each quote, emits a receipt spec |
| `scripts/receipt.mjs spec.json` | appends receipts at exact offsets in landed excerpts |
| `scripts/arena-summary.py results.json id` | derives a deterministic summary of a Lean Kernel Arena round |
| `scripts/check.mjs [--check]` | verifies receipts, nodes, bugs and pins; renders `TRUSTED-BASE.md` |

Run `node scripts/check.mjs --check` before every commit.
