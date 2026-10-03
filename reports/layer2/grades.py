# Hand grades for layer-2 scoping, and the coverage summary built from them.
# Grade levels, per library: full (the library states the entry's main claim), partial (it defines the
# operation and states some of the claims), defs (it defines the objects or the operation, no claims),
# none. Graded by searching the pinned sources (grep of declaration names and module titles), not by
# reading every proof; a grade is a judgment like the map's own match grades. "maplean" marks entries
# whose claims the map's own lean/ project proves (not an external library).
# Usage: python3 reports/layer2/grades.py /path/to/math_map  -> writes reports/layer2/coverage.json
import json, sys, os, math, collections as C

HERE = os.path.dirname(os.path.abspath(__file__))
MAP = sys.argv[1] if len(sys.argv) > 1 else "/home/user/a-viable-fork/math_map"

# Uniform random sample of 60 of the 1636 non-clone entries (seed 20261003, sample.json).
SAMPLE = {
 "D1-011": ("none", "", "no simplex graph; cliques only"),
 "D1-038": ("none", "", "no book embeddings"),
 "D1-060": ("partial", "", "Matroid.IsMinor; no forbidden-minor characterizations"),
 "D1-067": ("none", "", "Hall's theorem only; no transversal matroids"),
 "D1-077": ("none", "", "Young tableaux, no evacuation"),
 "D1-083": ("none", "", "no Schur functions or Kostka numbers"),
 "D1-108": ("partial", "", "Isometry, IsometryEquiv, Mazur-Ulam"),
 "D1-120": ("partial", "", "SimpleGraph.incMatrix; designs and hypergraphs absent"),
 "D2-084": ("full", "", "Algebra.TensorProduct"),
 "D2-129": ("partial", "", "inflation in group cohomology (H1 inflation is mono)"),
 "D2-165": ("full", "", "OreLocalization"),
 "D2-167": ("full", "", "Subgroup.normalizer"),
 "D2-171": ("none", "", "no dual curves"),
 "D3-004": ("none", "CSLib:defs", "CSLib defines locally nameless lambda terms; eta not found"),
 "D3-005": ("none", "CSLib:partial", "CSLib: strong normalization of STLC (Stlc/StrongNorm.lean)"),
 "D3-087": ("none", "", "no Weihrauch reducibility in any candidate"),
 "D3-100": ("none", "", "no Baire-class reductions"),
 "D3-171": ("none", "", "no discrete cosine transform"),
 "D4-020": ("none", "", "no knot theory"),
 "D4-033": ("none", "", "no Bockstein homomorphism"),
 "D4-078": ("none", "", "no knot theory"),
 "D4-171": ("full", "", "T2Space"),
 "D4-176": ("none", "", "Hodge star only (map wishlist row)"),
 "D4-193": ("full", "", "InnerProductSpace"),
 "D4-202": ("full", "", "IsometryEquiv"),
 "D4-210": ("none", "", "Mat_ notes Krull-Schmidt is not proved"),
 "D4-251": ("none", "", "no intersection theory"),
 "D4-259": ("none", "", "no persistence modules"),
 "D4-282": ("none", "", "no parallel transport"),
 "D4-295": ("none", "", "no persistence"),
 "D4-299": ("none", "", "no Poincare duality for manifolds"),
 "D4-343": ("full", "", "transvections; volume_preserving_transvectionStruct"),
 "D4-384": ("none", "", "no contact or symplectic manifolds"),
 "D4-410": ("none", "", "no universal coefficient theorem"),
 "D6-026": ("full", "", "change of variables with |det fderiv|"),
 "D6-040": ("none", "", "ZMod.dft exists; no FFT factorization or cost"),
 "D6-077": ("none", "brownian-motion:partial", "stochastic integral in progress, sorries; toolchain v4.33"),
 "D6-107": ("none", "", "no number-theoretic transform"),
 "D6-121": ("none", "", "no ridgelets"),
 "D6-148": ("defs", "", "Matrix.IsHadamard; no Walsh-Hadamard transform"),
 "D6-154": ("none", "", "no fractional integrals"),
 "D7-004": ("full", "", "Adjunction; adjoint functor theorems"),
 "D7-022": ("full", "", "CategoryTheory.Idempotents.Karoubi"),
 "D7-097": ("partial", "", "first isomorphism theorems per structure; no universal algebra"),
 "D7-156": ("full", "", "Sylow theorems"),
 "D7-196": ("full", "", "upperClosure"),
 "D7-217": ("partial", "", "HomologicalComplex.d, cycles, boundaries"),
 "D7-218": ("partial", "", "as D7-217; de Rham differential not linked"),
 "D7-246": ("defs", "", "Ext and group cohomology; no Hochschild cohomology"),
 "D7-268": ("none", "", "no Connes spectral sequence"),
 "D7-308": ("none", "", "first-order model theory only; no models in toposes"),
 "D7-330": ("full", "", "CategoryTheory.Localization"),
 "D7-341": ("defs", "", "bicategory coherence for free bicategories; no strictification"),
 "D7-362": ("none", "", "no PROPs"),
 "D7-382": ("partial", "", "ContinuousLinearMap.adjoint is involutive; no dagger categories"),
 "D8-102": ("none", "", "no Z-transform"),
 "D8-149": ("none", "", "no persistence modules"),
 "D8-151": ("none", "", "no perturbative gadgets"),
 "D8-154": ("none", "", "no point-plane duality"),
 "D8-216": ("full", "", "AffineEquiv.constVAdd, isometry"),
}

# The 59 most central homes (score >= 4 in central.json): clone in-degree + references from other
# entries + 3 each for composite use, audit chain/use, and wishlist rows, + 1 for a bridge tag.
CENTRAL = {
 "D6-022": ("full", "", "Real.fourierIntegral, inversion, Plancherel, Convolution.lean"),
 "D2-117": ("none", "", "no blow-ups (map wishlist row 1)"),
 "D2-118": ("none", "", "no blow-downs, intersection numbers or Castelnuovo"),
 "D4-048": ("none", "", "Cech nerve of an arrow only; no nerve theorem"),
 "D4-086": ("partial", "", "CovariantDerivative; curvature absent"),
 "D4-176": ("none", "", "no Hodge decomposition"),
 "D6-024": ("none", "", "no wavelets"),
 "D6-035": ("none", "", "no wavelets"),
 "D7-288": ("partial", "maplean", "Grothendieck case in Mathlib; elementary topos case in map lean/"),
 "D4-075": ("defs", "maplean", ""),
 "D5-037": ("none", "maplean", "Doob h-transform proved in map lean/ only"),
 "D6-041": ("none", "", "no wavelets"),
 "D6-044": ("none", "", ""), "D6-046": ("none", "", ""), "D6-048": ("none", "", ""),
 "D6-053": ("none", "", ""), "D6-062": ("none", "", ""), "D6-063": ("none", "", ""),
 "D6-067": ("none", "Carleson:partial", "Carleson: Hilbert kernel, strong type bounds"),
 "D6-073": ("none", "", "no Laplace transform"),
 "D6-074": ("full", "", "mellin_inversion"),
 "D6-078": ("none", "", ""), "D6-085": ("none", "", ""),
 "D6-086": ("none", "", "no Laplace transform"),
 "D6-093": ("none", "", ""), "D6-132": ("none", "", ""),
 "D7-068": ("full", "", "already linked by the map"),
 "D7-284": ("partial", "maplean", "adjoint triples in Mathlib; levels in map lean/"),
 "D2-X01": ("none", "", "no blow-ups"),
 "D7-X01": ("none", "maplean", "Aufhebung proved in map lean/ only"),
 "D6-X01": ("none", "", "no Littlewood-Paley in Mathlib or Carleson"),
 "D6-X02": ("none", "", "no C0-semigroups"),
 "D7-X02": ("partial", "maplean", "sheafification is left exact"),
 "D1-040": ("none", "", "no chordal graphs"),
 "D4-264": ("full", "", "nerveFunctor (linked)"),
 "D6-033": ("none", "", ""), "D6-034": ("none", "", ""), "D6-042": ("none", "", ""),
 "D6-045": ("none", "", ""),
 "D6-060": ("defs", "", "Matrix.IsHadamard"),
 "D6-065": ("defs", "", "Polynomial.hermite; no transform"),
 "D6-102": ("none", "", ""), "D6-107": ("none", "", ""),
 "D2-056": ("defs", "", "gramSchmidt; no QR or complete orthogonal decomposition"),
 "D4-324": ("none", "", "no knot theory"),
 "D6-002": ("none", "", ""), "D6-040": ("none", "", "ZMod.dft only"),
 "D6-076": ("none", "", ""), "D6-087": ("none", "", ""),
 "D6-088": ("defs", "", "StieltjesFunction measures; no transform"),
 "D6-100": ("full", "", "mellin, MellinInversion.lean"),
 "D6-104": ("none", "", ""), "D6-116": ("none", "", "no Radon transform"),
 "D6-131": ("none", "", ""), "D6-135": ("none", "", "no spherical harmonics"),
 "D6-139": ("defs", "", "StieltjesFunction; no Stieltjes transform"),
 "D6-153": ("none", "", ""), "D6-157": ("none", "", ""),
 "D4-X01": ("defs", "", "Geometry.SimplicialComplex faces; no face poset"),
}

def wilson(k, n, z=1.96):
    if n == 0: return (0, 0)
    p = k / n; d = 1 + z*z/n; c = p + z*z/(2*n); h = z*math.sqrt(p*(1-p)/n + z*z/(4*n*n))
    return (round((c-h)/d, 3), round((c+h)/d, 3))

def summary(G):
    n = len(G); c = C.Counter(g[0] for g in G.values())
    anyfull = sum(1 for g in G.values() if g[0] in ("full", "partial") or ":full" in g[1] or ":partial" in g[1])
    out = {"n": n, "mathlib": dict(c)}
    for k in ("full", "partial", "defs", "none"):
        out["mathlib_" + k + "_ci95"] = wilson(c[k], n)
    out["claims_any_library"] = anyfull
    out["claims_any_library_ci95"] = wilson(anyfull, n)
    out["other_libraries"] = {i: g[1] for i, g in G.items() if g[1]}
    return out

m = json.load(open(os.path.join(MAP, "map.json")))
E = m["entries"]; H = [e for e in E if not e["origin"].startswith("clone")]
central = json.load(open(os.path.join(HERE, "central.json")))
matches = json.load(open(os.path.join(HERE, "matches.json")))
scan = json.load(open(os.path.join(HERE, "grep-scan.json")))
cov = {
 "map": {"commit": m["builtFrom"]["commit"], "entries": len(E), "homes": len(H),
         "homesByDomain": dict(sorted(C.Counter(e["domain"] for e in H).items())),
         "mathlibLinkedEntries": sum(1 for e in E if e.get("formal")),
         "mathlibLinks": m["counts"]["formal"]["links"], "mathlibPin": m["counts"]["formal"]["mathlibCommit"],
         "leanEntries": m["counts"]["lean"]["entries"], "leanClaims": m["counts"]["lean"]["claims"],
         "fieldEvidence": m["counts"]["fieldEvidence"]},
 "nameMatches": {k: {"modules": v["modules"], "entries": len(v["hits"])} for k, v in matches.items()},
 "sample": {"seed": 20261003, "grades": {k: list(v) for k, v in SAMPLE.items()}, "summary": summary(SAMPLE)},
 "central": {"rule": "score >= 4 in central.json", "grades": {k: list(v) for k, v in CENTRAL.items()},
             "summary": summary(CENTRAL),
             "uncovered": [c["id"] for c in central if c["id"] in CENTRAL and CENTRAL[c["id"]][0] in ("none", "defs")
                           and not any(t in CENTRAL[c["id"]][1] for t in (":full", ":partial"))]},
 "grepScan": {k: {"files": v["files"], "lines": v["lines"], "toolchain": v["toolchain"],
                  "counts": {kk: vv for kk, vv in v["counts"].items() if vv}} for k, v in scan.items()},
}
json.dump(cov, open(os.path.join(HERE, "coverage.json"), "w"), indent=1)
print(json.dumps({"sample": cov["sample"]["summary"], "central": {k: v for k, v in cov["central"]["summary"].items() if k != "other_libraries"}, "uncovered_central": len(cov["central"]["uncovered"])}, indent=1))
