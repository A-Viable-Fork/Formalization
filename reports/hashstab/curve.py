# Role: how many root changes, certified by hand, would restore exact matching; and spot checks of roots.
# Contract: python3 curve.py OLD.tsv NEW.tsv OUTDIR; reads OUTDIR/roots.txt from analyze.py; writes OUTDIR/curve.json.
import sys, json, collections
sys.setrecursionlimit(1000000)
import re
INTERNAL = re.compile(r'^(_.*|proof_\d+|match_\d+|eq_\d+|eq_def|brecOn|below|ibelow|binductionOn|casesOn|noConfusion|noConfusionType|recOn|rec|sizeOf_spec|injEq|inj|mk\.injEq|ctorIdx|toCtorIdx|ofNat_toCtorIdx|elim|ext_iff|.*_aux.*|.*_def_\d+)$')
def load(p):
    T = {}
    for line in open(p, encoding='utf8'):
        f = line.rstrip('\n').split('\t')
        if len(f) < 5: continue
        T[f[0]] = dict(kind=f[1], mod=f[2], deep=f[3], shallow=f[4], uses=f[5].split() if len(f) > 5 and f[5] else [])
    return T
def public_thm(n, r):
    if r['kind'] != 'thm' or not r['mod'].startswith('Mathlib.'): return False
    return not any(INTERNAL.match(c) for c in n.split('.')) and '_private' not in n and '«' not in n
A, B, out = load(sys.argv[1]), load(sys.argv[2]), sys.argv[3]
popA = {n for n, r in A.items() if public_thm(n, r)}
both = [n for n in popA if n in B and B[n]['kind'] == 'thm']
changed = {n for n in A if n in B and A[n]['deep'] != B[n]['deep']}
roots = {n for n in changed if A[n]['shallow'] != B[n]['shallow']}
memo = {}
def rc(n):
    if n in memo: return memo[n]
    memo[n] = frozenset()
    if n not in B or n not in changed: return memo[n]
    s = {n} if n in roots else set()
    for u in B[n]['uses']:
        if u in changed and u != n: s |= rc(u)
    memo[n] = frozenset(s); return memo[n]
cascade = [n for n in both if A[n]['deep'] != B[n]['deep'] and A[n]['shallow'] == B[n]['shallow']]
local_ = [n for n in both if A[n]['shallow'] != B[n]['shallow']]
rank = [l.split('\t')[1] for l in open(f'{out}/roots.txt')]
pos = {r: i for i, r in enumerate(rank)}
# For each cascade theorem: how many top-ranked roots must be certified to cover all its roots.
need = []
for n in cascade:
    s = rc(n)
    need.append(max((pos.get(r, 10**9) for r in s), default=-1) + 1)
c = collections.Counter()
curve = {}
for k in (1, 5, 10, 50, 100, 500, 1000, 5000, len(rank)):
    curve[k] = sum(1 for x in need if x <= k)
nroots = collections.Counter(len(rc(n)) for n in cascade)
res = dict(cascade=len(cascade), restored_if_top_k_certified=curve, roots_per_cascade_theorem={k: nroots[k] for k in sorted(nroots)[:12]},
  median_roots=sorted(len(rc(n)) for n in cascade)[len(cascade)//2], unexplained=sum(1 for n in cascade if not rc(n)),
  local_sample=local_[:0])
json.dump(res, open(f'{out}/curve.json', 'w'), indent=1)
print(json.dumps(res, indent=1))
