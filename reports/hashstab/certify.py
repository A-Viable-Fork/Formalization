# Role: of the changed theorems whose roots all lie in the checked sample's top 300, how many have every root certified by transport.
import sys, re, json, collections
sys.setrecursionlimit(1000000)
exec(open(__file__.replace("certify.py", "curve.py")).read().split("A, B, out = load")[0])
A, B = load('hashA.tsv'), load('hashB.tsv')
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
R = {}
for l in open('hs/roots-check.tsv'):
    f = l.rstrip('\n').split('\t', 1)
    if len(f) == 2 and f[0]: R[f[0]] = f[1]
top = [l.strip() for l in open('hs/sample-roots.txt')][:300]
T = set(top)
cascade = [n for n in both if A[n]['deep'] != B[n]['deep'] and A[n]['shallow'] == B[n]['shallow']]
inside = [n for n in cascade if rc(n) and rc(n) <= T]
ok = [n for n in inside if all(R.get(r) == 'defeq' for r in rc(n))]
blockers = collections.Counter(r for n in inside for r in rc(n) if R.get(r) != 'defeq')
res = dict(cascade=len(cascade), roots_all_in_top300=len(inside), all_roots_certified=len(ok), top_blockers=[(r, c, R.get(r, '?')[:40]) for r, c in blockers.most_common(8)])
print(json.dumps(res, indent=1)); json.dump(res, open('hs/certify.json', 'w'), indent=1)
