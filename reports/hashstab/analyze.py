# Role: compare two statement-hash tables (StmtHash.lean output) for the hash-stability test.
# Contract: python3 analyze.py OLD.tsv NEW.tsv OUTDIR. Prints the population counts and writes OUTDIR/roots.txt
#   (changed declarations whose own text changed, ranked by how many changed Mathlib theorems they reach) and
#   OUTDIR/summary.json.
import sys, json, re, collections
INTERNAL = re.compile(r'^(_.*|proof_\d+|match_\d+|eq_\d+|eq_def|brecOn|below|ibelow|binductionOn|casesOn|noConfusion|noConfusionType|recOn|rec|sizeOf_spec|injEq|inj|mk\.injEq|ctorIdx|toCtorIdx|ofNat_toCtorIdx|elim|ext_iff|.*_aux.*|.*_def_\d+)$')
def load(p):
    T = {}
    for line in open(p, encoding='utf8'):
        f = line.rstrip('\n').split('\t')
        if len(f) < 5: continue
        T[f[0]] = dict(kind=f[1], mod=f[2], deep=f[3], shallow=f[4], uses=f[5].split() if len(f) > 5 and f[5] else [])
    return T
A, B, out = load(sys.argv[1]), load(sys.argv[2]), sys.argv[3]
def public_thm(n, r):
    if r['kind'] != 'thm' or not r['mod'].startswith('Mathlib.'): return False
    comps = n.split('.')
    return not any(INTERNAL.match(c) for c in comps) and '_private' not in n and '«' not in n
popA = {n for n, r in A.items() if public_thm(n, r)}
both = [n for n in popA if n in B and B[n]['kind'] == 'thm']
gone = len(popA) - len(both)
stable = [n for n in both if A[n]['deep'] == B[n]['deep']]
cascade = [n for n in both if A[n]['deep'] != B[n]['deep'] and A[n]['shallow'] == B[n]['shallow']]
local_ = [n for n in both if A[n]['shallow'] != B[n]['shallow']]
# Changed declarations of any kind, present in both; a root is one whose own text changed.
changed = {n for n in A if n in B and A[n]['deep'] != B[n]['deep']}
roots = {n for n in changed if A[n]['shallow'] != B[n]['shallow']}
# For each changed theorem in the cascade population, the roots in its dependency closure (in NEW).
memo = {}
def rootclosure(n, depth=0):
    if n in memo: return memo[n]
    memo[n] = set()
    if n not in B or n not in changed: return memo[n]
    s = {n} if n in roots else set()
    for u in B[n]['uses']:
        if u in changed and u != n: s |= rootclosure(u, depth + 1)
    memo[n] = s
    return s
import sys as _s; _s.setrecursionlimit(1000000)
reach = collections.Counter()
for n in cascade: 
    for r in rootclosure(n): reach[r] += 1
summary = dict(theorems_old=len(popA), present_in_both=len(both), gone=gone, stable=len(stable), cascade=len(cascade), local=len(local_),
    changed_decls=len(changed), roots=len(roots), roots_reaching_cascade=len(reach),
    roots_by_kind=collections.Counter(B[r]['kind'] for r in roots), roots_by_toplevel=collections.Counter(B[r]['mod'].split('.')[0] for r in roots))
json.dump(summary, open(f'{out}/summary.json', 'w'), indent=1, default=dict)
with open(f'{out}/roots.txt', 'w') as f:
    for r, c in reach.most_common(): f.write(f"{c}\t{r}\t{B[r]['kind']}\t{B[r]['mod']}\n")
with open(f'{out}/samples.txt', 'w') as f:
    import random; random.seed(1)
    for name, xs in (('stable', stable), ('cascade', cascade), ('local', local_)):
        for n in random.sample(xs, min(15, len(xs))): f.write(f"{name}\t{n}\n")
print(json.dumps(summary, indent=1, default=dict))
