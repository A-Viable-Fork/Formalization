# Role: classifies traced kernel level calls by the code paths they take (level.cpp at 470d5ce).
"""Classify traced kernel level calls by the code paths they take (level.cpp at 470d5ce)."""
import collections, sys
def parse(s):
    s = s.strip()
    def p(i):
        if s.startswith('z', i): return ('z',), i + 1
        if s.startswith('p:', i):
            j = i + 2
            while j < len(s) and s[j] not in ',)': j += 1
            return ('p', s[i+2:j]), j
        for k in ('imax', 'max', 's'):
            if s.startswith(k + '(', i):
                a, j = p(i + len(k) + 1)
                if k == 's': return ('s', a), j + 1
                b, j = p(j + 1)
                return (k, a, b), j + 1
        raise ValueError(s[i:])
    return p(0)[0]
KIND = {'z': 0, 's': 1, 'max': 2, 'imax': 3, 'p': 4}
def off(l):
    k = 0
    while l[0] == 's': l, k = l[1], k + 1
    return l, k
def explicit(l): return off(l)[0] == ('z',)
def is_not_zero(l):
    t = l[0]
    return t == 's' or (t == 'max' and (is_not_zero(l[1]) or is_not_zero(l[2]))) or (t == 'imax' and is_not_zero(l[2]))
def norm_lt(a, b):
    if a == b: return False
    (x, i), (y, j) = off(a), off(b)
    if x != y:
        if KIND[x[0]] != KIND[y[0]]: return KIND[x[0]] < KIND[y[0]]
        if x[0] == 'p': return x[1] < y[1]
        if x[1] != y[1]: return norm_lt(x[1], y[1])
        return norm_lt(x[2], y[2])
    return i < j
def mk_succ(l, k):
    for _ in range(k): l = ('s', l)
    return l
def mk_max(a, b):
    if explicit(a) and explicit(b): return a if off(a)[1] >= off(b)[1] else b
    if a == b: return a
    if a == ('z',): return b
    if b == ('z',): return a
    if b[0] == 'max' and (b[1] == a or b[2] == a): return b
    if a[0] == 'max' and (a[1] == b or a[2] == b): return a
    (x, i), (y, j) = off(a), off(b)
    if x == y: return a if i > j else b
    return ('max', a, b)
def mk_imax(a, b):
    if is_not_zero(b): return mk_max(a, b)
    if b == ('z',): return b
    if a == ('z',) or a == ('s', ('z',)): return b
    if a == b: return a
    return ('imax', a, b)
def push_max(l, r):
    if l[0] == 'max': push_max(l[1], r); push_max(l[2], r)
    else: r.append(l)
import functools
STATS = collections.Counter()
def normalize(l):
    r, k = off(l)
    if r[0] in ('z', 'p'): STATS['n:leaf'] += 1; return l
    if r[0] == 'imax':
        STATS['n:imax'] += 1
        res = mk_imax(normalize(r[1]), normalize(r[2]))
        if res[0] == 'max': STATS['n:imax->max (unsorted result)'] += 1
        return mk_succ(res, k)
    STATS['n:max'] += 1
    todo, args = [], []
    push_max(r, todo)
    for a in todo: push_max(normalize(a), args)
    srt = sorted(args, key=functools.cmp_to_key(lambda a, b: -1 if norm_lt(a, b) else (1 if norm_lt(b, a) else 0)))
    if srt != args: STATS['n:max sort reordered'] += 1
    nexp = sum(1 for a in srt if explicit(a))
    if nexp >= 2: STATS['n:max >=2 explicit (relies on ascending order)'] += 1
    args = srt
    i = 0
    if explicit(args[0]):
        while i + 1 < len(args) and explicit(args[i + 1]): i += 1
        kk = off(args[i])[1]
        j = i + 1
        while j < len(args) and off(args[j])[1] < kk: j += 1
        if j < len(args): i += 1; STATS['n:max explicit subsumed and dropped'] += 1
    r2 = [args[i]]; prev = off(args[i])
    for a in args[i+1:]:
        cur = off(a)
        if prev[0] == cur[0]:
            STATS['n:max same-base merge'] += 1
            if prev[1] < cur[1]: prev = cur; r2[-1] = a
        else: prev = cur; r2.append(a)
    r2 = [mk_succ(a, k) for a in r2]
    res = r2[-1]
    for a in reversed(r2[:-1]): res = mk_max(a, res)
    return res
def is_geq_core(a, b, depth):
    if a == b or b == ('z',): return 'trivial', True
    if b[0] == 'max': return 'rhs max', is_geq(a, b[1], depth) and is_geq(a, b[2], depth)
    if a[0] == 'max' and (is_geq(a[1], b, depth) or is_geq(a[2], b, depth)): return 'lhs max', True
    if b[0] == 'imax': return 'rhs imax', is_geq(a, b[1], depth) and is_geq(a, b[2], depth)
    if a[0] == 'imax': return 'lhs imax', is_geq(a[2], b, depth)
    (x, i), (y, j) = off(a), off(b)
    if x == y or y == ('z',): return 'offset', i >= j
    if i == j and i > 0: return 'strip succ', is_geq(x, y, depth)
    return 'fail', False
def is_geq(a, b, depth=1):
    path, res = is_geq_core(normalize(a), normalize(b), depth + 1)
    STATS['geq path:' + path + (' (top)' if depth == 1 else ' (nested)')] += 1
    return res
calls = collections.Counter()
distinct = collections.defaultdict(set)
for line in open(sys.argv[1]):
    f = line.rstrip('\n').split('\t')
    calls[f[0]] += 1
    distinct[f[0]].add(tuple(f[1:]))
print('calls:', dict(calls))
print('distinct argument tuples:', {k: len(v) for k, v in distinct.items()})
for a, b in distinct['is_geq']:
    r = is_geq(parse(a), parse(b))
    STATS['geq result ' + str(r)] += 1
for a, b in distinct['is_equivalent']:
    la, lb = parse(a), parse(b)
    if la == lb: STATS['equiv short-circuit (structurally equal)'] += 1
    else:
        eq = normalize(la) == normalize(lb)
        STATS['equiv via normalize: ' + str(eq)] += 1
for k in sorted(STATS): print(f'{STATS[k]:7d}  {k}')
