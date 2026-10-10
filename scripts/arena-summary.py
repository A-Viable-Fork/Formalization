# Role: derives a deterministic plain-text summary of a Lean Kernel Arena results.json and lands it as a source.
"""Derive a plain-text summary of a Lean Kernel Arena results.json and land it as a source.

Usage: python3 scripts/arena-summary.py <results.json> <source_id>
Writes trusted-base/sources/<source_id>/summary.txt and meta.json. The original is not committed;
meta.json records its URL and sha256, the arena git revision and timestamp, and the method. The
summary is deterministic in the original's bytes, so anyone holding the same results.json can
regenerate it and compare hashes. Receipts quote lines of the summary (scripts/receipt.mjs).
"""
import collections, hashlib, json, os, sys

ROOT = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..')
URL = 'https://arena.lean-lang.org/results.json'

def main():
    src, sid = sys.argv[1], sys.argv[2]
    b = open(src, 'rb').read()
    d = json.loads(b)
    m = d['meta']
    tests = {t['name']: t for t in d['tests']}
    L = [f"Lean Kernel Arena results, revision {m['git_revision']}, generated {m['timestamp']}.",
         f"Tests: {len(d['tests'])} ({', '.join(f'{k} {v}' for k, v in sorted(collections.Counter(t['outcome'] for t in d['tests']).items()))}).",
         f"Lean versions the tests were exported with: {', '.join(sorted(set(t['lean_version'] for t in d['tests'])))}.",
         '', 'Per checker: invalid tests rejected / wrongly accepted; valid tests accepted / wrongly rejected; declined, timeouts or errors.']
    per = collections.defaultdict(collections.Counter)
    for r in d['results']:
        o = tests[r['test']]['outcome']
        if r['status'] in ('declined', 'timeout', 'error'): k = 'declined'
        elif o == 'either': k = 'either'
        elif o == 'reject': k = 'bad-ok' if r['status'] == 'rejected' else 'bad-WRONG'
        else: k = 'good-ok' if r['status'] == 'accepted' else 'good-WRONG'
        per[r['checker']][k] += 1
    for c in sorted(d['checkers'], key=lambda c: c['name']):
        p = per[c['name']]
        L.append(f"checker {c['name']} (version {c.get('version')}, {c.get('url') or 'official distribution'}): "
                 f"invalid {p['bad-ok']} rejected / {p['bad-WRONG']} wrongly accepted; "
                 f"valid {p['good-ok']} accepted / {p['good-WRONG']} wrongly rejected; "
                 f"declined, timeout or error {p['declined']}.")
    L += ['', 'Invalid tests wrongly accepted, with the checkers that accepted them:']
    acc = collections.defaultdict(list)
    for r in d['results']:
        if tests[r['test']]['outcome'] == 'reject' and r['status'] == 'accepted': acc[r['test']].append(r['checker'])
    for t in sorted(acc): L.append(f"test {t}: accepted by {', '.join(sorted(acc[t]))}.")
    L += ['', 'Regression tests in bugs/, with the Lean issue or pull request numbers their descriptions cite:']
    import re
    for t in sorted(tests):
        if t.startswith('bugs/'):
            refs = sorted(set(re.findall(r'lean4/(?:issues|pull)/(\d+)', tests[t]['description'])), key=int)
            first = tests[t]['description'].strip().split('\n')[0]
            L.append(f"test {t} (expect {tests[t]['outcome']}, exported with Lean {tests[t]['lean_version']}; cites {', '.join('#' + x for x in refs) or 'none'}): {first}")
    text = '\n'.join(L) + '\n'
    dd = os.path.join(ROOT, 'trusted-base/sources', sid)
    os.makedirs(dd, exist_ok=True)
    path = f'trusted-base/sources/{sid}/summary.txt'
    open(os.path.join(ROOT, path), 'w').write(text)
    meta = {'source_id': sid,
            'original': {'url': URL, 'sha256': hashlib.sha256(b).hexdigest(), 'committed': False,
                         'arena_revision': m['git_revision'], 'timestamp': m['timestamp']},
            'files': [{'path': path, 'sha256': hashlib.sha256(text.encode()).hexdigest(),
                       'method': 'scripts/arena-summary.py: per-checker counts by expected outcome (declined, timeout and error pooled), '
                                 'the list of invalid tests some checker accepted, and the bugs/ regression tests with cited Lean issue numbers. '
                                 'Deterministic in the original bytes.'}]}
    json.dump(meta, open(os.path.join(dd, 'meta.json'), 'w'), indent=2); open(os.path.join(dd, 'meta.json'), 'a').write('\n')
    print(path)

if __name__ == '__main__':
    main()
