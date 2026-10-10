# Role: lands a source excerpt and emits a receipt spec for scripts/receipt.mjs.
"""Land a source excerpt and emit a receipt spec for scripts/receipt.mjs.

Usage: python3 scripts/land-source.py spec.json > receipt-spec.json
spec: {"source_id", "url", "kind": "pdf" | "html" | "text", "file": "excerpt.txt" (optional),
       "purpose", "quotes": [{"id", "search", "note"}]}

The original is fetched (never committed) and hashed. Extraction by kind:
  pdf   pypdf per page, '=====PAGE n' markers, the extractor's ' \\n \\n' separator replaced by
        one space, runs of spaces and tabs collapsed;
  html  scripts/html2text.py;
  text  the bytes decoded as UTF-8, unchanged (source code, plain text).
Each search string is located allowing only whitespace and NFKC differences; the receipt quotes
the extracted text exactly. Windows of 220 characters either side of each quote are kept, merged,
joined by '[...]'. A search string found zero times or more than once is refused and nothing is
written. A second landing from the same source writes a new excerpt file (pass "file") so that
earlier receipts keep their offsets; a changed original at the same URL is refused.
"""
import hashlib, io, json, os, re, sys, unicodedata, urllib.request

ROOT = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..')
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
W = 220
METHODS = {
    'pdf': "pypdf PdfReader.extract_text per page, '=====PAGE n' markers, the extractor's word separator replaced by one space, runs of spaces and tabs collapsed",
    'html': "scripts/html2text.py (tooltips, navigation, scripts and styles dropped; block elements as line breaks; spaces and blank lines collapsed)",
    'text': "the file decoded as UTF-8, unchanged",
}

def fetch(url):
    req = urllib.request.Request(url, headers={'User-Agent': 'formalization-land-source/0.1'})
    with urllib.request.urlopen(req, timeout=120) as r:
        return r.read()

def extract(kind, b):
    if kind == 'pdf':
        from pypdf import PdfReader
        out = []
        for i, p in enumerate(PdfReader(io.BytesIO(b)).pages, 1):
            t = (p.extract_text() or '').replace(' \n \n', ' ')
            out.append(f'=====PAGE {i}\n' + re.sub(r'[ \t]+', ' ', t))
        return '\n'.join(out)
    if kind == 'html':
        from html2text import extract as h
        return h(b)
    return b.decode('utf-8')

def squeeze(raw):
    s, idx = [], []
    for i, ch in enumerate(raw):
        for c in unicodedata.normalize('NFKC', ch):
            if not c.isspace():
                s.append(c); idx.append(i)
    return ''.join(s), idx

def main():
    spec = json.load(open(sys.argv[1]))
    kind = spec['kind']
    b = open(spec['local'], 'rb').read() if spec.get('local') else fetch(spec['url'])
    orig_sha = hashlib.sha256(b).hexdigest()
    raw = extract(kind, b)
    sq, idx = squeeze(raw)
    spans, bad = [], 0
    for q in spec['quotes']:
        needle = squeeze(q['search'])[0]
        a = sq.find(needle)
        if a < 0 or sq.find(needle, a + 1) >= 0:
            print(('ABSENT' if a < 0 else 'AMBIGUOUS'), q['id'], q['search'][:70], file=sys.stderr); bad += 1; continue
        spans.append((idx[a], idx[a + len(needle) - 1] + 1, q))
    if bad: sys.exit(1)
    wins = sorted((max(0, s - W), min(len(raw), e + W)) for s, e, _ in spans)
    merged = []
    for s, e in wins:
        if merged and s <= merged[-1][1]: merged[-1][1] = max(merged[-1][1], e)
        else: merged.append([s, e])
    excerpt = '\n\n[...]\n\n'.join(raw[s:e] for s, e in merged)
    d = os.path.join('trusted-base/sources', spec['source_id'])
    os.makedirs(os.path.join(ROOT, d), exist_ok=True)
    path = os.path.join(d, spec.get('file', 'excerpt.txt'))
    mp = os.path.join(ROOT, d, 'meta.json')
    meta = json.load(open(mp)) if os.path.exists(mp) else {
        'source_id': spec['source_id'], 'original': {'url': spec['url'], 'sha256': orig_sha, 'committed': False}, 'files': []}
    if meta['original']['url'] == spec['url'] and meta['original']['sha256'] != orig_sha:
        print(f"REFUSED: {spec['url']} now has sha256 {orig_sha}, meta.json records {meta['original']['sha256']}", file=sys.stderr); sys.exit(1)
    if any(f['path'] == path for f in meta['files']):
        print(f"REFUSED: {path} already landed; pass a new 'file' name", file=sys.stderr); sys.exit(1)
    open(os.path.join(ROOT, path), 'w').write(excerpt)
    sha = hashlib.sha256(excerpt.encode()).hexdigest()
    meta['files'].append({'path': path, 'sha256': sha, 'method':
        f"{METHODS[kind]}; windows of {W} characters either side of each receipted quote, merged, joined by '[...]'. "
        f"Quotes located allowing only whitespace and NFKC differences; each receipt quotes the extracted text exactly. "
        f"{spec['purpose']} Original: {spec['url']}, sha256 {orig_sha}."})
    json.dump(meta, open(mp, 'w'), indent=2, ensure_ascii=False); open(mp, 'a').write('\n')
    out = []
    for s, e, q in spans:
        quote = raw[s:e]
        assert excerpt.count(quote) == 1, q['id']
        out.append({'id': q['id'], 'source': spec['source_id'], 'file': path, 'quote': quote, 'note': q['note']})
    print(json.dumps(out, indent=1, ensure_ascii=False))

if __name__ == '__main__':
    main()
