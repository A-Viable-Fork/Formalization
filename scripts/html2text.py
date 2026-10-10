# Role: HTML to plain text for landing web sources (scripts/land-source.py).
"""HTML to plain text for landing web sources (scripts/land-source.py).

Drops script, style, nav, header, footer, noscript, svg and any element whose class names
contain 'hover-info' (the reference manual's tooltip docstrings, which otherwise repeat inline).
Block elements become line breaks; runs of spaces and tabs collapse to one space; runs of blank
lines collapse to one.
"""
import re, sys
from html.parser import HTMLParser

SKIP = {'script', 'style', 'nav', 'header', 'footer', 'noscript', 'svg'}
BLOCK = {'p', 'div', 'li', 'h1', 'h2', 'h3', 'h4', 'h5', 'h6', 'pre', 'tr', 'br', 'section',
         'article', 'blockquote', 'dt', 'dd', 'table', 'ul', 'ol', 'td', 'th', 'summary'}
VOID = {'br', 'img', 'hr', 'meta', 'link', 'input', 'wbr', 'source', 'col', 'area', 'base'}

class P(HTMLParser):
    def __init__(s):
        super().__init__(convert_charrefs=True); s.out = []; s.stack = []
    def skipping(s):
        return any(k for _, k in s.stack)
    def handle_starttag(s, t, a):
        cls = dict(a).get('class') or ''
        if t not in VOID:
            s.stack.append((t, t in SKIP or 'hover-info' in cls))
        if t in BLOCK and not s.skipping(): s.out.append('\n')
    def handle_endtag(s, t):
        if t in VOID: return
        for i in range(len(s.stack) - 1, -1, -1):
            if s.stack[i][0] == t:
                del s.stack[i:]; break
        if t in BLOCK and not s.skipping(): s.out.append('\n')
    def handle_data(s, d):
        if not s.skipping(): s.out.append(d)

def extract(b):
    p = P(); p.feed(b.decode('utf-8', 'replace')); t = ''.join(p.out)
    t = re.sub(r'[ \t]+', ' ', t); t = re.sub(r'\n\s*\n+', '\n\n', t)
    return t.strip() + '\n'

if __name__ == '__main__':
    sys.stdout.write(extract(open(sys.argv[1], 'rb').read()))
