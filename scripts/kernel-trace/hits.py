# Role: turns gdb's breakpoint listing into hit counts per kernel function (entry counts).
import re,sys
cur=None;out=[]
for line in open(sys.argv[1]):
    m=re.match(r'^(\d+)\s+breakpoint\s+keep y\s+\S+\s+<(.*?)\(',line)
    if m:
        if cur: out.append((0,cur))
        cur=m.group(2); continue
    m=re.search(r'breakpoint already hit (\d+) time',line)
    if m and cur: out.append((int(m.group(1)),cur)); cur=None
if cur: out.append((0,cur))
for n,c in out: print(f'{n}\t{c}')
