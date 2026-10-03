#!/usr/bin/env python3
# Role: per-function call counts and self cost from a callgrind profile of a kernel replay.
# Contract: cgcounts.py callgrind.out > counts.tsv. Columns: calls (sum of calls= into the
#   function from every caller), self_Ir (instructions executed in the function's own body,
#   including code inlined into it), name. Keeps C++ functions in namespace lean:: and C exports
#   named lean_*; scripts/coverage.py keeps those defined in src/kernel. Inlined functions have no
#   row: callgrind sees only symbols that exist in the binary. Recursion levels (name'2) are kept
#   as separate rows, as callgrind reports them.
# Usage (feature profile v2): valgrind --tool=callgrind --dump-instr=no --dump-line=no
#   --callgrind-out-file=cg.out leanchecker --from-export closed.ndjson; then this script.
import re, sys
from collections import defaultdict

names = {}
def resolve(spec):
    m = re.match(r'\((\d+)\)(?: (.*))?$', spec.strip())
    if not m:
        return spec.strip()
    if m.group(2) is not None:
        names[m.group(1)] = m.group(2)
    return names.get(m.group(1), '?')

calls = defaultdict(int)
self_ir = defaultdict(int)
cur = None
cfn = None
pending_call = False
for line in open(sys.argv[1], errors='replace'):
    line = line.rstrip('\n')
    if line.startswith('fn='):
        cur = resolve(line[3:]); cfn = None; pending_call = False
    elif line.startswith('cfn='):
        cfn = resolve(line[4:])
    elif line.startswith('cfi=') or line.startswith('cfl=') or line.startswith('cob='):
        pass
    elif line.startswith('calls='):
        calls[cfn] += int(line[6:].split()[0])
        pending_call = True
    elif line and (line[0].isdigit() or line[0] in '+-*'):
        parts = line.split()
        if pending_call:
            pending_call = False   # inclusive cost line of the call; not self cost
        elif cur is not None and len(parts) >= 2:
            self_ir[cur] += int(parts[1])

keys = set(calls) | set(self_ir)
for k in sorted(keys, key=lambda k: -calls[k]):
    if not (k.startswith('lean::') or k.startswith('lean_')):
        continue
    print(f'{calls[k]}\t{self_ir[k]}\t{k}')
