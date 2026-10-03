import gdb, re, collections
C = collections.Counter()
class G(gdb.Breakpoint):
    def __init__(self, spec):
        super().__init__(spec, internal=True); self.sym = spec.lstrip('*')
    def stop(self):
        f = gdb.newest_frame(); names = []
        while f is not None and len(names) < 40:
            names.append(f.name() or ''); f = f.older()
        if not any('type_checker' in n for n in names): return False
        prim = next((n.split('(')[0] for n in names if n.startswith('lean_nat') or 'lean::nat' in n or 'mpz_to_nat' in n), '?')
        red = next((n.split('(')[0] for n in names if 'reduce_' in n or 'infer_lit' in n or 'is_nat_succ' in n), '?')
        C[(self.sym, prim, red)] += 1
        return False
syms = gdb.execute("info functions ^__gmpz_", to_string=True)
seen = set()
for line in syms.splitlines():
    m = re.search(r'(__gmpz_\w+)', line)
    if m and m.group(1) not in seen:
        seen.add(m.group(1))
        try: G("*" + m.group(1))
        except Exception: pass
def done(ev):
    with open('/tmp/claude-0/-home-user-Formalization/06261f54-5017-5e9b-bc75-9b387829a756/scratchpad/gmp-census.tsv', 'w') as fh:
        for (s, p, r), n in sorted(C.items()): fh.write(f'{n}\t{s}\t{p}\t{r}\n')
gdb.events.exited.connect(done)
