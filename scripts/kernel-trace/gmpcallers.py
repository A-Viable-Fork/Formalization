# Role: gdb script: records the immediate callers of GMP functions during a kernel replay (feature profile).
import gdb, re, collections
C = collections.Counter()
EX = collections.defaultdict(list)
class G(gdb.Breakpoint):
    def __init__(self, spec):
        super().__init__(spec, internal=True); self.sym = spec.lstrip('*')
    def stop(self):
        f = gdb.newest_frame(); names = []
        while f is not None and len(names) < 60:
            n = f.name() or ''
            names.append(n); f = f.older()
        kern = next((n for n in names if 'type_checker' in n or 'add_inductive' in n or 'environment::add' in n), None)
        key = 'kernel' if kern else ('startup' if any('initialize' in n for n in names) else 'other')
        caller = next((n for n in names if n and not n.startswith('__gmp') and 'mpz' not in n), '?')
        caller = caller.split('(')[0]
        kframe = (kern or '').split('(')[0]
        C[(caller + ' | ' + kframe, key)] += 1
        if key != 'startup' and len(EX[key]) < 3: EX[key].append(names[:12])
        return False
syms = gdb.execute("info functions ^__gmp[nz]_", to_string=True)
seen = set()
for line in syms.splitlines():
    m = re.search(r'(__gmp[nz]_\w+)', line)
    if m and m.group(1) not in seen:
        seen.add(m.group(1))
        try: G("*" + m.group(1))
        except Exception: pass
def done(ev):
    with open('/tmp/claude-0/tb/strat/gmp-callers.tsv', 'w') as fh:
        for (s, k), n in sorted(C.items()): fh.write(f'{n}\t{s}\t{k}\n')
        for k, ex in EX.items():
            for e in ex: fh.write(f'# {k}: ' + ' <- '.join(e) + '\n')
gdb.events.exited.connect(done)
