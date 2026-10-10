# Role: gdb script: for each kernel rule, counts entries and whether it decided.
# gdb script: for each kernel rule, count entries and whether it decided (succeeded).
import gdb, struct, collections
C = collections.Counter()
def u8(addr): return bytes(gdb.selected_inferior().read_memory(addr, 1))[0]
class Fin(gdb.FinishBreakpoint):
    def __init__(self, frame, label, kind, slot):
        super().__init__(frame, internal=True)
        self.label, self.kind, self.slot = label, kind, slot
    def stop(self):
        if self.kind == 'opt':
            v = 'some' if u8(self.slot + 8) else 'none'
        else:
            r = int(gdb.parse_and_eval('$rax')) & 0xff
            if self.kind == 'lbool': v = {0xff: 'false', 0: 'undef', 1: 'true'}.get(r, str(r))
            else: v = 'true' if r else 'false'
        C[(self.label, v)] += 1
        return False
    def out_of_scope(self): C[(self.label, 'unwound')] += 1
SAMPLE = {'Nat literal arithmetic (GMP)': 50, 'Nat offset defeq': 50}
N = collections.Counter()
def dump():
    with open('/tmp/claude-0/tb/strat/success.tsv', 'w') as f:
        for (l, v), n in sorted(C.items()): f.write(f'{n}\t{l}\t{v}\n')
        for l, n in sorted(N.items()): f.write(f'{n}\t{l}\tentries\n')
class Entry(gdb.Breakpoint):
    def __init__(self, spec, label, kind):
        super().__init__(spec, internal=True)
        self.label, self.kind = label, kind
    def stop(self):
        N[self.label] += 1
        if sum(N.values()) % 5000 == 0: dump()
        k = SAMPLE.get(self.label, 1)
        if N[self.label] % k: return False
        slot = int(gdb.parse_and_eval('$rdi')) & 0xffffffffffffffff
        Fin(gdb.newest_frame(), self.label, self.kind, slot)
        return False
SPECS = [
 ("lean::type_checker::is_def_eq_proof_irrel(lean::expr const&, lean::expr const&)", 'proof irrelevance', 'lbool'),
 ("lean::type_checker::is_def_eq_unit_like(lean::expr const&, lean::expr const&)", 'unit-like eta', 'bool'),
 ("lean::type_checker::try_eta_expansion_core(lean::expr const&, lean::expr const&)", 'function eta', 'bool'),
 ("lean::type_checker::try_eta_struct_core(lean::expr const&, lean::expr const&)", 'structure eta', 'bool'),
 ("lean::type_checker::try_string_lit_expansion_core(lean::expr const&, lean::expr const&)", 'string literal expansion', 'lbool'),
 ("lean::type_checker::reduce_proj(lean::expr const&, bool, bool)", 'projection reduction', 'opt'),
 ("lean::type_checker::reduce_recursor(lean::expr const&, bool, bool)", 'recursor/quotient reduction', 'opt'),
]
gdb.execute('set pagination off')
for spec, label, kind in SPECS: Entry("*'" + spec + "'", label, kind)
gdb.events.exited.connect(lambda ev: dump())

# GMP: count every entry into the multiprecision library (small naturals never reach it).
class Count(gdb.Breakpoint):
    def __init__(self, spec, label):
        super().__init__(spec, internal=True); self.label = label
    def stop(self):
        N[self.label] += 1
        return False
import re
syms = gdb.execute("info functions ^__gmp[nz]_", to_string=True)
seen = set()
for line in syms.splitlines():
    m = re.search(r'(__gmp[nz]_\w+)', line)
    if m and m.group(1) not in seen:
        seen.add(m.group(1))
        try: Count("*" + m.group(1), 'GMP ' + m.group(1))
        except Exception: pass
