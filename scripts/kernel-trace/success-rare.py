# Role: gdb script: exact outcomes at function exit for the rare is_def_eq rules (unit-like, function and structure eta, string literal expansion).
import gdb, collections
C = collections.Counter()
def u8(a): return bytes(gdb.selected_inferior().read_memory(a, 1))[0]
class Fin(gdb.FinishBreakpoint):
    def __init__(self, frame, label, kind, slot):
        super().__init__(frame, internal=True); self.label, self.kind, self.slot = label, kind, slot
    def stop(self):
        if self.kind == 'opt': v = 'some' if u8(self.slot + 8) else 'none'
        else:
            r = int(gdb.parse_and_eval('$rax')) & 0xff
            v = {0xff: 'false', 0: 'undef', 1: 'true'}.get(r, str(r)) if self.kind == 'lbool' else ('true' if r else 'false')
        C[(self.label, v)] += 1
        return False
    def out_of_scope(self): C[(self.label, 'unwound')] += 1
class Entry(gdb.Breakpoint):
    def __init__(self, spec, label, kind, k):
        super().__init__(spec, internal=True); self.label, self.kind, self.k = label, kind, k
        self.ignore_count = k - 1
    def stop(self):
        slot = int(gdb.parse_and_eval('$rdi')) & 0xffffffffffffffff
        Fin(gdb.newest_frame(), self.label, self.kind, slot)
        self.ignore_count = self.k - 1
        return False
P = 'lean::type_checker::'
for spec, label, kind, k in [
 (P+"is_def_eq_unit_like(lean::expr const&, lean::expr const&)", 'unit-like eta', 'bool', 1),
 (P+"try_eta_expansion_core(lean::expr const&, lean::expr const&)", 'function eta', 'bool', 1),
 (P+"try_eta_struct_core(lean::expr const&, lean::expr const&)", 'structure eta', 'bool', 1),
 (P+"try_string_lit_expansion_core(lean::expr const&, lean::expr const&)", 'string literal expansion', 'lbool', 1),
]:
    Entry("*'" + spec + "'", label, kind, k)
def done(ev):
    with open('/tmp/claude-0/tb/strat/success-rare.tsv', 'w') as f:
        for (l, v), n in sorted(C.items()): f.write(f'{n}\t{l}\t{v}\n')
gdb.events.exited.connect(done)
