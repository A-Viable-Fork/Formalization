# Role: gdb script: outcomes at function exit for proof irrelevance and projection reduction, the prefix sample (reports/2026-10-02-kernel-feature-profile.md).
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
 (P+"is_def_eq_proof_irrel(lean::expr const&, lean::expr const&)", 'proof irrelevance', 'lbool', 1),
 (P+"reduce_proj(lean::expr const&, bool, bool)", 'projection reduction', 'opt', 1),
]:
    Entry("*'" + spec + "'", label, kind, k)
def done(ev):
    with open('/tmp/claude-0/tb/strat/success-pi.tsv', 'w') as f:
        for (l, v), n in sorted(C.items()): f.write(f'{n}\t{l}\t{v}\n')
gdb.events.exited.connect(done)
