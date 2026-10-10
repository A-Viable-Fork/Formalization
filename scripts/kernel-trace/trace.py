# Role: gdb script: logs every call the C++ kernel makes to its universe-level functions.
# gdb script: log every call the C++ kernel makes to its universe-level functions.
import gdb, struct
inf = None
out = open('calls.log', 'w')
names = {}
def rd(addr, n):
    return bytes(inf.read_memory(addr, n))
def u64(addr): return struct.unpack('<Q', rd(addr, 8))[0]
def tag(o): return rd(o + 7, 1)[0]
def field(o, i): return u64(o + 8 + 8 * i)
def name_str(o):
    if o & 1: return ''           # boxed: anonymous
    t = tag(o)
    if t == 0: return ''
    pre = name_str(field(o, 0))
    if t == 1:
        s = field(o, 1)
        size = u64(s + 8)
        txt = rd(s + 32, size - 1).decode('utf-8', 'replace')
    else:
        n = field(o, 1)
        txt = str(n >> 1) if n & 1 else '#big'
    return (pre + '.' + txt) if pre else txt
def lvl(o):
    if o & 1: return 'z'
    t = tag(o)
    if t == 0: return 'z'
    if t == 1: return 's(' + lvl(field(o, 0)) + ')'
    if t == 2: return 'max(' + lvl(field(o, 0)) + ',' + lvl(field(o, 1)) + ')'
    if t == 3: return 'imax(' + lvl(field(o, 0)) + ',' + lvl(field(o, 1)) + ')'
    if t == 4:
        p = field(o, 0)
        if p not in names: names[p] = name_str(p)
        return 'p:' + names[p]
    return 'mvar'
def arg(reg):
    ref = int(gdb.parse_and_eval('$' + reg)) & 0xffffffffffffffff
    return lvl(u64(ref))
class BP(gdb.Breakpoint):
    def __init__(self, spec, label, nargs, regs=('rdi', 'rsi')):
        super().__init__(spec, internal=True)
        self.label, self.nargs, self.regs = label, nargs, regs
    def stop(self):
        global inf
        inf = gdb.selected_inferior()
        a = [arg(r) for r in list(self.regs)[:self.nargs]]
        out.write(self.label + '\t' + '\t'.join(a) + '\n')
        return False
gdb.execute('set breakpoint pending on')
BP("*'lean::is_geq(lean::level const&, lean::level const&)'", 'is_geq', 2)
BP("*'lean::is_equivalent(lean::level const&, lean::level const&)'", 'is_equivalent', 2)
BP("*'lean::normalizes_to_zero(lean::level const&)'", 'normalizes_to_zero', 1)
BP("*'lean::is_not_zero(lean::level const&)'", 'is_not_zero', 1)
BP("*'lean::normalize(lean::level const&)'", 'normalize', 1, ('rsi',))  # rdi is the return slot
