# Role: gdb script: prints the arguments of every reduce_pow call during a kernel replay.
import gdb, struct
def rd(a, n): return bytes(gdb.selected_inferior().read_memory(a, n))
def u64(a): return struct.unpack('<Q', rd(a, 8))[0]
def tag(o): return rd(o + 7, 1)[0]
def fld(o, i): return u64(o + 8 + 8 * i)
def name(o):
    if o & 1 or tag(o) == 0: return ''
    pre = name(fld(o, 0)); t = tag(o)
    if t == 1:
        s = fld(o, 1); txt = rd(s + 32, u64(s + 8) - 1).decode()
    else:
        n = fld(o, 1); txt = str(n >> 1)
    return (pre + '.' + txt) if pre else txt
def show(o, d=0):
    if d > 6: return '…'
    if o & 1: return f'#{o >> 1}'
    t = tag(o)
    if t == 4: return name(fld(o, 0))
    if t == 5: return '(' + show(fld(o, 0), d + 1) + ' ' + show(fld(o, 1), d + 1) + ')'
    if t == 9:
        lit = fld(o, 0)
        if lit & 1: return '?'
        lt = tag(lit); v = fld(lit, 0)
        if lt == 0: return str(v >> 1) if v & 1 else 'bignat'
        return '"str"'
    if t == 0: return 'bvar'
    if t == 1: return 'fvar'
    return f'<{t}>'
class B(gdb.Breakpoint):
    def stop(self):
        ref = int(gdb.parse_and_eval('$rdx')) & 0xffffffffffffffff
        print('POW', show(u64(ref)))
        return False
B("*'lean::type_checker::reduce_pow(lean::expr const&)'", internal=True)
