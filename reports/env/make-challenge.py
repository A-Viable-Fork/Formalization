"""Draft challenges/Challenges/Kernel/Env.lean from Formalization/Kernel/Env.lean.

Every definition, structure and inductive is copied verbatim; each challenged theorem keeps its
docstring and statement and gets a `sorry` proof; the other theorems (auxiliary lemmas) are
dropped. The draft is then read by hand. Also prints the comparator names to append.
Usage: python3 reports/env/make-challenge.py
"""
import os, re

ROOT = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..')
SRC = os.path.join(ROOT, 'Formalization', 'Kernel', 'Env.lean')
OUT = os.path.join(ROOT, 'challenges', 'Challenges', 'Kernel', 'Env.lean')
NS = 'Formalization.Kernel.Env.'

CHALLENGED = [
    'closedOK_iff', 'checkConstVal_iff', 'checkValue_iff', 'isPropOK_iff', 'mutualHeaders_iff',
    'eqTypeOK_iff', 'addQuot_iff',
    'addDecl_axiom_iff', 'addDecl_defn_iff', 'addDecl_thm_iff', 'addDecl_opaque_iff',
    'addDecl_quot_iff', 'addDecl_mutual_iff',
    'addDecl_iff', 'addDecl_induct', 'admissible_addDecl', 'addDecl_admissible',
    'Extends.preserves', 'Extends.finds', 'addDecl_extends', 'addDecl_preserves', 'addDecl_finds',
    'addDecl_unchecked', 'quot_installs', 'quot_idem', 'quot_needs_eq',
    'thm_prop', 'thm_value', 'thm_derive', 'header_derive',
    'exO_levelFlags', 'noProp_refuted', 'noName_refuted', 'unchecked_overwrites',
    'mutualDup_refuted', 'quot_examples',
]

HEADER = '''/-
Challenge for Formalization/Kernel/Env.lean (draft node for TB-K-ENV: the declaration paths of
environment.cpp and add_quot of quot.cpp at 470d5ce).

Drafted from the solution's source by reports/env/make-challenge.py and read by hand. Every
definition is the solution's, copied in full and compared by comparator: the declarations and the
environment (`DSafety`, `ConstVal`, `DefnVal`, `IndDecl`, `Decl`, `QuotKind`, `Kind`, `CInfo`,
`Env`, `find`, `Env.add`, `addAll`), the checker as oracles (`Oracle`, `sortOf`, `propOracle`), the
checks (`closedOK`, `natIn`, `nameIn`, `noDupParams`, `checkConstVal`, `checkValue`, `isPropOK`),
the installed constants and the quotient types, `eqTypeOK`, `addQuot`, `mutualHeaders`,
`addMutual`, `addDecl`, the declarative specification (`Closed`, `Header`, `Value`, `EqOK`,
`Admissible`, `installed`, `LevelFlags`, `Extends`, `InductiveExtends`), the bridge
`Oracle.ofInfer`, and the concrete oracle, environments and wrong mirrors of the non-degeneracy
theorems. None is a hole, none derives an instance; term equality is TB-K-WHNF's written-out
`eqE`. The statements are the solution's, with `sorry` proofs; auxiliary lemmas are not restated.

The claims: each check decides its declarative condition; with the checks on, `add` admits a
declaration iff it is admissible and then installs exactly its constants; accepted declarations
only extend the environment by fresh, distinct names; `add_quot` needs `Eq` and installs the four
documented constants once; a theorem's type is a Prop; a mirror without the Prop check, without
`check_name` or without the block duplicate check is refuted on a concrete oracle.
-/
import Challenges.Kernel.ExprData
import Challenges.Kernel.IsProp
import Challenges.Kernel.Whnf
import Challenges.Kernel.Infer
'''

src = open(SRC).read()
body = src[src.index('namespace Formalization.Kernel.Env'):]
lines = body.split('\n')
starts = ('/--', 'def ', 'theorem ', 'structure ', 'inductive ', '/-!', 'open ', 'namespace ', 'end ', 'abbrev ')
chunks, cur = [], []
for ln in lines:
    if ln.startswith(starts) and not (cur and cur[-1].startswith('/--') and not cur[-1].rstrip().endswith('-/') and False):
        # a docstring opens a chunk; a declaration directly after a docstring joins it
        if cur and '\n'.join(cur).lstrip().startswith('/--') and not any(
                c.startswith(('def ', 'theorem ', 'structure ', 'inductive ', 'abbrev ')) for c in cur):
            cur.append(ln); continue
        if cur: chunks.append(cur)
        cur = [ln]
    else:
        cur.append(ln)
if cur: chunks.append(cur)

out, seen = [], []
for ch in chunks:
    text = '\n'.join(ch)
    m = re.search(r'^theorem ([\w.]+)', text, re.M)
    if not m:
        out.append(text.rstrip() + '\n'); continue
    name = m.group(1)
    if name not in CHALLENGED:
        continue
    seen.append(name)
    head = text[:m.start()]
    stmt = text[m.start():]
    cut = len(stmt)
    i = stmt.find(':=')
    if i >= 0: cut = i
    j = stmt.find('\n  |')
    if j >= 0 and j < cut: cut = j
    out.append(head + stmt[:cut].rstrip() + ' := by\n  sorry\n')

missing = [n for n in CHALLENGED if n not in seen]
assert not missing, missing
open(OUT, 'w').write(HEADER + '\n' + '\n'.join(out).rstrip() + '\n')
print(' '.join('"' + NS + n + '"' for n in CHALLENGED))
print(len(CHALLENGED), 'challenged')
