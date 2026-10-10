"""Draft challenges/Challenges/Kernel/RecBuild.lean from Formalization/Kernel/RecBuild.lean and
Formalization/Kernel/RecBuildProof.lean.

Every definition, structure and inductive of both files is copied verbatim; each challenged
theorem keeps its docstring and statement and gets a `sorry` proof; the other theorems (auxiliary
lemmas) are dropped. The draft is then read by hand. Also prints the comparator names to append.
Usage: python3 reports/recbuild/make-challenge.py
"""
import os, re

ROOT = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..')
SRCS = [os.path.join(ROOT, 'Formalization', 'Kernel', 'RecBuild.lean'),
        os.path.join(ROOT, 'Formalization', 'Kernel', 'RecBuildProof.lean')]
OUTS = [os.path.join(ROOT, 'challenges', 'Challenges', 'Kernel', 'RecBuild.lean'),
        os.path.join(ROOT, 'challenges', 'Challenges', 'Kernel', 'RecBuildProof.lean')]
NS = 'Formalization.Kernel.RecBuild.'

CHALLENGED = [
    'op_sh', 'cta_op', 'close', 'findValid_op', 'getIIndices_op', 'isRecArg_spec',
    'build_encode', 'recTy_binders', 'ruleRhs_binders', 'rules_shape', 'specElim_gate', 'spec_k',
    'natD_wf', 'natD_spec', 'natD_build', 'noIH_refuted', 'motiveIgnoresGate_refuted',
    'reverseMinors_refuted',
]

HEADER = '''/-
Challenge for Formalization/Kernel/RecBuild.lean and Formalization/Kernel/RecBuildProof.lean
(draft node TB-K-RECBUILD: the recursor construction of inductive.cpp at 470d5ce).

Drafted from the solution's sources by reports/recbuild/make-challenge.py and read by hand. Every
definition is the solution's, copied in full and compared by comparator: the mirror (`IndType`,
`IndDecl`, `Variant`, `Cfg`, `St`, `RecInfo`, `cta`, `recName`, `mkLocal`, `mkPi`, `mkLam`,
`open1`, `eqList`, `Fixed`, `isIndName`, `hasIndOcc`, `validAt`, `findValid`, `getIIndices`, the
walks, `inferFVar`, `ihHead`, `Info`, `elimNameLoop`, `elimName`, `elimLevel`, `recLParams`,
`recLevels`, `mkInfo`, `mkInfos`, `mkIHs`, `mkMinor`, `mkMinors`, `mkMinorsAll`, `mkRecArg`,
`mkRecArgs`, `mkRule`, `mkRules`, `declRecs`, `build`), the specification (`CtorD`, `TypeD`,
`DeclD`, `pis`, `bvars`, `sh`, `mapFrom`, `stripPis`, `allCtors`, the `DeclD` functions,
`specElim`, `spec`), the proof vocabulary the statements use (`sig`, `op`, `VarSubst`, `Good`,
`bnd`, `binds`, `Has`, `Tel`, `GoodTel`, `Rel`, `annotNames`, `WF`, `NotPi`) and the concrete
configuration, declaration, hand-written type and rule of the non-degeneracy theorems. None is a
hole, none derives an instance; term equality is TB-K-WHNF's written-out `eqE`. The statements are
the solution's, with `sorry` proofs; auxiliary lemmas are not restated.

The claims: on a well-formed declaration in telescope form, with `whnf` returning its argument,
the recursor construction produces exactly the specified recursors (`build_encode`), through the
closing of opened telescopes (`close`, `op_sh`, `cta_op`) and `is_valid_ind_app` and
`is_rec_argument` deciding the syntactic conditions (`findValid_op`, `getIIndices_op`,
`isRecArg_spec`); the recursor and its rules have the arity recursor reduction relies on; the
motive universe and K follow TB-K-INDELIM's gates; on `N` the specification is the textbook
eliminator and the three wrong constructions are refuted.
-/
import Challenges.Kernel.Infer
import Challenges.Kernel.InductiveElim
import Challenges.Kernel.RecReduce
import Challenges.Kernel.Whnf
'''

STARTS = ('/--', 'def ', 'theorem ', 'structure ', 'inductive ', '/-!', 'open ', 'namespace ', 'end ',
          'abbrev ', 'section ')

def chunks_of(body):
    chunks, cur = [], []
    for ln in body.split('\n'):
        if ln.startswith(STARTS):
            if cur and '\n'.join(cur).lstrip().startswith('/--') and not any(
                    c.startswith(('def ', 'theorem ', 'structure ', 'inductive ', 'abbrev ')) for c in cur):
                cur.append(ln); continue
            if cur: chunks.append(cur)
            cur = [ln]
        else:
            cur.append(ln)
    if cur: chunks.append(cur)
    return chunks

PROOF_OPENS = '''open Formalization.Kernel.Level (Level)
open Formalization.Kernel.Expr (Expr Name)
open Formalization.Kernel.Expr.Expr (getAppFn getAppArgs mkAppN anyConst anyFVar)
open Formalization.Kernel.DeBruijn (instantiate instantiateRev abstract fvars nth rename liftRen lams subst up
  upN scons instSubst range hasFVar)
open Formalization.Kernel.Infer (Decl LCtx find mkBinding mkBindingLoop)
open Formalization.Kernel.Whnf (eqE)
'''

outs, seen = [[], []], []
for k, src in enumerate(SRCS):
    out = outs[k]
    text = open(src).read()
    body = text[text.index('namespace Formalization.Kernel.RecBuild'):]
    for ch in chunks_of(body):
        t = '\n'.join(ch)
        m = re.search(r'^theorem ([\w.]+)', t, re.M)
        if not m:
            if k == 1 and t.startswith('open '):
                continue
            out.append(t.rstrip() + '\n')
            if k == 1 and t.startswith('namespace '):
                out.append(PROOF_OPENS)
            continue
        name = m.group(1)
        if name not in CHALLENGED:
            continue
        seen.append(name)
        head, stmt = t[:m.start()], t[m.start():]
        cut = len(stmt)
        mm = re.search(r':=(\s*by)?[ \t]*$', stmt, re.M)
        if mm: cut = mm.start()
        j = stmt.find('\n  |')
        if 0 <= j < cut: cut = j
        out.append(head + stmt[:cut].rstrip() + ' := by\n  sorry\n')

missing = [n for n in CHALLENGED if n not in seen]
assert not missing, missing
open(OUTS[0], 'w').write(HEADER + '\n' + '\n'.join(outs[0]).rstrip() + '\n')
open(OUTS[1], 'w').write('''/-
Challenge for Formalization/Kernel/RecBuildProof.lean: the statements over the mirror and the
specification of Challenges/Kernel/RecBuild.lean (see its header). Kept as a second module, as in
the solution, so that the compiled auxiliary definitions (matchers) agree.
-/
import Challenges.Kernel.RecBuild
''' + '\n' + '\n'.join(outs[1]).rstrip() + '\n')
print(' '.join('"' + NS + n + '"' for n in CHALLENGED))
print(len(CHALLENGED), 'challenged')
