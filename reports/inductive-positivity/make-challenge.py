#!/usr/bin/env python3
"""Draft challenges/Challenges/Kernel/InductivePositivity.lean from
Formalization/Kernel/InductivePositivity.lean.

Every definition, structure and inductive is copied verbatim (comparator compares each against the
solution's); the challenged theorems keep their statements with `sorry` proofs; the solution's
auxiliary lemmas and the `unseal` prefixes of its examples are dropped. The output is a draft: it is
read and reviewed by hand before it is committed, like every challenge (challenges/Challenges.lean).
Prints the challenged names.
"""
import re, sys, os, glob

ROOT = os.path.join(os.path.dirname(__file__), "..", "..")
SRC = os.path.join(ROOT, "Formalization/Kernel/InductivePositivity.lean")
OUT = os.path.join(ROOT, "challenges/Challenges/Kernel/InductivePositivity.lean")
NS = "Formalization.Kernel.InductivePositivity"

CHALLENGED = """hasIndOcc_iff validIndAppAt_iff validIndApp_some_iff checkPos_mono checkPos_iff
occAt_subst validAt_subst checkPos_stable_iff validIndAppAt_unique isRecArg_sound checkCtor_sound
checkInductiveTypes_sound negCtor_rejected ignoreDomains_refuted checkPos_whnf_matters
noWhnf_refuted wrongParam_rejected wrongResult_rejected indexOcc_rejected noFVarCheck_refuted
mutualSorts_rejected mutualEquiv_accepted""".split()

HEADER = '''/-
Challenge for Formalization/Kernel/InductivePositivity.lean (draft node for the declaration-time
checks of inductive.cpp at 470d5ce: `check_inductive_types`, `check_constructors`,
`check_positivity`, `is_valid_ind_app`, `is_rec_argument`).

Written from the solution's source and kept identical to it in every definition: the state and
oracles (`Local`, `Ctx`, `Oracles`, `Err`, `Ctor`, `IndType`, `Decl`, `Block`), the mirror
(`lget`, `hasIndOcc`, `isFVarId`, `paramsOk`, `isConstAt`, `validIndAppAt`, `findIdx`,
`validIndApp`, `isPi`, `mkLocal`, `checkPos`, `isRecArg`, `ensureSort`, `ensureType`, `withWhnf`,
`typeLoop`, `checkType`, `restTypes`, `checkInductiveTypes`, `ctorLoop`, `checkCtor`, `ctorsLoop`,
`checkConstructors`, `checkDecl`), the specification (`Dir`, `OccAt`, `Occurs`, `ValidIndAppAt`,
`StrictlyPositive`, `PositivePath`, `codAt`, `PositivePositions`, `GoodSubst`, `WhnfEnd`,
`ParamsTele`, `FieldsTele`, `ParamsMade`, `ParamsMatch`, `Indices`, `LaterTypeOK`, `Pairwise2`),
and the wrong mirrors and concrete blocks of the examples. Every definition is compared in full by
comparator, none is a hole, and none derives an instance. The statements are the solution's, with
`sorry` proofs; the solution's auxiliary lemmas are not restated.

The claims: `check_positivity` accepts exactly the strictly positive field types (textbook
definition, conversion read as `whnf`), and without reduction exactly the types whose every
occurrence of the block is in strictly positive position; `is_rec_argument` answers the unique
type whose valid application ends the `whnf` telescope; an accepted constructor takes exactly
the parameters first and returns a valid application of its own type; an accepted mutual block
shares parameters up to `is_def_eq` and one result level under every assignment; the
non-degeneracy examples.
-/
import Challenges.Kernel.Whnf
import Challenges.Kernel.DeBruijn
import Challenges.Kernel.InductiveElim
import Challenges.Kernel.LevelNormalize

'''

src = open(SRC).read()
body = src[src.index("namespace " + NS):]
lines = body.split("\n")

STARTS = ("/--", "/-!", "theorem ", "def ", "inductive ", "structure ", "abbrev ", "mutual", "end",
          "open ", "namespace ", "unseal ")
DECL = ("theorem ", "def ", "inductive ", "structure ", "abbrev ")
blocks, cur, in_doc = [], [], False
for ln in lines:
    starts = bool(ln) and not ln[0].isspace() and ln.startswith(STARTS)
    if starts and not in_doc:
        pure_doc = bool(cur) and cur[0].startswith("/--") and not any(c.startswith(DECL) for c in cur)
        if pure_doc:
            cur.append(ln)
        else:
            if cur:
                blocks.append(cur)
            cur = [ln]
    else:
        cur.append(ln)
    if not in_doc and ln.startswith(("/--", "/-!", "/-")) and "-/" not in ln:
        in_doc = True
    elif in_doc and "-/" in ln:
        in_doc = False
blocks.append(cur)

out, seen = [], []
for b in blocks:
    if b[0].startswith("unseal "):
        continue
    text = "\n".join(b).rstrip() + "\n"
    decl = next((l for l in b if l.startswith(DECL)), None)
    if decl and decl.startswith("theorem "):
        name = decl.split()[1]
        if name not in CHALLENGED:
            continue
        seen.append(name)
        start = text.index("theorem ")
        cands = [i for i in (text.find(" :=", start), text.find("\n  | ", start)) if i >= 0]
        i = min(cands)
        text = text[:i] + " :=\n  sorry\n"
    out.append(text)

# `open` lists: keep only names some challenge module declares.
declared = set()
for f in glob.glob(os.path.join(ROOT, "challenges/Challenges/Kernel/*.lean")):
    if f.endswith("InductivePositivity.lean"):
        continue
    declared |= set(re.findall(r"^(?:def|theorem|abbrev|structure|inductive) ([A-Za-z0-9_'.]+)",
                               open(f).read(), re.M))
for k, text in enumerate(out):
    m = re.match(r"open ([A-Za-z.]+) \(([^)]*)\)", text, re.S)
    if m and m.group(1) != "Formalization.Kernel.Expr" and m.group(1) != "Formalization.Kernel.Level":
        names = [n for n in m.group(2).split() if n in declared]
        out[k] = "open " + m.group(1) + " (" + " ".join(names) + ")\n" if names else ""

missing = [n for n in CHALLENGED if n not in seen]
if missing:
    sys.exit(f"not found: {missing}")
open(OUT, "w").write(HEADER + "\n".join(out))
for n in CHALLENGED:
    print(NS + "." + n)
