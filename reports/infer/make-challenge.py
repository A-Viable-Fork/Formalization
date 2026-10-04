#!/usr/bin/env python3
"""Draft challenges/Challenges/Kernel/Infer.lean from Formalization/Kernel/Infer.lean.

Every definition, structure and inductive is copied verbatim (comparator compares each against the
solution's); the challenged theorems keep their statements with `sorry` proofs; the solution's
auxiliary lemmas are dropped. The output is a draft: it is read and reviewed by hand before it is
committed, like every challenge (challenges/Challenges.lean). Prints the challenged names.
"""
import re, sys, os

ROOT = os.path.join(os.path.dirname(__file__), "..", "..")
SRC = os.path.join(ROOT, "Formalization/Kernel/Infer.lean")
OUT = os.path.join(ROOT, "challenges/Challenges/Kernel/Infer.lean")

CHALLENGED = """inferF_sound instRev_pi instantiate_up appOnly_snoc derive_only check_infer_only derive_det
derive_closed fvar_iff lit_iff sort_iff const_iff mdata_iff app_check_iff app_only_iff app_only_type
app_check_of_only const_check_of_only sort_check_of_only pi_one_iff pi_sort mkBinding_one_pi
lam_one_iff mkBinding_one_let let_one_iff let_type proj_inv isProp_iff pi_imax_example
app_order_example skip_arg_check_example const_count_example proj_example""".split()

HEADER = '''/-
Challenge for Formalization/Kernel/Infer.lean (draft node for the typing rules of
`infer_type_core` at 470d5ce, type_checker.cpp 62-83 and 93-372).

Written from the solution's source and kept identical to it in every definition: the checker's
state and oracles (`Decl`, `LCtx`, `find`, `IndInfo`, `ConstInfo`, `Safety`, `Checker`), the
auxiliary functions (`undefParam`, `checkLevel`, `safetyOK`, `instLevels`, `instType`, `natType`,
`isEagerReduce`, `ensureSort`, `ensurePi`, `mkBindingLoop`, `mkBinding`, `slice`, `appLoop`,
`appOnlyType`, `paramsLoop`), the judgments and rules (`Goal`, `Derive`), the executable mirror
(`inferF`, `lamF`, `piF`, `letF`, `projF`, `fieldsF`, `isPropF`), `Goal.only`, the closedness
hypotheses and the example checker and terms. Every definition is compared in full by comparator,
none is a hole, and none derives an instance. The statements are the solution's, with `sorry`
proofs; the solution's auxiliary lemmas are not restated.

The claims: the executable mirror is sound for the relation; each rule's type in each mode, with
its checks in checking mode; checking mode implies infer-only mode with the same type, and per
rule the converse given the skipped checks; the relation is a function; closed in, closed out;
`imax` against `max`, argument order, a skipped argument check, the level count and a dependent
projection on a concrete checker.
-/
import Challenges.Kernel.DeBruijn
import Challenges.Kernel.LevelInst

'''

src = open(SRC).read()
body = src[src.index("namespace Formalization.Kernel.Infer"):]
lines = body.split("\n")

STARTS = ("/--", "/-!", "theorem ", "def ", "inductive ", "structure ", "abbrev ", "mutual", "end",
          "open ", "namespace ")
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
    text = "\n".join(b).rstrip() + "\n"
    decl = next((l for l in b if l.startswith(("theorem ", "def ", "inductive ", "structure ", "abbrev "))), None)
    if decl and decl.startswith("theorem "):
        name = decl.split()[1]
        if name not in CHALLENGED:
            continue
        seen.append(name)
        i = text.index(" :=", text.index("\ntheorem ") if not text.startswith("theorem ") else 0)
        text = text[:i] + " :=\n  sorry\n"
    out.append(text)

# The `open` of DeBruijn names: keep only those the DeBruijn challenge declares.
deb = open(os.path.join(ROOT, "challenges/Challenges/Kernel/DeBruijn.lean")).read()
declared = set(re.findall(r"^(?:def|theorem|abbrev) ([A-Za-z0-9_']+)", deb, re.M))
for k, text in enumerate(out):
    m = re.match(r"open Formalization\.Kernel\.DeBruijn \(([^)]*)\)", text, re.S)
    if m:
        names = [n for n in m.group(1).split() if n in declared]
        out[k] = "open Formalization.Kernel.DeBruijn (" + " ".join(names) + ")\n"

missing = [n for n in CHALLENGED if n not in seen]
if missing:
    sys.exit(f"not found: {missing}")
open(OUT, "w").write(HEADER + "\n".join(out))
for n in CHALLENGED:
    print("Formalization.Kernel.Infer." + n)
