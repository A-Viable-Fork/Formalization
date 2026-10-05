"""Land the excerpts for the declaration paths of environment.cpp and add_quot
(reports/2026-10-05-env.md) and stage receipts K530 onward in reports/env/receipts-pending.json.

Usage: python3 reports/env/land.py <dir holding the fetched originals>
The originals are the files at 470d5ce. environment.cpp, quot.cpp and type_checker.h have the git
blob hashes of trusted-base/kernel-inventory.json (04f78f9, 51d399d, 0625c7c); Lean/Environment.lean
is outside src/kernel and equals the installed toolchain's copy. K490 to K525 are the is_def_eq
work's; this work's range starts at K530. Receipts already landed are reused, not landed again:
K046, K048, K049, K057, K058, K061, K083 to K086, K156 to K158, K253, K381 to K383, K453.
"""
import json, os, subprocess, sys

SRC = sys.argv[1]
ROOT = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..')
RAW = 'https://raw.githubusercontent.com/leanprover/lean4/470d5ce1400764999581fd26d5d72b00d990b0f4/src/'
PIN = 'Lean 4 tag v4.35.0-rc3, commit 470d5ce1400764999581fd26d5d72b00d990b0f4.'

specs = [
 ('lean4-470d5ce-environment', 'kernel/environment.cpp', 'environment.cpp', 'excerpt-env.txt',
  'Kernel environment (the declaration paths: dispatch, header and value checks, extension).', [
  ('static void check_name(environment const & env, name const & n) {\n    if (env.find(n))\n        throw already_declared_exception(env, n);',
   'check_name: a name already in the environment is rejected; the only name check of the add paths (Header.fresh; no reserved-name test here).'),
  ('if (std::find(ls.begin(), ls.end(), p) != ls.end()) {',
   'check_duplicated_univ_params: each parameter must not occur again in the rest of the list (noDupParams, noDupParams_iff).'),
  ('static void check_constant_val(environment const & env, constant_val const & v, type_checker & checker) {\n    check_name(env, v.get_name());',
   'check_constant_val starts with check_name against the environment the checker was built over (checkConstVal, Header).'),
  ('expr sort = checker.check(v.get_type(), v.get_lparams());\n    checker.ensure_sort(sort, v.get_type());',
   'check_constant_val: the type is checked with the declaration\'s universe parameters and its type must be a sort through ensure_sort (Header.sort).'),
  ('void environment::add_core(constant_info const & info) {\n    m_obj = lean_environment_add(m_obj, info.to_obj_arg());',
   'add_core inserts into the constant map without a check of its own (Env.add, addAll).'),
  ('check_constant_val(*this, v.to_constant_val(), diag.get(), !d.is_unsafe());',
   'add_axiom: the header only, in safe mode unless the axiom is unsafe (addDecl, axiomD).'),
  ('if (v.is_unsafe()) {\n        /* Meta definition can be recursive.\n           So, we check the header, add, and then type check the body. */',
   'add_definition: an unsafe definition is added before its value is checked, so the value may refer to it (the unsafeS branch; Admissible checks the value in E.add (defnInfo d)).'),
  ('environment new_env = add(constant_info(d));\n        if (check) {\n            type_checker checker(new_env, diag.get(), definition_safety::unsafe);\n            check_no_metavar_no_fvar(new_env, v.get_name(), v.get_value());',
   'add_definition, unsafe: closure check and value check in the extended environment, unsafe mode (checkValue at E.add (defnInfo d), .unsafeOk).'),
  ('} else {\n        if (check) {\n            type_checker checker(*this, diag.get());\n            check_constant_val(*this, v.to_constant_val(), checker);\n            check_no_metavar_no_fvar(*this, v.get_name(), v.get_value());',
   'add_definition, safe and partial: one checker with the default (safe) mode over the old environment, header then closure of the value (the non-unsafe branch).'),
  ('check_constant_val(*this, v.to_constant_val(), checker);\n        if (!checker.is_prop(type))\n            throw theorem_type_is_not_prop(*this, v.get_name(), type);\n        check_no_metavar_no_fvar(*this, v.get_name(), val);\n        expr val_type = checker.check(val, v.get_lparams());\n        if (!checker.is_def_eq(val_type, type))',
   'add_theorem: header, is_prop of the type, closure of the value, value check, is_def_eq with the type (thmD; thm_prop, thm_value).'),
  ('opaque_val const & v = d.to_opaque_val();\n    if (check) {\n        type_checker checker(*this, diag.get());',
   'add_opaque: the checker is built in the default safe mode whatever the opaque\'s unsafe flag, so an unsafe opaque cannot use unsafe constants (opaqueD; tests/EnvDiff.lean part C).'),
  ('if (empty(vs))\n        throw kernel_exception(*this, "invalid empty mutual definition");',
   'add_mutual: an empty block is rejected, checks on or off (addMutual []).'),
  ('if (safety == definition_safety::safe)\n        throw kernel_exception(*this, "invalid mutual definition, declaration is not tagged as unsafe/partial");',
   'add_mutual: a block whose first member is safe is rejected, checks on or off.'),
  ('if (v.get_safety() != safety)',
   'add_mutual: every member has the first member\'s safety (mutualHeaders).'),
  ('if (v.get_lparams() != lparams)',
   'add_mutual: every member has the first member\'s universe parameters (mutualHeaders; BUG-14608).'),
  ('Otherwise every member but the last would be added and then overwritten.',
   'add_mutual: check_name sees only the old environment, so a repeated name inside the block needs its own check (mutualHeaders found; mutualDup_refuted).'),
  ('if (found.contains(v.get_name()))',
   'add_mutual: the block-internal duplicate check (nameIn found).'),
  ('environment new_env = *this;\n    for (definition_val const & v : vs) {\n        new_env.add_core(constant_info(v));\n    }',
   'add_mutual: every member is added before any value is checked (addAll E (ds.map defnInfo)).'),
  ('case declaration_kind::Axiom:            return add_axiom(d, check);\n    case declaration_kind::Definition:       return add_definition(d, check);\n    case declaration_kind::Theorem:          return add_theorem(d, check);\n    case declaration_kind::Opaque:           return add_opaque(d, check);\n    case declaration_kind::MutualDefinition: return add_mutual(d, check);\n    case declaration_kind::Quot:             return add_quot();\n    case declaration_kind::Inductive:        return add_inductive(d);',
   'environment::add: the dispatch; add_quot and add_inductive receive no check flag (addDecl).'),
  ('return environment(env).add(declaration(decl, true));',
   'lean_add_decl (Kernel.Environment.addDecl, addDeclCore) passes check = true.'),
  ('return environment(env).add(declaration(decl, true), false);',
   'lean_add_decl_without_checking passes check = false: no check at all on axioms, definitions, theorems and opaques (addDecl_unchecked, unchecked_overwrites).'),
 ]),
 ('lean4-470d5ce-quot', 'kernel/quot.cpp', 'quot.cpp', 'excerpt-env.txt',
  'Kernel quotient module (add_quot and check_eq_type).', [
  ('if (is_quot_initialized())\n        return *this;\n    check_eq_type(*this);',
   'add_quot: a no-op once Quot is initialized; otherwise Eq is checked first (addQuot, quot_idem).'),
  ('constant_info eq_info = env.get("Eq");\n    if (!eq_info.is_inductive())',
   'check_eq_type: Eq must exist (env.get throws) and be an inductive type (eqTypeOK, EqOK).'),
  ('if (length(eq_info.get_lparams()) != 1)',
   'check_eq_type: Eq has exactly one universe parameter.'),
  ('if (length(eq_val.get_cnstrs()) != 1)',
   'check_eq_type: Eq has exactly one constructor.'),
  ('expr expected_eq_type = lctx.mk_pi(alpha, mk_arrow(alpha, mk_arrow(alpha, mk_Prop())));\n        if (expected_eq_type != eq_info.get_type())',
   'check_eq_type: Eq.{u} : {α : Sort u} → α → α → Prop, compared with expr == (binder names and information ignored) (eqType).'),
  ('constant_info eq_refl_info = env.get(head(eq_val.get_cnstrs()));\n        level u = mk_univ_param(head(eq_refl_info.get_lparams()));',
   'check_eq_type: the constructor, whatever its name, at its own first universe parameter (eqReflType u\'; the name is not checked).'),
  ('expr expected_eq_refl_type = lctx.mk_pi({alpha, a}, mk_app(mk_constant("Eq", {u}), alpha, a, a));',
   'check_eq_type: the constructor\'s type is {α : Sort u} → (a : α) → @Eq α a a (eqReflType).'),
  ('/* The `add_core` calls below overwrite, so a name already taken would be silently replaced,\n       leaving any declaration checked against the old constant ill typed. */\n    check_name(*quot_consts::g_quot);',
   'add_quot: check_name on the four names before any add_core (quot_installs; Quot taken and Quot.ind taken in tests/EnvDiff.lean part B).'),
  ('new_env.add_core(constant_info(quot_val(*quot_consts::g_quot, {u_name}, lctx.mk_pi({alpha, r}, Sort_u), quot_kind::Type)));',
   'add_quot: Quot.{u} : {α : Sort u} → (α → α → Prop) → Sort u (quotType).'),
  ('new_env.add_core(constant_info(quot_val(*quot_consts::g_quot_mk, {u_name}, lctx.mk_pi({alpha, r, a}, quot_r), quot_kind::Mk)));',
   'add_quot: Quot.mk.{u} : {α : Sort u} → (r : α → α → Prop) → α → @Quot α r (quotMkType).'),
  ('expr sanity     = lctx.mk_pi({a, b}, mk_arrow(r_a_b, f_a_eq_f_b));',
   'add_quot: the soundness premise of Quot.lift, ∀ a b, r a b → f a = f b, at Eq.{v} (sanity).'),
  ('lctx.mk_pi({alpha, r, beta, f}, mk_arrow(sanity, mk_arrow(quot_r, beta))), quot_kind::Lift)));',
   'add_quot: Quot.lift.{u, v} (quotLiftType).'),
  ('lctx.mk_pi({alpha, r, beta}, mk_pi("mk", all_quot, lctx.mk_pi(q, beta_q))), quot_kind::Ind)));',
   'add_quot: Quot.ind.{u} (quotIndType).'),
  ('new_env.mark_quot_initialized();\n    return new_env;',
   'add_quot: the flag is set after the four constants are added (quot_installs).'),
 ]),
 ('lean4-470d5ce-type_checker_h', 'kernel/type_checker.h', 'type_checker.h', 'excerpt-env.txt',
  'Kernel type checker header (constructor defaults).', [
  ('type_checker(environment const & env, diagnostics * diag = nullptr, definition_safety ds = definition_safety::safe):type_checker(env, local_ctx(), diag, ds) {}',
   'A checker built without a safety argument is in safe mode: add_definition (safe and partial), add_theorem and add_opaque (DSafety.mode, Safety.safe).'),
 ]),
 ('lean4-470d5ce-Environment_lean', 'Lean/Environment.lean', 'Environment.lean', 'excerpt.txt',
  'Lean-side kernel environment (src/Lean/Environment.lean, outside the kernel inventory): what add_core calls. ' + PIN, [
  ('@[export lean_environment_add]\nprivate def add (env : Environment) (cinfo : ConstantInfo) : Environment :=\n  { env with constants := env.constants.insert cinfo.name cinfo }',
   'lean_environment_add is a map insert: a second constant of the same name replaces the first (Env.add; no add path relies on it, addDecl_extends).'),
  ('@[export lean_environment_find]\ndef find? (env : Environment) (n : Name) : Option ConstantInfo :=\n  /- It is safe to use `find\'` because we never overwrite imported declarations. -/',
   'environment::find reads the same map; its comment relies on no overwrite (Env.find, addDecl_preserves).'),
 ]),
]

n = 530
out = []
for sid, rel, local, fname, purpose, quotes in specs:
    qs = []
    for search, note in quotes:
        qs.append({'id': f'K{n}', 'search': search, 'note': note}); n += 1
    spec = {'source_id': sid, 'url': RAW + rel, 'local': os.path.join(SRC, local), 'kind': 'text',
            'file': fname, 'purpose': purpose, 'quotes': qs}
    p = os.path.join(ROOT, 'reports', 'env', 'spec.tmp.json')
    json.dump(spec, open(p, 'w'))
    r = subprocess.run(['python3', 'scripts/land-source.py', p], cwd=ROOT, capture_output=True, text=True)
    os.remove(p)
    if r.returncode:
        print(r.stderr); sys.exit(1)
    out += json.loads(r.stdout)
json.dump(out, open(os.path.join(ROOT, 'reports', 'env', 'receipts-pending.json'), 'w'), indent=1, ensure_ascii=False)
print(f'{len(out)} receipts, K530 to K{n - 1}')
