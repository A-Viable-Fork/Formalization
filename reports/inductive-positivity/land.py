"""Land the excerpts for the declaration-time checks of inductive.cpp (reports/2026-10-05-inductive-positivity.md)
and stage receipts K600 onward in reports/inductive-positivity/receipts-pending.json.

Usage: python3 reports/inductive-positivity/land.py <dir holding the fetched originals>
The originals are inductive.cpp and type_checker.h at 470d5ce, with the git blob hashes of
trusted-base/kernel-inventory.json (438f92d, 0625c7c). K600 onward is this work's range (K530 to
K567 are another worker's). Receipts already landed are reused, not landed again: K255
(the field-universe gate), K258 (check_uniform_ind_occs), and the ensure_sort_core receipt of
TB-K-PROP.
"""
import json, os, subprocess, sys

SRC = sys.argv[1]
ROOT = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..')
RAW = 'https://raw.githubusercontent.com/leanprover/lean4/470d5ce1400764999581fd26d5d72b00d990b0f4/src/'

specs = [
 ('lean4-470d5ce-inductive', 'kernel/inductive.cpp', 'inductive.cpp', 'excerpt-positivity.txt',
  'Kernel inductive declarations: check_inductive_types, is_valid_ind_app, has_ind_occ, is_rec_argument, check_positivity, check_constructors.', [
  ('return m_lctx.mk_local_decl(m_ngen, binding_name(t), consume_type_annotations(binding_domain(t)), binding_info(t));',
   'mk_local_decl_for: a fresh local from the name generator, its type the domain with type annotations consumed (mkLocal, Oracles.fresh, Oracles.annot).'),
  ('m_env.check_name(ind_type.get_name());\n            m_env.check_name(mk_rec_name(ind_type.get_name()));\n            check_no_metavar_no_fvar(m_env, ind_type.get_name(), type);\n            tc().check(type, m_lparams);',
   'check_inductive_types: check_name of the type and its recursor, no free variable, the type checks (checkType).'),
  ('type = whnf(type);\n            while (is_pi(type)) {\n                if (i < m_nparams) {\n                    if (first) {\n                        expr param = mk_local_decl_for(type);\n                        m_params.push_back(param);',
   'check_inductive_types: whnf before the loop; the first type\'s leading binders create the parameters (typeLoop, ParamsMade).'),
  ('if (!is_def_eq(binding_domain(type), get_param_type(i)))\n                            throw kernel_exception(m_env, "parameters of all inductive datatypes must match");\n                        type = instantiate(binding_body(type), m_params[i]);',
   'check_inductive_types: a later type\'s leading binders are is_def_eq to the parameters and replaced by them (ParamsMatch).'),
  ('expr local = mk_local_decl_for(type);\n                    type = instantiate(binding_body(type), local);\n                    m_nindices.back()++;\n                }\n                type = whnf(type);',
   'check_inductive_types: further binders are indices; whnf after every step (Indices).'),
  ('if (i != m_nparams)\n                throw kernel_exception(m_env, "number of parameters mismatch in inductive datatype declaration");\n\n            type = tc().ensure_sort(type);',
   'check_inductive_types: exactly nparams parameter binders, then ensure_sort of the end (checkType).'),
  ('} else if (!is_equivalent(sort_level(type), m_result_level)) {\n                throw kernel_exception(m_env, "mutually inductive types must live in the same universe");',
   'check_inductive_types: a later type\'s level is_equivalent to the first\'s (isEquivalentK; checkInductiveTypes_sound through isEquivalentK_sound).'),
  ('if (I != m_ind_cnsts[i] || args.size() != m_nparams + m_nindices[i])\n            return false;\n        for (unsigned i = 0; i < m_nparams; i++) {\n            if (m_params[i] != args[i])\n                return false;\n        }',
   'is_valid_ind_app(t, i): the head is the type\'s constant at the declaration\'s levels, nparams + nindices arguments, the first nparams the parameters (validIndAppAt, ValidIndAppAt).'),
  ('for (unsigned i = m_nparams; i < args.size(); i++) {\n            if (has_ind_occ(args[i]))\n                return false;\n        }',
   'is_valid_ind_app(t, i): no index mentions a type of the block, lean4#2125 (indexOcc_rejected).'),
  ('for (unsigned i = 0; i < m_ind_types.size(); i++) {\n            if (is_valid_ind_app(t, i))\n                return optional<unsigned>(i);\n        }',
   'is_valid_ind_app(t): the first type of which t is a valid application (validIndApp, findIdx).'),
  ('std::any_of(m_ind_cnsts.begin(), m_ind_cnsts.end(),\n                        [&](expr const & c) { return const_name(e) == const_name(c); });',
   'is_ind_occ: a constant named like a type of the block, levels ignored (hasIndOcc, OccAt.const).'),
  ('t = whnf(t);\n        while (is_pi(t)) {\n            expr local = mk_local_decl_for(t);\n            t = whnf(instantiate(binding_body(t), local));\n        }\n        return is_valid_ind_app(t);',
   'is_rec_argument: open the whnf telescope, answer is_valid_ind_app of its end (isRecArg, isRecArg_sound).'),
  ('t = whnf(t);\n        if (!has_ind_occ(t)) {\n            // nonrecursive argument\n        } else if (is_pi(t)) {\n            if (has_ind_occ(binding_domain(t)))',
   'check_positivity: whnf first; no occurrence accepts; a Pi rejects an occurrence in its domain (checkPos, StrictlyPositive).'),
  ('check_positivity(instantiate(binding_body(t), local), cnstr_name, arg_idx);\n        } else if (is_valid_ind_app(t)) {\n            // recursive argument\n        } else {',
   'check_positivity: recurse into the opened body; otherwise only a valid application of a block type (checkPos_iff).'),
  ('expr t = constructor_type(cnstr);\n                m_env.check_name(n);\n                check_no_metavar_no_fvar(m_env, n, t);\n                tc().check(t, m_lparams);\n                unsigned i = 0;\n                while (is_pi(t)) {',
   'check_constructors: check_name, no free variable, the type checks, then a syntactic binder loop with no whnf (checkCtor, ctorLoop; noFVarCheck_refuted).'),
  ('if (!is_def_eq(binding_domain(t), get_param_type(i)))\n                            throw kernel_exception(m_env, sstream() << "arg #" << (i + 1) << " of \'" << n << "\' "\n                                                   << "does not match inductive datatypes parameters\'");\n                        t = instantiate(binding_body(t), m_params[i]);',
   'check_constructors: the first nparams domains is_def_eq to the parameter types, the parameter substituted (ParamsTele).'),
  ('expr s = tc().ensure_type(binding_domain(t));',
   'check_constructors: each field domain through ensure_type (ensureType, FieldsTele).'),
  ('if (!m_is_unsafe)\n                            check_positivity(binding_domain(t), n, i);',
   'check_constructors: positivity of each field unless the declaration is unsafe (FieldsTele).'),
  ('if (!is_valid_ind_app(t, idx))\n                    throw kernel_exception(m_env, sstream() << "invalid return type for \'" << n << "\'");',
   'check_constructors: the end, not whnf-ed, is a valid application of the constructor\'s own type (checkCtor_sound; PId (T a) is rejected in the test).'),
  ('check_inductive_types();\n        declare_inductive_types();\n        check_constructors();',
   'add_inductive_fn: the types are checked, declared, then the constructors checked (checkDecl; the test\'s axioms for the constructor phase).'),
 ]),
 ('lean4-470d5ce-type_checker_h', 'kernel/type_checker.h', 'type_checker.h', 'excerpt-positivity.txt',
  'Kernel type checker header (ensure_type).', [
  ('expr ensure_type(expr const & e) { return ensure_sort(infer(e), e); }',
   'ensure_type: ensure_sort of the inferred type, infer-only (ensureType).'),
 ]),
]

n = 600
out = []
for sid, rel, local, fname, purpose, quotes in specs:
    qs = []
    for search, note in quotes:
        qs.append({'id': f'K{n}', 'search': search, 'note': note}); n += 1
    spec = {'source_id': sid, 'url': RAW + rel, 'local': os.path.join(SRC, local), 'kind': 'text',
            'file': fname, 'purpose': purpose, 'quotes': qs}
    p = os.path.join(ROOT, 'reports', 'inductive-positivity', 'spec.tmp.json')
    json.dump(spec, open(p, 'w'))
    r = subprocess.run(['python3', 'scripts/land-source.py', p], cwd=ROOT, capture_output=True, text=True)
    os.remove(p)
    if r.returncode:
        print(r.stderr); sys.exit(1)
    out += json.loads(r.stdout)
json.dump(out, open(os.path.join(ROOT, 'reports', 'inductive-positivity', 'receipts-pending.json'), 'w'), indent=1, ensure_ascii=False)
print(f'{len(out)} receipts, K600 to K{n - 1}')
