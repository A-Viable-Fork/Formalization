"""Land the excerpt for the nested-inductive round trip (reports/2026-10-05-nested.md) and stage
receipts K700 onward in reports/nested/receipts-pending.json.

Usage: python3 reports/nested/land.py <dir holding the fetched originals>
The original is inductive.cpp at 470d5ce (sha256 ad549d9a..., as in
trusted-base/sources/lean4-470d5ce-inductive/meta.json). K700 onward is this work's range.
Receipts already landed are reused, not landed again: K062 and K063 (the nested-elimination
bug sites), K480 (infer_type_core rejects loose bound variables) and K614 (check_constructors
type-checks each constructor type).
"""
import json, os, subprocess, sys

SRC = sys.argv[1]
ROOT = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..')
RAW = 'https://raw.githubusercontent.com/leanprover/lean4/470d5ce1400764999581fd26d5d72b00d990b0f4/src/'

specs = [
 ('lean4-470d5ce-inductive', 'kernel/inductive.cpp', 'inductive.cpp', 'excerpt-nested.txt',
  'Kernel inductive types: nested elimination (elim_nested_inductive_fn) and restoration (restore_nested).', [
  ('m_aux2nested.insert(p.second, p.first);',
   'elim_nested_inductive_result: m_aux2nested maps each auxiliary name to its nested occurrence over m_params (RestoreCtx.aux2nested; hinv).'),
  ('As.push_back(lctx.mk_local_decl(m_ngen, binding_name(e), binding_domain(e), binding_info(e)));\n            e = instantiate(binding_body(e), As.back());',
   'restore_nested: the parameters are opened as fresh free variables As, pi or lambda binders (openBinders true; As\' in restore_eliminateCtor).'),
  ('if (is_constant(t)) {\n                    if (name const * rec_name = aux_rec_name_map.find(const_name(t))) {\n                        return some_expr(mk_constant(*rec_name, const_levels(t)));',
   'restore_nested: the recursor-name map is consulted first, on a bare constant (restoreStep viaRec; recMap_breaks, the reason for hrecAux).'),
  ('expr new_t = instantiate_rev(abstract(*nested, m_params.size(), m_params.data()), As.size(), As.data());\n                        return some_expr(mk_app(new_t, args.size() - m_params.size(), args.data() + m_params.size()));',
   'restore_nested: an auxiliary application becomes the nested occurrence, m_params replaced by As, applied to the arguments after the parameters (restoreStep; restore_rewritten).'),
  ('return pi ? lctx.mk_pi(As, e) : lctx.mk_lambda(As, e);',
   'restore_nested: closed again over As, pi if the input was a pi (closeBinders isPi).'),
  ('expr replace_params(expr const & e, buffer<expr> const & As) {\n        lean_assert(m_params.size() == As.size());\n        return instantiate_rev(abstract(e, As.size(), As.data()), m_params.size(), m_params.data());',
   'replace_params: a term over the constructor\'s As re-expressed over m_params (replaceParams; the first two of the three passes).'),
  ('if (loose_bvars)\n            throw kernel_exception(m_env, sstream() << "invalid nested inductive datatype \'" << const_name(fn) << "\', nested inductive datatypes parameters cannot contain local variables.");',
   'is_nested_inductive_app: the parametric arguments Ds of a nested occurrence have no loose bound variable, else it throws (isNestedApp; the premise of the parameter round trip).'),
  ('expr Iparams = replace_params(IAs, As);',
   'replace_if_nested: the key is I Ds over m_params (nestedKey).'),
  ('if (p.first == Iparams) {\n                auxI_name = p.second;\n                break;',
   'replace_if_nested: the first table entry structurally equal to the key (find? with exprEq).'),
  ('expr auxI = mk_constant(*auxI_name, m_lvls);\n            auxI      = mk_app(auxI, As);\n            return some_expr(mk_app(auxI, args.size() - I_nparams, args.data() + I_nparams));',
   'replace_if_nested: the occurrence I Ds is becomes Iaux As is at the declaration\'s levels (replaceIfNested).'),
  ('name r = n.append_after(m_next_idx);',
   'mk_unique_name: auxiliary type names end in _<idx>, so never in .rec (why hrecAux holds for recursors too).'),
  ('return replace(e, [&](expr const & e, unsigned) { return replace_if_nested(lctx, As, e); });',
   'replace_all_nested: top-down replace with replace_if_nested; a rewritten node is not descended into (replaceM).'),
  ('params.push_back(lctx.mk_local_decl(m_ngen, binding_name(type), binding_domain(type), binding_info(type)));\n            type = instantiate(binding_body(type), params.back());',
   'get_params: nparams pi binders opened as fresh free variables, else it throws (openBinders false).'),
  ('cnstr_type = get_params(cnstr_type, d_nparams, lctx, As);\n                lean_assert(As.size() == d_nparams);\n                expr new_cnstr_type = replace_all_nested(lctx, As, cnstr_type);\n                new_cnstr_type = lctx.mk_pi(As, new_cnstr_type);',
   'elimination loop: each constructor type is opened over fresh As, its nested occurrences replaced, closed over As (eliminateCtor).'),
  ('old_rec_names.push_back(mk_rec_name(ind_name));\n            name new_rec_name = mk_rec_name(main_name).append_after(next_idx);',
   'mk_aux_rec_name_map: the map\'s keys are X.rec for auxiliary X (hrecAux holds for recursor restoration).'),
  ('expr new_type = res.restore_nested(cnstr_info.get_type(), aux_env);',
   'add_inductive: constructor types are restored with the default, empty recursor-name map (hrecAux holds trivially for constructor types).'),
 ]),
]

n = 700
out = []
for sid, rel, local, fname, purpose, quotes in specs:
    qs = []
    for search, note in quotes:
        qs.append({'id': f'K{n}', 'search': search, 'note': note}); n += 1
    spec = {'source_id': sid, 'url': RAW + rel, 'local': os.path.join(SRC, local), 'kind': 'text',
            'file': fname, 'purpose': purpose, 'quotes': qs}
    p = os.path.join(ROOT, 'reports', 'nested', 'spec.tmp.json')
    json.dump(spec, open(p, 'w'))
    r = subprocess.run(['python3', 'scripts/land-source.py', p], cwd=ROOT, capture_output=True, text=True)
    os.remove(p)
    if r.returncode:
        print(r.stderr); sys.exit(1)
    out += json.loads(r.stdout)
json.dump(out, open(os.path.join(ROOT, 'reports', 'nested', 'receipts-pending.json'), 'w'), indent=1, ensure_ascii=False)
print(f'{len(out)} receipts, K700 to K{n - 1}')
