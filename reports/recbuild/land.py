"""Land the excerpts for the recursor construction of inductive.cpp (reports/2026-10-05-recbuild.md)
and stage receipts K650 onward in reports/recbuild/receipts-pending.json.

Usage: python3 reports/recbuild/land.py <dir holding the fetched originals>
The originals are the files at 470d5ce: src/kernel/inductive.cpp (sha256 ad549d9a…c7d6),
src/kernel/expr.cpp (cb02c189…c592) and src/Lean/Expr.lean (b9a91d9d…169c), each equal to the
original already recorded in the source's meta.json. New excerpt files are written
(excerpt-recbuild.txt) so that earlier receipts keep their offsets. Receipts already landed are
reused, not landed again: K256, K257 (the gates), K345, K346 (comp_rhs, recursor_val), K363
(infer_fvar), K384, K385 (the checker and name generator of add_inductive_fn), K425
(mk_binding), K600, K602, K604, K607 to K611 (mk_local_decl_for, the parameter walk,
is_valid_ind_app, has_ind_occ, is_rec_argument).
"""
import json, os, subprocess, sys

SRC = sys.argv[1]
ROOT = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..')
RAW = 'https://raw.githubusercontent.com/leanprover/lean4/470d5ce1400764999581fd26d5d72b00d990b0f4/src/'

specs = [
 ('lean4-470d5ce-inductive', 'kernel/inductive.cpp', 'inductive.cpp', 'excerpt-recbuild.txt',
  'Kernel inductive declarations: the recursor construction (init_elim_level, mk_rec_infos, mk_rec_rules, declare_recursors).', [
  ('name mk_rec_name(name const & I) {\n    return I + name("rec");',
   'mk_rec_name: the recursor of I is I.rec (recName).'),
  ('expr mk_local_decl(name const & n, expr const & t, binder_info const & bi = binder_info()) {\n        return m_lctx.mk_local_decl(m_ngen, n, consume_type_annotations(t), bi);',
   'mk_local_decl: a fresh free variable from m_ngen whose type has its annotations consumed (mkLocal, cta).'),
  ('if (elim_only_at_universe_zero()) {\n            m_elim_level = mk_level_zero();\n        } else {\n            name u("u");\n            int i = 1;\n            while (std::find(m_lparams.begin(), m_lparams.end(), u) != m_lparams.end()) {\n                u = name("u").append_after(i);',
   'init_elim_level: zero when the gate says Prop only, else the first of u, u_1, u_2, … not among the parameters (elimLevel, elimName, specElim_gate).'),
  ('for (unsigned i = m_nparams; i < all_args.size(); i++)\n            indices.push_back(all_args[i]);\n        return *r;',
   'get_I_indices: the arguments after the parameters, and the type found by is_valid_ind_app (getIIndices).'),
  ('expr idx = mk_local_decl_for(t);\n                    info.m_indices.push_back(idx);',
   'mk_rec_infos, first loop: the parameters substituted, a fresh variable per index, whnf at every step (typeWalk).'),
  ('info.m_major = mk_local_decl("t", mk_app(mk_app(m_ind_cnsts[d_idx], m_params), info.m_indices));\n            expr C_ty = mk_sort(m_elim_level);\n            C_ty      = mk_pi(info.m_major, C_ty);\n            C_ty      = mk_pi(info.m_indices, C_ty);',
   'mk_rec_infos: the major premise I params indices and the motive Π indices (t : I params indices), Sort elim (mkInfo, motiveTy).'),
  ('expr C_app      = mk_app(m_rec_infos[it_idx].m_C, it_indices);\n                expr intro_app  = mk_app(mk_app(mk_constant(cnstr_name, m_levels), m_params), b_u);\n                C_app = mk_app(C_app, intro_app);',
   'mk_rec_infos: the minor premise concludes motive_j res (c params fields), j the constructor\'s own type (mkMinor, minorTy).'),
  ('expr u_app  = mk_app(u_i, xs);\n                    C_app = mk_app(C_app, u_app);\n                    expr v_i_ty = mk_pi(xs, C_app);',
   'mk_rec_infos: one inductive hypothesis per recursive field, Π xs, motive_k is (u xs), over u\'s whnf telescope (mkIHs, ihTy).'),
  ('expr minor_ty   = mk_pi(b_u, mk_pi(v, C_app));',
   'mk_rec_infos: the minor premise binds the fields, then the hypotheses (mkMinor, minorTy).'),
  ('if (is_param(m_elim_level))\n            return levels(m_elim_level, m_levels);',
   'get_rec_levels: the elimination level first when it is a parameter (recLevels).'),
  ('return names(param_id(m_elim_level), m_lparams);',
   'get_rec_lparams: the elimination parameter first (recLParams).'),
  ('for (unsigned i = 0; i < m_ind_types.size(); i++)\n            ms.append(m_rec_infos[i].m_minors);',
   'collect_minor_premises: the minor premises of all types, in type order (mkMinorsAll, D.ctors).'),
  ('rec_app         = mk_app(mk_app(mk_app(mk_app(mk_app(rec_app, m_params), Cs), minors), it_indices), mk_app(u_i, xs));\n                v.push_back(mk_lambda(xs, rec_app));',
   'mk_rec_rules: the recursive call fun xs => I_k.rec params Cs minors is (u xs) (mkRecArg, ihVal).'),
  ('expr e_app    = mk_app(mk_app(minors[minor_idx], b_u), v);',
   'mk_rec_rules: the minor premise applied to the fields and the recursive calls (mkRule, ruleRhs).'),
  ('rules.push_back(recursor_rule(constructor_name(cnstr), b_u.size(), comp_rhs));\n            minor_idx++;',
   'mk_rec_rules: one rule per constructor with its number of fields; the minor index advances (mkRules, rules_shape).'),
  ('expr C_app            = mk_app(mk_app(info.m_C, info.m_indices), info.m_major);\n            expr rec_ty           = mk_pi(info.m_major, C_app);\n            rec_ty                = mk_pi(info.m_indices, rec_ty);\n            rec_ty                = mk_pi(minors, rec_ty);\n            rec_ty                = mk_pi(Cs, rec_ty);\n            rec_ty                = mk_pi(m_params, rec_ty);\n            rec_ty                = infer_implicit(rec_ty, true /* strict */);',
   'declare_recursors: the recursor type Π params Cs minors indices (t : I params indices), C indices t; infer_implicit changes binder information only (declRecs, recTy).'),
  ('m_env.check_name(rec_name);\n            m_env.add_core(constant_info(recursor_val(rec_name, rec_lparams, rec_ty, all,',
   'declare_recursors: the recursor is installed with add_core after check_name (declRecs; TB-K-ENV).'),
  ('init_elim_level();\n        init_K_target();\n        mk_rec_infos();\n        declare_recursors();\n        check_recursors();',
   'add_inductive_fn: the order of the phases; check_recursors re-checks what declare_recursors installed (build).'),
  ('`add_core` installs a recursor and its computation rules without re-checking them.',
   'check_recursors: the defensive re-check of the generated recursor types and rules (residual of TB-K-RECBUILD).'),
  ('expr new_rec_type      = res.restore_nested(rec_info.get_type(), aux_env, aux_rec_name_map);',
   'add_inductive: for nested declarations the recursors of the auxiliary declaration are restored afterwards (not covered: TB-K-INDUCTIVE\'s restoration floor).'),
 ]),
 ('lean4-470d5ce-expr', 'kernel/expr.cpp', 'expr.cpp', 'excerpt-recbuild.txt',
  'Kernel terms (infer_implicit).', [
  ('} else if (has_loose_bvars_in_domain(new_body, 0, strict)) {\n            return update_binding(t, binding_domain(t), new_body, mk_implicit_binder_info());',
   'infer_implicit changes only binder information, which the term mirror does not carry.'),
 ]),
 ('lean4-470d5ce-Expr_lean', 'Lean/Expr.lean', 'Expr.lean', 'excerpt-recbuild.txt',
  'Lean-side terms (consume_type_annotations, exported to the kernel).', [
  ('@[export lean_expr_consume_type_annotations]\npartial def consumeTypeAnnotations (e : Expr) : Expr :=\n  if e.isOptParam || e.isAutoParam then\n    consumeTypeAnnotations e.appFn!.appArg!\n  else if e.isOutParam || e.isSemiOutParam then\n    consumeTypeAnnotations e.appArg!\n  else\n    e',
   'consume_type_annotations strips optParam _ _, autoParam _ _, outParam _ and semiOutParam _ at the head (cta).'),
 ]),
]

n = 650
out = []
for sid, rel, local, fname, purpose, quotes in specs:
    qs = []
    for search, note in quotes:
        qs.append({'id': f'K{n}', 'search': search, 'note': note}); n += 1
    spec = {'source_id': sid, 'url': RAW + rel, 'local': os.path.join(SRC, local), 'kind': 'text',
            'file': fname, 'purpose': purpose, 'quotes': qs}
    p = os.path.join(ROOT, 'reports', 'recbuild', 'spec.tmp.json')
    json.dump(spec, open(p, 'w'))
    r = subprocess.run(['python3', 'scripts/land-source.py', p], cwd=ROOT, capture_output=True, text=True)
    os.remove(p)
    if r.returncode:
        print(r.stderr); sys.exit(1)
    out += json.loads(r.stdout)
json.dump(out, open(os.path.join(ROOT, 'reports', 'recbuild', 'receipts-pending.json'), 'w'), indent=1, ensure_ascii=False)
print(f'{len(out)} receipts, K650 to K{n - 1}')
