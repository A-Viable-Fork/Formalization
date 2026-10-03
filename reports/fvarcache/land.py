"""Land the excerpts for the fresh-name and cache-lifetime reading (reports/2026-10-03-fvar-cache.md)
and stage receipts K360 onward in reports/fvarcache/receipts-pending.json.

Usage: python3 reports/fvarcache/land.py <dir holding the fetched originals>
The originals are the files at 470d5ce (git blob hashes checked against
trusted-base/kernel-inventory.json where listed; util/name_generator.* are outside it).
"""
import json, os, subprocess, sys

SRC = sys.argv[1]
ROOT = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..')
RAW = 'https://raw.githubusercontent.com/leanprover/lean4/470d5ce1400764999581fd26d5d72b00d990b0f4/src/'
PIN = 'Lean 4 tag v4.35.0-rc3, commit 470d5ce1400764999581fd26d5d72b00d990b0f4.'

specs = [
 ('lean4-470d5ce-type_checker', 'kernel/type_checker.cpp', 'type_checker.cpp', 'excerpt-fvarcache.txt',
  'Kernel type checker (fresh names and cache lifetime).', [
  ('type_checker::state::state(environment const & env):\n    m_env(env), m_ngen(*g_kernel_fresh) {}',
   'Every type_checker::state starts its generator at the same prefix, index 0: every checker draws _kernel_fresh.0, .1, ... (kernelName).'),
  ('g_kernel_fresh = new name("_kernel_fresh");', 'The prefix is the one-component name _kernel_fresh (kernelFresh).'),
  ('register_name_generator_prefix(*g_kernel_fresh);', 'The prefix is registered once, at initialization.'),
  ('if (optional<local_decl> decl = m_lctx.find_local_decl(e)) {\n        return decl->get_type();\n    } else {\n        throw kernel_exception(env(), "unknown free variable");',
   'infer_fvar: the context check, reached only on a cache miss (findType; unscoped_stale).'),
  ('expr fvar = m_lctx.mk_local_decl(m_st->m_ngen, binding_name(e), d, binding_info(e));\n        fvars.push_back(fvar);\n        e = binding_body(e);\n    }\n    expr r = infer_type_core(instantiate_rev(e, fvars.size(), fvars.data()), infer_only);\n    r = cheap_beta_reduce(r);\n    return m_lctx.mk_pi(fvars, r);',
   'infer_lambda: one name drawn per binder from the state generator, the body opened with instantiate_rev, the result abstracted (Op.push; scoped_open).'),
  ('us.push_back(sort_level(t1));\n        expr fvar  = m_lctx.mk_local_decl(m_st->m_ngen, binding_name(e), d, binding_info(e));',
   'infer_pi: the same, after the domain is checked (Op.push).'),
  ('expr fvar = m_lctx.mk_local_decl(m_st->m_ngen, let_name(e), type, val);',
   'infer_let: a let declaration carries its value (Decl.val).'),
  ('m_st->m_infer_type[infer_only].insert(mk_pair(e, r));',
   'The inference cache is written with the answer computed in the current context and never cleared while the state lives (step, query).'),
  ('subst.push_back(m_lctx.mk_local_decl(m_st->m_ngen, binding_name(s), *var_s_type, binding_info(s)));',
   'is_def_eq_binding draws names from the same generator.'),
  ('fvars.push_back(m_lctx.mk_local_decl(m_st->m_ngen, binding_name(it), d, binding_info(it)));',
   'eta_expand draws names from the same generator.'),
  ('type_checker::type_checker(environment const & env, local_ctx const & lctx, diagnostics * diag, definition_safety ds):\n    m_st_owner(true), m_st(new state(env))',
   'A checker built from an environment owns a new state: new caches, generator restarted (init).'),
 ]),
 ('lean4-470d5ce-type_checker_h', 'kernel/type_checker.h', 'type_checker.h', 'excerpt-fvarcache.txt',
  'Kernel type checker header (fresh names and cache lifetime).', [
  ('name_generator            m_ngen;\n        infer_cache               m_infer_type[2];',
   'The generator and the two inference caches live in the state, together (St.next, St.cache).'),
  ('state *                   m_st;\n    diagnostics *             m_diag;\n    local_ctx                 m_lctx;',
   'The local context belongs to the checker object, not to the state (St.lctx).'),
  ('// The following two constructor are used only by the old compiler and should be deleted with it\n    type_checker(state & st, local_ctx const & lctx, definition_safety ds = definition_safety::safe);',
   'The only way to share a state between checkers; not used by the kernel paths (assumed: no two checkers share a state; restart_stale).'),
 ]),
 ('lean4-470d5ce-local_ctx_h', 'kernel/local_ctx.h', 'local_ctx.h', 'excerpt.txt',
  'Kernel local context header. ' + PIN, [
  ('expr mk_local_decl(name_generator & g, name const & un, expr const & type, binder_info bi = mk_binder_info()) {\n        return mk_local_decl(g.next(), un, type, bi).mk_ref();',
   'A free variable is named by g.next() (Op.push).'),
  ('expr mk_local_decl(name_generator & g, name const & un, expr const & type, expr const & value) {\n        return mk_local_decl(g.next(), un, type, value).mk_ref();',
   'The let form, likewise.'),
 ]),
 ('lean4-470d5ce-name_generator', 'util/name_generator.cpp', 'util_name_generator.cpp', 'excerpt.txt',
  'Name generator (src/util, outside the kernel inventory). ' + PIN, [
  ('name_generator::name_generator(name const & prefix):m_prefix(prefix), m_next_idx(0) {',
   'A generator starts at index 0 (nameAt).'),
  ('name name_generator::next() {\n    if (m_next_idx == std::numeric_limits<unsigned>::max()) {\n        // avoid overflow\n        m_prefix   = name(m_prefix, m_next_idx);\n        m_next_idx = 0;\n    }\n    name r(m_prefix, m_next_idx);\n    m_next_idx++;\n    return r;',
   'next(): prefix.idx, with the rollover at UINT_MAX (next; nameAt_injective).'),
  ('void register_name_generator_prefix(name const & n) {\n    lean_assert(!g_ngen_prefixes->contains(n));',
   'Prefix uniqueness is a debug assertion only; the four kernel prefixes are distinct strings (kernel_ne_ind, kernel_ne_nested).'),
  ('g_tmp_prefix    = new name("_uniq");', 'The default prefix, used by quot.cpp, which builds no checker.'),
 ]),
 ('lean4-470d5ce-name_generator_h', 'util/name_generator.h', 'util_name_generator.h', 'excerpt.txt',
  'Name generator header (src/util, outside the kernel inventory). ' + PIN, [
  ('If the initial prefix is independent of all other names in the system, then all generated names are unique.',
   'The design contract: names are unique given an independent prefix (nameAt_injective, nameAt_ne_of_not_prefix).'),
 ]),
 ('lean4-470d5ce-environment', 'kernel/environment.cpp', 'environment.cpp', 'excerpt-fvarcache.txt',
  'Kernel environment (checker lifetime per declaration).', [
  ('} else {\n        if (check) {\n            type_checker checker(*this, diag.get());\n            check_constant_val(*this, v.to_constant_val(), checker);',
   'A safe definition: one checker for type and value; the value draws after the type (tests/FVarCacheDiff.lean).'),
  ('environment new_env = add(constant_info(d));\n        if (check) {\n            type_checker checker(new_env, diag.get(), definition_safety::unsafe);',
   'An unsafe definition: a second checker for the value; its names restart at _kernel_fresh.0.'),
  ('check_constant_val(*this, v.to_constant_val(), checker);\n        if (!checker.is_prop(type))',
   'A theorem: is_prop infers the type again with infer_only, through the other inference cache.'),
 ]),
 ('lean4-470d5ce-inductive', 'kernel/inductive.cpp', 'inductive.cpp', 'excerpt-fvarcache.txt',
  'Kernel inductive declarations (checkers built per call).', [
  ('type_checker tc() { return type_checker(m_env, m_lctx, m_diag, m_is_unsafe ? definition_safety::unsafe : definition_safety::safe); }',
   'Every call builds a new checker, with new caches, over the module context holding the _ind_fresh parameters (init Γ0).'),
  ('m_env(env), m_ngen(*g_ind_fresh)', 'The module draws its own names from _ind_fresh.'),
  ('g_ind_fresh      = new name("_ind_fresh");', 'The prefix (indFresh).'),
  ('g_nested_fresh   = new name("_nested_fresh");', 'The nested-elimination prefix (nestedFresh).'),
 ]),
 ('lean4-470d5ce-expr_maps_h', 'kernel/expr_maps.h', 'expr_maps.h', 'excerpt.txt',
  'Kernel term maps. ' + PIN, [
  ('using expr_map = typename lean::unordered_map<expr, T, expr_hash, std::equal_to<expr>>;',
   'The caches compare keys with operator== on expr.'),
 ]),
 ('lean4-470d5ce-expr_eq_fn_h', 'kernel/expr_eq_fn.h', 'expr_eq_fn.h', 'excerpt.txt',
  'Kernel term equality header. ' + PIN, [
  ('inline bool operator==(expr const & a, expr const & b) { return is_equal(a, b); }',
   'operator== is is_equal, equality up to binder names and information (TB-K-EXPRDATA): cache keys are compared up to those; the mirror has neither.'),
 ]),
]

n = 360
out = []
for sid, rel, local, fname, purpose, quotes in specs:
    qs = []
    for search, note in quotes:
        qs.append({'id': f'K{n}', 'search': search, 'note': note}); n += 1
    spec = {'source_id': sid, 'url': RAW + rel, 'local': os.path.join(SRC, local), 'kind': 'text',
            'file': fname, 'purpose': purpose, 'quotes': qs}
    p = os.path.join(ROOT, 'reports', 'fvarcache', 'spec.tmp.json')
    json.dump(spec, open(p, 'w'))
    r = subprocess.run(['python3', 'scripts/land-source.py', p], cwd=ROOT, capture_output=True, text=True)
    os.remove(p)
    if r.returncode:
        print(r.stderr); sys.exit(1)
    out += json.loads(r.stdout)
json.dump(out, open(os.path.join(ROOT, 'reports', 'fvarcache', 'receipts-pending.json'), 'w'), indent=1, ensure_ascii=False)
print(f'{len(out)} receipts, K360 to K{n - 1}')
