"""Land the excerpts for the typing rules of infer_type_core (reports/2026-10-04-infer.md) and stage
receipts K460 onward in reports/infer/receipts-pending.json.

Usage: python3 reports/infer/land.py <dir holding the fetched originals>
The originals are the files at 470d5ce. type_checker.cpp, type_checker.h, instantiate.cpp and
local_ctx.cpp have the git blob hashes of trusted-base/kernel-inventory.json; library/
elab_environment.cpp and Lean/Expr.lean are outside src/kernel. Receipts already landed are
reused, not landed again: K057, K058, K080, K147 to K155, K273, K363 to K367, K409, K424, K425.
"""
import json, os, subprocess, sys

SRC = sys.argv[1]
ROOT = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..')
RAW = 'https://raw.githubusercontent.com/leanprover/lean4/470d5ce1400764999581fd26d5d72b00d990b0f4/src/'
PIN = 'Lean 4 tag v4.35.0-rc3, commit 470d5ce1400764999581fd26d5d72b00d990b0f4.'

specs = [
 ('lean4-470d5ce-type_checker', 'kernel/type_checker.cpp', 'type_checker.cpp', 'excerpt-infer.txt',
  'Kernel type checker (the typing rules of infer_type_core).', [
  ('expr type_checker::ensure_pi_core(expr e, expr const & s) {\n    if (is_pi(e))\n        return e;\n    auto new_e = whnf(e);\n    if (is_pi(new_e)) {\n        return new_e;\n    } else {\n        throw function_expected_exception(env(), m_lctx, s);',
   'ensure_pi_core: the term itself if it is a Pi, else its whnf if that is, else a throw (ensurePi).'),
  ('void type_checker::check_level(level const & l) {\n    if (m_lparams) {\n        if (auto n2 = get_undef_param(l, *m_lparams))',
   'check_level: only when the checker has level parameters, no parameter outside them (checkLevel, undefParam).'),
  ('if (!infer_only) {\n        if (info.is_unsafe() && m_definition_safety != definition_safety::unsafe) {',
   'infer_constant: the unsafe check runs only in checking mode (safetyOK; constCheck against constOnly).'),
  ('if (info.is_definition() && info.to_definition_val().get_safety() == definition_safety::partial && m_definition_safety == definition_safety::safe) {',
   'infer_constant: the partial check, checking mode only (safetyOK).'),
  ('for (level const & l : ls) {\n            check_level(l);\n        }',
   'infer_constant: check_level on every level, checking mode only (constCheck).'),
  ('if (!infer_only) {\n            ensure_sort_core(infer_type_core(d, infer_only), d);\n        }',
   'infer_lambda: the binder domain must have a sort as type, checking mode only (lamStepCheck against lamStepOnly).'),
  ('expr t1 = ensure_sort_core(infer_type_core(d, infer_only), d);',
   'infer_pi: the domain is inferred and ensure_sort-ed in both modes, because its level is needed (piStep has no mode condition).'),
  ('e = instantiate_rev(e, fvars.size(), fvars.data());\n    expr s  = ensure_sort_core(infer_type_core(e, infer_only), e);\n    level r = sort_level(s);\n    unsigned i = fvars.size();\n    while (i > 0) {\n        --i;\n        r = mk_imax(us[i], r);\n    }\n    return mk_sort(r);',
   'infer_pi: Sort of mk_imax folded from the last domain level out over the codomain level (piEnd, us.foldr mkImax l; pi_imax_example).'),
  ('return is_const(get_app_fn(e), *g_eager_reduce) && get_app_num_args(e) == 2;',
   'is_eager_reduce: eagerReduce applied to two arguments (isEagerReduce).'),
  ('if (!infer_only) {\n        expr f_type = ensure_pi_core(infer_type_core(app_fn(e), infer_only), e);\n        expr a_type = infer_type_core(app_arg(e), infer_only);\n        expr d_type = binding_domain(f_type);',
   'infer_app, checking path: the function type through ensure_pi, the argument inferred (appCheck).'),
  ('} else if (!is_def_eq(a_type, d_type)) {\n            throw app_type_mismatch_exception(env(), m_lctx, e, f_type, a_type);\n        }\n        return instantiate(binding_body(f_type), app_arg(e));',
   'infer_app, checking path: the argument type is_def_eq to the domain, the result the body instantiated with the argument (appCheck, app_check_iff).'),
  ('expr f_type    = infer_type_core(f, true);\n        unsigned j        = 0;\n        unsigned nargs    = args.size();\n        for (unsigned i = 0; i < nargs; i++) {\n            if (is_pi(f_type)) {\n                f_type = binding_body(f_type);\n            } else {\n                f_type = instantiate_rev(f_type, i-j, args.data()+j);\n                f_type = ensure_pi_core(f_type, e);\n                f_type = binding_body(f_type);\n                j = i;\n            }\n        }\n        return instantiate_rev(f_type, nargs-j, args.data()+j);',
   'infer_app, infer-only path: one pass over the spine, the arguments never inferred, the codomain instantiated in batches (appLoop, appOnlyType; appOnly_snoc).'),
  ('if (!infer_only) {\n            ensure_sort_core(infer_type_core(type, infer_only), type);\n            expr val_type = infer_type_core(val, infer_only);\n            if (!is_def_eq(val_type, type)) {',
   'infer_let: the declared type has a sort as type and the value type is_def_eq to it, checking mode only (letStepCheck).'),
  ('r = cheap_beta_reduce(r); // use `cheap_beta_reduce` (to try) to reduce number of dependencies\n    return m_lctx.mk_pi(fvars, r, true);',
   'infer_let: mk_pi with remove_dead_let, so a let the type does not use is dropped (letEnd, let_type).'),
  ('if (v > std::numeric_limits<unsigned>::max())\n        return false;',
   'to_proj_idx: the field index must fit in 32 bits (the premise idx < 2^32 of Derive.proj).'),
  ('expr type = whnf(infer_type_core(proj_expr(e), infer_only));',
   'infer_proj: the projected term is inferred in the current mode and its type whnf-ed (Derive.proj).'),
  ('if (I_name != proj_sname(e))\n        throw invalid_proj_exception(env(), m_lctx, e);',
   'infer_proj: the head constant must be the projection structure (I = s).'),
  ('if (length(I_val.get_cnstrs()) != 1 || args.size() != I_val.get_nparams() + I_val.get_nindices())',
   'infer_proj: one constructor, and all parameters and indices applied (ind.ctors = [k], the length premise).'),
  ('expr r = instantiate_type_lparams(c_info, const_levels(I));\n    for (unsigned i = 0; i < I_val.get_nparams(); i++) {\n        lean_assert(i < args.size());\n        r = whnf(r);\n        if (!is_pi(r)) throw invalid_proj_exception(env(), m_lctx, e);\n        r = instantiate(binding_body(r), args[i]);\n    }',
   'infer_proj: the constructor type at the structure levels, instantiated with the parameters (paramsLoop).'),
  ('if (has_loose_bvars(binding_body(r))) {\n            if (is_prop_type && !is_prop(binding_domain(r)))\n                throw invalid_proj_exception(env(), m_lctx, e);\n            r = instantiate(binding_body(r), mk_proj(I_name, i, proj_expr(e)));\n        } else {\n            r = binding_body(r);\n        }',
   'infer_proj: a dependent earlier field is replaced by its projection, and out of a proof it must be a proof (fieldsDep, fieldsNonDep; proj_example).'),
  ('r = whnf(r);\n    if (!is_pi(r)) throw invalid_proj_exception(env(), m_lctx, e);\n    r = binding_domain(r);',
   'infer_proj: the answer is the domain of the remaining Pi (Derive.proj, proj_inv).'),
  ('if (has_loose_bvars(e))\n        throw kernel_exception(env(), "type checker does not support loose bound variables, replace them with free variables before invoking it");',
   'infer_type_core: a term with a loose bound variable is rejected at entry (the range premise of every non-atomic rule).'),
  ('case expr_kind::Lit:      r = infer_lit(e); break;\n    case expr_kind::MData:    r = infer_type_core(mdata_expr(e), infer_only); break;\n    case expr_kind::Proj:     r = infer_proj(e, infer_only); break;\n    case expr_kind::FVar:     r = infer_fvar(e);  break;',
   'The dispatch: literals, metadata (transparent, same mode), projections, free variables (lit, mdata, proj, fvar).'),
  ('case expr_kind::Sort:\n        if (!infer_only) check_level(sort_level(e));\n        r = mk_sort(mk_succ(sort_level(e)));\n        break;',
   'Sort l : Sort (succ l); check_level only in checking mode (sortCheck against sortOnly).'),
  ('case expr_kind::Const:    r = infer_constant(e, infer_only);       break;\n    case expr_kind::Lambda:   r = infer_lambda(e, infer_only);         break;\n    case expr_kind::Pi:       r = infer_pi(e, infer_only);             break;\n    case expr_kind::App:      r = infer_app(e, infer_only);            break;\n    case expr_kind::Let:      r = infer_let(e, infer_only);            break;',
   'The dispatch: constants, lambdas, Pis, applications and lets, the mode passed down (const, lam, pi, app, letIn).'),
  ('expr type_checker::infer_type(expr const & e) {\n    return infer_type_core(e, true);\n}',
   'infer_type is the infer-only mode (is_prop, proof irrelevance and the inductive module call it).'),
  ('expr type_checker::check_ignore_undefined_universes(expr const & e) {\n    flet<names const *> updt(m_lparams, nullptr);\n    return infer_type_core(e, false);',
   'check_ignore_undefined_universes: checking mode with no level parameters, so check_level passes (Checker.lparams = none).'),
 ]),
 ('lean4-470d5ce-type_checker_h', 'kernel/type_checker.h', 'type_checker.h', 'excerpt-infer.txt',
  'Kernel type checker header (entry points).', [
  ('expr check(expr const & t) { return check_ignore_undefined_universes(t); }',
   'check(e) with no level parameters is check_ignore_undefined_universes (what Lean.Kernel.check reaches).'),
  ('type_checker(environment const & env, local_ctx const & lctx, diagnostics * diag = nullptr, definition_safety ds = definition_safety::safe);',
   'A checker built from an environment and a local context defaults to definition_safety::safe (Checker.safety in tests/InferDiff.lean).'),
 ]),
 ('lean4-470d5ce-elab_environment', 'library/elab_environment.cpp', 'elab_environment.cpp', 'excerpt.txt',
  'Elaborator environment bindings (src/library, outside the kernel inventory): the kernel entry points Lean code can call. ' + PIN, [
  ('return type_checker(env.to_kernel_env(), local_ctx(lctx)).check(expr(a)).steal();',
   'Lean.Kernel.check builds a fresh checker over the given context and calls check(e): checking mode, no level parameters, safe (tests/InferDiff.lean).'),
  ('return lean_box(type_checker(env.to_kernel_env(), local_ctx(lctx)).is_def_eq(expr(a), expr(b)));',
   'Lean.Kernel.isDefEq: a fresh checker, is_def_eq; the oracle of the differential test and its probe of the infer-only path through proof irrelevance.'),
  ('return type_checker(env.to_kernel_env(), local_ctx(lctx)).whnf(expr(a)).steal();',
   'Lean.Kernel.whnf: a fresh checker, whnf; the oracle of the differential test.'),
 ]),
 ('lean4-470d5ce-Expr_lean', 'Lean/Expr.lean', 'Expr.lean', 'excerpt-infer.txt',
  'Lean-side expression definitions: the literal types that lit_type exports.', [
  ('def Literal.type : Literal → Expr\n  | .natVal _ => mkConst `Nat\n  | .strVal _ => mkConst `String',
   'lit_type: Nat for a Nat literal, String for a string literal (natType; string literals are not modelled).'),
  ('@[export lean_lit_type]\ndef Literal.typeEx : Literal → Expr := Literal.type',
   'The C++ lit_type calls this export.'),
 ]),
]

n = 460
out = []
for sid, rel, local, fname, purpose, quotes in specs:
    qs = []
    for search, note in quotes:
        qs.append({'id': f'K{n}', 'search': search, 'note': note}); n += 1
    spec = {'source_id': sid, 'url': RAW + rel, 'local': os.path.join(SRC, local), 'kind': 'text',
            'file': fname, 'purpose': purpose, 'quotes': qs}
    p = os.path.join(ROOT, 'reports', 'infer', 'spec.tmp.json')
    json.dump(spec, open(p, 'w'))
    r = subprocess.run(['python3', 'scripts/land-source.py', p], cwd=ROOT, capture_output=True, text=True)
    os.remove(p)
    if r.returncode:
        print(r.stderr); sys.exit(1)
    out += json.loads(r.stdout)
json.dump(out, open(os.path.join(ROOT, 'reports', 'infer', 'receipts-pending.json'), 'w'), indent=1, ensure_ascii=False)
print(f'{len(out)} receipts, K460 to K{n - 1}')
