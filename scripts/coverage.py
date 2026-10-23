#!/usr/bin/env python3
# Role: kernel coverage map. One row per C++ function in src/kernel at the pinned commit, with its
#   trusted-base node, verification status, bug history, exercise count, mirrorability and target
#   score; a ranked target list and its robustness under reweighting.
# Contract: `python3 scripts/coverage.py` writes trusted-base/coverage.json; `--check` fails (exit 1)
#   if that file is stale. Inputs: trusted-base/kernel-inventory.json (pin, paths, git blob hashes),
#   trusted-base/{receipts,bugs,nodes}.js (read through node), the kernel source at the pin (fetched
#   from GitHub raw into ~/.cache/formalization/kernel-src/<commit>/ (shared by every clone and by the gate's temporary copies; safe because each file is checked) and refused unless every file's git blob hash
#   matches the inventory), reports/coverage/cg-counts.tsv and kernel-symbols.tsv (exercise), and the
#   hand annotations below (mirrors, tests, bug sites, mirrorability overrides).
#   `--trace` regenerates the two exercise files: it exports the closure of every declaration in the
#   closed library, replays it through leanchecker under callgrind, and lists the kernel's symbols.
#   It needs the pinned toolchain, valgrind, and a built library (lake build); about a minute.
# Determinism: no timestamps; rows sorted by file and line; floats rounded to 4 places.
import argparse, hashlib, json, math, os, re, statistics, subprocess, sys, urllib.request
from collections import defaultdict

ROOT = os.path.normpath(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..'))
OUT = os.path.join(ROOT, 'trusted-base', 'coverage.json')
TRACE = os.path.join(ROOT, 'reports', 'coverage')
TOOLCHAIN_DIR = os.path.expanduser('~/.elan/toolchains/leanprover--lean4---v4.35.0-rc3')

# ---------------------------------------------------------------------------------------------
# Hand annotations. Each key is (file, qualified name) or (file, qualified name, start line) for
# overloads. A key that matches no function is an error, so the tables cannot rot silently.

# Proved: the function is mirrored in the closed library and a theorem in a proved node's `lean`
# list is about the mirror. The evidence is the node's residual and its report (each group names
# the node). "component" means the mirror exists and the listed theorems are stated over it, with
# no theorem of its own. A function whose mirror takes part of its logic as an oracle, or leaves a
# branch out, says so in PROVED_NOTE; a function mirrored only in one branch is left to TESTS.
def _t(mod, *names): return [f'Formalization.Kernel.{mod}.{n}' for n in names]

PROVED = {
    # TB-K-LEVEL, TB-K-LEVELGEQ, TB-K-LEVELNORM
    ('level.cpp', 'normalizes_to_zero'): _t('Level', 'normalizesToZero_iff'),
    ('level.cpp', 'is_not_zero'): _t('Level', 'isNotZero_iff'),
    ('level.cpp', 'is_norm_lt'): _t('LevelGeq', 'normLt_irrefl', 'normLt_trans', 'normLt_total'),
    ('level.cpp', 'normalize'): _t('LevelGeq', 'eval_normalize') + _t('LevelNormalize', 'eval_normalizeK', 'normalize_sort_indep'),
    ('level.cpp', 'is_geq_core'): _t('LevelGeq', 'isGeq_sound'),
    ('level.cpp', 'is_geq'): _t('LevelGeq', 'isGeq_sound'),
    ('level.cpp', 'is_equivalent'): _t('LevelNormalize', 'isEquivalent_sound', 'isEquivalentK_sound'),
    ('level.cpp', 'mk_max', 81): _t('LevelGeq', 'eval_normalize') + _t('LevelData', 'mkMaxC_kernel'),
    ('level.cpp', 'mk_max', 429): _t('LevelGeq', 'eval_normalize'),
    ('level.cpp', 'mk_imax'): _t('LevelGeq', 'eval_normalize') + _t('LevelData', 'mkImaxC_kernel'),
    ('level.cpp', 'mk_succ', 446): _t('LevelGeq', 'eval_normalize'),
    ('level.cpp', 'to_offset'): _t('LevelGeq', 'eval_normalize'),
    ('level.cpp', 'is_explicit'): _t('LevelGeq', 'eval_normalize'),
    ('level.cpp', 'push_max_args'): _t('LevelGeq', 'eval_normalize'),
    # TB-K-LEVELDATA
    ('level.cpp', 'lean_level_mk_data'): _t('LevelData', 'dHash_mkData', 'dHasMVar_mkData', 'dHasParam_mkData', 'dDepth_mkData', 'mkData_lt', 'panics_iff'),
    ('level.cpp', 'level::hash'): _t('LevelData', 'dHash_mkData'),
    ('level.cpp', 'get_depth'): _t('LevelData', 'depth_data'),
    ('level.cpp', 'has_param', 41): _t('LevelData', 'hasParam_data', 'occParam_iff', 'hpK_sound'),
    ('level.cpp', 'has_mvar', 42): _t('LevelData', 'hasMVar_data'),
    ('level.cpp', 'operator=='): _t('LevelData', 'levelEq_iff', 'eqK_iff', 'eqK_ofLevel'),
    ('level.cpp', 'is_lt'): _t('LevelData', 'isLt_irrefl', 'isLt_trans', 'isLt_total', 'isLtList_irrefl', 'isLtList_trans', 'isLtList_total', 'isLtK_strictTotal'),
    # TB-K-LEVELINST
    ('level.cpp', 'instantiate'): _t('LevelInst', 'eval_instantiate', 'eval_instantiateK') + _t('LevelData', 'eval_instantiate_data'),
    ('level.cpp', 'replace_level_fn::apply'): _t('LevelInst', 'eval_instantiate', 'eval_instantiateK'),
    ('level.h', 'replace'): _t('LevelInst', 'eval_instantiate'),
    ('level.cpp', 'update_succ'): _t('LevelInst', 'eval_instantiateK'),
    ('level.cpp', 'update_max'): _t('LevelInst', 'eval_instantiateK'),
    # TB-K-EXPRDATA
    ('expr.cpp', 'lean_expr_mk_data'): _t('ExprData', 'dHash_mkData', 'dDepth_mkData', 'dHasFVar_mkData', 'dHasExprMVar_mkData', 'dHasLevelMVar_mkData', 'dHasLevelParam_mkData', 'dRange_mkData', 'panics_iff'),
    ('expr.cpp', 'lean_expr_mk_app_data'): _t('ExprData', 'dHash_mkAppData', 'dDepth_mkAppData', 'dRange_mkAppData', 'dHasFVar_mkAppData', 'dHasExprMVar_mkAppData', 'dHasLevelMVar_mkAppData', 'dHasLevelParam_mkAppData'),
    ('expr.cpp', 'get_approx_depth'): _t('ExprData', 'dDepth_mkAppData'),
    ('expr.cpp', 'get_bvar_range'): _t('ExprData', 'dRange_mkAppData'),
    ('expr.cpp', 'hash_core'): _t('ExprData', 'hashSound_data'),
    ('expr.cpp', 'has_fvar_core'): _t('ExprData', 'hasFVar_data', 'occFVar_iff'),
    ('expr.cpp', 'has_expr_mvar_core'): _t('ExprData', 'hasExprMVar_data', 'occMVar_iff'),
    ('expr.cpp', 'has_univ_mvar_core'): _t('ExprData', 'hasLevelMVar_data', 'hasLevelMVar_exact'),
    ('expr.cpp', 'has_univ_param'): _t('ExprData', 'hasLevelParam_data', 'hasLevelParam_exact'),
    ('expr.cpp', 'get_loose_bvar_range'): _t('ExprData', 'range_data', 'lbr_spec'),
    ('expr.h', 'get_data'): _t('ExprData', 'hasFVar_data', 'range_data', 'depth_data'),
    ('expr.h', 'hash'): _t('ExprData', 'hashSound_data'),
    ('expr.h', 'has_fvar'): _t('ExprData', 'hasFVar_data', 'occFVar_iff'),
    ('expr.h', 'has_expr_mvar'): _t('ExprData', 'hasExprMVar_data', 'occMVar_iff'),
    ('expr.h', 'has_univ_mvar'): _t('ExprData', 'hasLevelMVar_data', 'hasLevelMVar_exact'),
    ('expr.h', 'has_mvar'): _t('ExprData', 'hasExprMVar_data', 'hasLevelMVar_data'),
    ('expr.h', 'has_loose_bvars'): _t('ExprData', 'range_data', 'lbr_spec'),
    ('expr_eq_fn.cpp', 'expr_eq_fn::apply'): _t('ExprData', 'isEqual_iff', 'isBiEqual_iff', 'hashSound_data'),
    ('expr_eq_fn.cpp', 'is_equal'): _t('ExprData', 'isEqual_iff'),
    ('expr_eq_fn.cpp', 'is_bi_equal'): _t('ExprData', 'isBiEqual_iff'),
    ('environment.cpp', 'check_no_metavar_no_fvar'): _t('ExprData', 'checkNoMVarNoFVar_iff', 'check_subterm', 'check_instantiateRevFV') + _t('Env', 'closedOK_iff'),
    ('environment.cpp', 'check_no_metavar'): _t('ExprData', 'checkNoMVarNoFVar_iff') + _t('Env', 'closedOK_iff'),
    ('environment.cpp', 'check_no_fvar'): _t('ExprData', 'checkNoMVarNoFVar_iff') + _t('Env', 'closedOK_iff'),
    # TB-K-DEBRUIJN
    ('replace_fn.cpp', 'replace_rec_fn::apply'): _t('DeBruijn', 'instantiate_eq', 'lift_eq', 'lower_eq', 'abstract_eq'),
    ('replace_fn.cpp', 'replace'): _t('DeBruijn', 'instantiate_eq'),
    ('instantiate.cpp', 'instantiate'): _t('DeBruijn', 'instantiate_eq', 'instantiate_zero', 'upN_add', 'range_instantiate', 'instantiate1_eq_instantiate'),
    ('instantiate.cpp', 'instantiate_rev'): _t('DeBruijn', 'instantiateRev_eq', 'instantiateRev_eq_instantiate', 'instantiateRev_abstract', 'abstract_instantiateRev', 'range_instantiateRev_closed'),
    ('abstract.cpp', 'abstract'): _t('DeBruijn', 'abstract_eq', 'instantiateRev_abstract', 'abstract_instantiateRev', 'range_abstract'),
    ('expr.cpp', 'has_loose_bvar'): _t('DeBruijn', 'hasLooseBVar_iff'),
    ('expr.cpp', 'lower_loose_bvars'): _t('DeBruijn', 'lower_eq', 'lower_lift', 'range_lower', 'lower_eq_instantiate'),
    ('expr.cpp', 'lift_loose_bvars'): _t('DeBruijn', 'lift_eq', 'liftLoose_eq', 'lift_lift', 'range_lift') + _t('ExprData', 'liftLoose_of_lbr'),
    ('expr.cpp', 'mk_rev_app', 216): _t('DeBruijn', 'mkRevApp_eq'),
    ('expr.cpp', 'get_app_rev_args'): _t('DeBruijn', 'getAppRevArgs_mkAppN'),
    ('instantiate.cpp', 'is_head_beta'): _t('DeBruijn', 'headBetaStep_lams'),
    ('instantiate.cpp', 'apply_beta_rec'): _t('DeBruijn', 'applyBeta_eq_betaStep'),
    ('instantiate.cpp', 'apply_beta'): _t('DeBruijn', 'applyBeta_eq_betaStep'),
    ('instantiate.cpp', 'head_beta_reduce'): _t('DeBruijn', 'headBetaStep_lams'),
    ('instantiate.cpp', 'cheap_beta_reduce'): _t('DeBruijn', 'cheapBeta_sound'),
    # TB-K-RECREDUCE
    ('inductive.h', 'inductive_reduce_rec'): _t('RecReduce', 'reduceRec_eq_some_iff', 'reduceRec_fires', 'reduceRec_ctorApp', 'fieldsOf_append', 'prepMajor_cases'),
    ('inductive.h', 'to_cnstr_when_K'): _t('RecReduce', 'kStep_spec', 'kStep_gate', 'reduceRec_K'),
    ('inductive.cpp', 'mk_nullary_cnstr'): _t('RecReduce', 'kStep_spec', 'reduceRec_K'),
    ('inductive.h', 'to_cnstr_when_structure'): _t('RecReduce', 'reduceRec_structEta', 'prepMajor_cases'),
    ('inductive.cpp', 'expand_eta_struct'): _t('RecReduce', 'reduceRec_structEta'),
    ('inductive.cpp', 'is_constructor_app'): _t('RecReduce', 'prepMajor_cases'),
    ('inductive.cpp', 'get_rec_rule_for'): _t('RecReduce', 'reduceRec_eq_some_iff'),
    ('inductive.cpp', 'nat_lit_to_constructor'): _t('RecReduce', 'reduceRec_lit_zero', 'reduceRec_lit_succ'),
    ('instantiate.cpp', 'instantiate_lparams'): _t('RecReduce', 'instLParams_of_noParam', 'reduceRec_eq_some_iff') + _t('Infer', 'const_iff'),
    ('expr.cpp', 'mk_app', 198): _t('RecReduce', 'reduceRec_eq_some_iff'),
    # TB-K-INFER and TB-K-ISPROP (with TB-K-FVARCACHE for the inference cache)
    ('type_checker.cpp', 'type_checker::ensure_sort_core'): _t('IsProp', 'ensureSort_eq_some_iff') + _t('Infer', 'pi_one_iff', 'isProp_iff'),
    ('type_checker.cpp', 'type_checker::ensure_sort'): _t('IsProp', 'ensureSort_eq_some_iff'),
    ('type_checker.h', 'type_checker::ensure_type'): _t('InductivePositivity', 'checkCtor_sound', 'checkInductiveTypes_sound'),
    ('type_checker.cpp', 'type_checker::ensure_pi_core'): _t('Infer', 'app_check_iff', 'app_only_iff'),
    ('type_checker.cpp', 'type_checker::check_level'): _t('Infer', 'sort_iff', 'const_iff'),
    ('level.cpp', 'get_undef_param'): _t('Infer', 'sort_iff', 'const_iff'),
    ('type_checker.cpp', 'type_checker::infer_fvar'): _t('Infer', 'fvar_iff') + _t('FVarCache', 'decl_fixed'),
    ('type_checker.cpp', 'type_checker::infer_constant'): _t('Infer', 'const_iff', 'const_check_of_only'),
    ('instantiate.cpp', 'instantiate_type_lparams'): _t('Infer', 'const_iff'),
    ('type_checker.cpp', 'type_checker::infer_lambda'): _t('Infer', 'lam_one_iff', 'derive_det', 'derive_only', 'derive_closed'),
    ('type_checker.cpp', 'type_checker::infer_pi'): _t('Infer', 'pi_one_iff', 'pi_sort', 'derive_det'),
    ('type_checker.cpp', 'is_eager_reduce'): _t('Infer', 'app_check_iff'),
    ('type_checker.cpp', 'type_checker::infer_app'): _t('Infer', 'app_check_iff', 'app_only_iff', 'app_only_type', 'appOnly_snoc', 'app_check_of_only', 'instRev_pi', 'instantiate_up'),
    ('type_checker.cpp', 'type_checker::infer_let'): _t('Infer', 'let_one_iff', 'let_type', 'derive_det'),
    ('type_checker.cpp', 'to_proj_idx'): _t('Infer', 'proj_inv') + _t('Whnf', 'reduceProjCore_eq_some_iff'),
    ('type_checker.cpp', 'type_checker::infer_proj'): _t('Infer', 'proj_inv'),
    ('type_checker.cpp', 'type_checker::infer_lit'): _t('Infer', 'lit_iff'),
    ('type_checker.cpp', 'type_checker::infer_type_core'): _t('Infer', 'inferF_sound', 'derive_det', 'derive_only', 'check_infer_only', 'derive_closed', 'mdata_iff', 'sort_iff', 'sort_check_of_only') + _t('FVarCache', 'cache_valid', 'run_eq_runNC', 'kernel_run_eq_runNC'),
    ('type_checker.cpp', 'type_checker::infer_type'): _t('Infer', 'derive_only'),
    ('type_checker.cpp', 'type_checker::check'): _t('Infer', 'derive_det', 'derive_only'),
    ('type_checker.cpp', 'type_checker::check_ignore_undefined_universes'): _t('Infer', 'derive_det', 'derive_only'),
    ('type_checker.cpp', 'type_checker::is_prop'): _t('IsProp', 'isProp_eq_some_iff', 'isProp_true_iff', 'isProp_false_iff', 'isProp_none_of_not_sort') + _t('Infer', 'isProp_iff'),
    ('local_ctx.cpp', 'local_ctx::mk_binding'): _t('Infer', 'mkBinding_one_pi', 'mkBinding_one_let') + _t('DeBruijn', 'lower_eq_instantiate'),
    # TB-K-FVARCACHE
    ('type_checker.cpp', 'type_checker::state::state'): _t('FVarCache', 'kernelName_first', 'kernel_ne_ind', 'kernel_ne_nested'),
    ('local_ctx.h', 'local_ctx::mk_local_decl'): _t('FVarCache', 'nameAt_injective', 'nameAt_prefix', 'gen_not_input', 'decl_fixed'),
    # TB-K-WHNF
    ('type_checker.cpp', 'type_checker::whnf_core'): _t('Whnf', 'core_let', 'zeta_subst', 'core_beta', 'beta_lams', 'core_iota', 'core_head', 'core_steps', 'core_normal', 'cachedCore_cases', 'cheap_ne_full', 'fns_mono'),
    ('type_checker.cpp', 'type_checker::whnf_fvar'): _t('Whnf', 'core_fvar_let'),
    ('type_checker.cpp', 'is_let_fvar'): _t('Whnf', 'core_fvar_let'),
    ('type_checker.cpp', 'type_checker::reduce_proj_core'): _t('Whnf', 'reduceProjCore_eq_some_iff', 'reduceProjCore_ctorApp', 'reduceProjCore_other'),
    ('type_checker.cpp', 'type_checker::reduce_proj'): _t('Whnf', 'reduceProj_eq_some_some'),
    ('type_checker.cpp', 'type_checker::reduce_recursor'): _t('Whnf', 'reduceRecM_sound', 'reduceRecursor_quot'),
    ('type_checker.cpp', 'type_checker::is_delta'): _t('Whnf', 'unfold_kind', 'unfold_eq_some_iff'),
    ('type_checker.cpp', 'type_checker::unfold_definition_core'): _t('Whnf', 'unfold_eq_some_iff', 'unfold_kind', 'unfold_opaque', 'unfold_defn', 'unfold_thm'),
    ('type_checker.cpp', 'type_checker::unfold_definition'): _t('Whnf', 'unfold_eq_some_iff', 'unfold_kind'),
    ('declaration.h', 'constant_info::has_value'): _t('Whnf', 'unfold_kind'),
    ('instantiate.cpp', 'instantiate_value_lparams'): _t('Whnf', 'instantiateValue_eq'),
    ('quot.h', 'quot_reduce_rec'): _t('Whnf', 'quotReduce_eq_some_iff', 'reduceRecursor_quot'),
    ('type_checker.cpp', 'type_checker::whnf'): _t('Whnf', 'whnf_nf', 'fns_mono', 'reduceNatM_sound'),
    # TB-K-NATLIT
    ('type_checker.cpp', 'type_checker::reduce_nat'): _t('NatLit', 'reduceNat_val', 'reduceNat_fires', 'reduceNat_bounded', 'reduceNat_abort', 'postFix_rejects'),
    ('type_checker.cpp', 'type_checker::reduce_bin_nat_op'): _t('NatLit', 'reduceNat_val', 'reduceNat_bounded', 'natMul_canon'),
    ('type_checker.cpp', 'type_checker::reduce_pow'): _t('NatLit', 'reduceNat_val', 'reduceNat_bounded'),
    ('type_checker.cpp', 'type_checker::reduce_shiftLeft'): _t('NatLit', 'reduceNat_val', 'reduceNat_bounded', 'shiftLeft_overshoot', 'postFix_rejects'),
    ('type_checker.cpp', 'type_checker::reduce_bin_nat_pred'): _t('NatLit', 'reduceNat_val'),
    ('type_checker.cpp', 'check_nat_size'): _t('NatLit', 'reduceNat_bounded', 'postFix_rejects'),
    ('type_checker.cpp', 'get_count_arg'): _t('NatLit', 'reduceNat_val', 'reduceNat_bounded'),
    ('type_checker.cpp', 'get_nat_val'): _t('NatLit', 'reduceNat_val'),
    ('type_checker.cpp', 'is_nat_lit_ext'): _t('NatLit', 'reduceNat_fires'),
    ('type_checker.cpp', 'nat_size_in_bytes'): _t('NatLit', 'reduceNat_bounded'),
    # TB-K-DEFEQRULES and TB-K-DEFEQCACHE
    ('type_checker.cpp', 'type_checker::is_def_eq', 1209): _t('DefEq', 'isDefEq_sound', 'isDefEq_deriv') + _t('DefEqCache', 'runDefEq_eq'),
    ('type_checker.cpp', 'type_checker::quick_is_def_eq'): _t('DefEq', 'isDefEq_deriv') + _t('DefEqCache', 'runDefEq_eq'),
    ('type_checker.cpp', 'type_checker::is_def_eq_binding'): _t('DefEq', 'isDefEq_deriv'),
    ('type_checker.cpp', 'type_checker::is_def_eq', 781): _t('DefEq', 'isDefEq_deriv', 'levelsEq_comm') + _t('LevelNormalize', 'isEquivalentK_sound'),
    ('type_checker.cpp', 'type_checker::is_def_eq', 789): _t('DefEq', 'isDefEq_deriv', 'levelsEq_comm') + _t('LevelNormalize', 'isEquivalentK_sound'),
    ('type_checker.cpp', 'type_checker::is_def_eq_args'): _t('DefEq', 'isDefEq_deriv'),
    ('type_checker.cpp', 'type_checker::is_def_eq_app'): _t('DefEq', 'isDefEq_deriv'),
    ('type_checker.cpp', 'type_checker::try_eta_expansion_core'): _t('DefEq', 'isDefEq_deriv', 'eta_both', 'etaWrong_refuted'),
    ('type_checker.h', 'type_checker::try_eta_expansion'): _t('DefEq', 'eta_both'),
    ('type_checker.cpp', 'type_checker::try_eta_struct_core'): _t('DefEq', 'isDefEq_deriv', 'etaStruct_both'),
    ('type_checker.h', 'type_checker::try_eta_struct'): _t('DefEq', 'etaStruct_both'),
    ('type_checker.cpp', 'type_checker::is_def_eq_proof_irrel'): _t('DefEq', 'proofIrrel_fires', 'proofIrrel_prop', 'proofIrrel_left_only'),
    ('type_checker.cpp', 'type_checker::failed_before'): _t('DefEqCache', 'lookup_storeAll', 'lookup_symm', 'lookup_storeAll_congr'),
    ('type_checker.cpp', 'type_checker::cache_failure'): _t('DefEqCache', 'lookup_storeAll'),
    ('type_checker.cpp', 'type_checker::succeeded_before'): _t('DefEqCache', 'lookup_storeAll', 'lookup_symm', 'lookup_storeAll_congr', 'fixed_order'),
    ('type_checker.cpp', 'type_checker::cache_success'): _t('DefEqCache', 'lookup_storeAll', 'fixed_order'),
    ('type_checker.cpp', 'type_checker::try_unfold_proj_app'): _t('DefEq', 'isDefEq_deriv'),
    ('type_checker.cpp', 'type_checker::lazy_delta_reduction_step'): _t('DefEq', 'lazyStepG_lt', 'lazyStepG_gt', 'lazyStepG_eq', 'lazyStep_higher', 'lazyStep_lower', 'lazyStep_same', 'lazyStepG_changed', 'changed_unfold_kind', 'changed_noValue', 'lazyStep_opaque_axiom'),
    ('declaration.cpp', 'compare'): _t('DefEq', 'cmpHints_regular', 'cmpHints_order', 'cmpHints_swap'),
    ('declaration.cpp', 'constant_info::get_hints'): _t('DefEq', 'hintsOf_thm', 'cmpHints_order'),
    ('type_checker.cpp', 'is_nat_zero'): _t('DefEq', 'isDefEq_deriv'),
    ('type_checker.cpp', 'is_nat_succ'): _t('DefEq', 'isDefEq_deriv'),
    ('type_checker.cpp', 'type_checker::is_def_eq_offset'): _t('DefEq', 'isDefEq_deriv'),
    ('type_checker.cpp', 'type_checker::lazy_delta_reduction'): _t('DefEq', 'isDefEq_deriv', 'lazyStep_opaque_axiom'),
    ('type_checker.cpp', 'type_checker::lazy_delta_proj_reduction'): _t('DefEq', 'isDefEq_deriv'),
    ('type_checker.cpp', 'type_checker::is_def_eq_unit_like'): _t('DefEq', 'isDefEq_deriv', 'unitLike_left_only'),
    ('type_checker.cpp', 'type_checker::is_def_eq_core'): _t('DefEq', 'isDefEq_sound', 'isDefEq_deriv', 'atomSame_comm', 'boolTrue_right_only'),
    # TB-K-NESTEDGUARD
    ('inductive.cpp', 'check_no_nested_aux'): _t('NestedGuard', 'checkNoNestedAux_iff', 'guardDecl_iff'),
    # TB-K-INDUNIFORM
    ('inductive.cpp', 'check_uniform_ind_occs'): _t('InductiveUniform', 'checkUniform_sound', 'checkUniform_spec', 'uniform_instantiate'),
    # TB-K-INDELIM
    ('inductive.cpp', 'add_inductive_fn::elim_only_at_universe_zero'): _t('InductiveElim', 'elimOnlyAtZero_eq_false_iff', 'largeElim_at'),
    ('inductive.cpp', 'add_inductive_fn::init_K_target'): _t('InductiveElim', 'kTarget_iff', 'kTarget_largeElim'),
    # TB-K-INDPOS
    ('inductive.cpp', 'add_inductive_fn::mk_local_decl_for'): _t('InductivePositivity', 'checkCtor_sound', 'checkInductiveTypes_sound'),
    ('inductive.cpp', 'add_inductive_fn::check_inductive_types'): _t('InductivePositivity', 'checkInductiveTypes_sound', 'mutualSorts_rejected', 'mutualEquiv_accepted'),
    ('inductive.cpp', 'add_inductive_fn::is_valid_ind_app'): _t('InductivePositivity', 'validIndAppAt_iff', 'validIndApp_some_iff', 'validIndAppAt_unique'),
    ('inductive.cpp', 'add_inductive_fn::is_ind_occ'): _t('InductivePositivity', 'hasIndOcc_iff'),
    ('inductive.cpp', 'add_inductive_fn::has_ind_occ'): _t('InductivePositivity', 'hasIndOcc_iff'),
    ('inductive.cpp', 'add_inductive_fn::is_rec_argument'): _t('InductivePositivity', 'isRecArg_sound', 'validIndAppAt_unique'),
    ('inductive.cpp', 'add_inductive_fn::check_positivity'): _t('InductivePositivity', 'checkPos_iff', 'checkPos_stable_iff', 'checkPos_mono', 'negCtor_rejected'),
    ('inductive.cpp', 'add_inductive_fn::check_constructors'): _t('InductivePositivity', 'checkCtor_sound', 'wrongParam_rejected', 'wrongResult_rejected', 'indexOcc_rejected', 'noFVarCheck_refuted') + _t('InductiveElim', 'fieldLevelOk_sound'),
    # TB-K-NESTED
    ('inductive.cpp', 'elim_nested_inductive_fn::get_params'): _t('InductiveNested', 'restore_eliminateCtor'),
    ('inductive.cpp', 'elim_nested_inductive_fn::is_nested_inductive_app'): _t('InductiveNested', 'restore_eliminateCtor', 'restore_rewritten'),
    ('inductive.cpp', 'elim_nested_inductive_fn::replace_params'): _t('InductiveNested', 'restore_rewritten'),
    ('inductive.cpp', 'elim_nested_inductive_fn::replace_if_nested'): _t('InductiveNested', 'restore_eliminateCtor', 'restore_rewritten', 'node_roundTrip'),
    ('inductive.cpp', 'elim_nested_inductive_result::restore_nested'): _t('InductiveNested', 'restore_eliminateCtor', 'restore_guarded', 'restore_rewritten', 'recMap_breaks'),
    # TB-K-RECBUILD (non-nested blocks; telescopes already in weak head normal form)
    ('inductive.cpp', 'add_inductive_fn::get_I_indices'): _t('RecBuild', 'getIIndices_op'),
    ('inductive.cpp', 'add_inductive_fn::mk_rec_infos'): _t('RecBuild', 'build_encode', 'isRecArg_spec', 'findValid_op'),
    ('inductive.cpp', 'add_inductive_fn::get_rec_levels'): _t('RecBuild', 'build_encode', 'specElim_gate'),
    ('inductive.cpp', 'add_inductive_fn::get_rec_lparams'): _t('RecBuild', 'build_encode', 'specElim_gate'),
    ('inductive.cpp', 'add_inductive_fn::collect_Cs'): _t('RecBuild', 'build_encode'),
    ('inductive.cpp', 'add_inductive_fn::collect_minor_premises'): _t('RecBuild', 'build_encode'),
    ('inductive.cpp', 'add_inductive_fn::mk_rec_rules'): _t('RecBuild', 'build_encode', 'rules_shape', 'ruleRhs_binders'),
    ('inductive.cpp', 'add_inductive_fn::declare_recursors'): _t('RecBuild', 'build_encode', 'recTy_binders', 'spec_k', 'natD_build'),
    # TB-K-ENV
    ('environment.cpp', 'check_name'): _t('Env', 'checkConstVal_iff', 'addDecl_iff', 'noName_refuted'),
    ('environment.cpp', 'environment::check_name'): _t('Env', 'checkConstVal_iff'),
    ('environment.cpp', 'check_duplicated_univ_params'): _t('Env', 'checkConstVal_iff', 'addDecl_iff'),
    ('environment.cpp', 'environment::check_duplicated_univ_params'): _t('Env', 'checkConstVal_iff'),
    ('environment.cpp', 'check_constant_val'): _t('Env', 'checkConstVal_iff', 'header_derive'),
    ('environment.cpp', 'environment::add_core'): _t('Env', 'addDecl_extends', 'addDecl_preserves', 'addDecl_finds'),
    ('environment.cpp', 'environment::add_axiom'): _t('Env', 'addDecl_iff', 'admissible_addDecl', 'addDecl_admissible'),
    ('environment.cpp', 'environment::add_definition'): _t('Env', 'addDecl_iff', 'checkValue_iff', 'admissible_addDecl', 'addDecl_admissible'),
    ('environment.cpp', 'environment::add_theorem'): _t('Env', 'addDecl_iff', 'isPropOK_iff', 'thm_prop', 'thm_value', 'thm_derive', 'noProp_refuted'),
    ('environment.cpp', 'environment::add_opaque'): _t('Env', 'addDecl_iff', 'checkValue_iff', 'closedOK_iff'),
    ('environment.cpp', 'environment::add_mutual'): _t('Env', 'addDecl_iff', 'mutualHeaders_iff', 'mutualDup_refuted'),
    ('environment.cpp', 'environment::add'): _t('Env', 'addDecl_iff', 'addDecl_induct', 'admissible_addDecl', 'addDecl_admissible', 'addDecl_extends', 'addDecl_preserves', 'addDecl_finds'),
    ('environment.cpp', 'lean_add_decl'): _t('Env', 'addDecl_iff'),
    ('environment.cpp', 'lean_add_decl_without_checking'): _t('Env', 'addDecl_unchecked', 'unchecked_overwrites'),
    ('quot.cpp', 'check_eq_type'): _t('Env', 'eqTypeOK_iff', 'quot_needs_eq'),
    ('quot.cpp', 'environment::add_quot'): _t('Env', 'addQuot_iff', 'quot_installs', 'quot_idem', 'quot_needs_eq'),
}
PROVED_NOTE = {
    ('inductive.cpp', 'add_inductive_fn::mk_rec_infos'): 'non-nested blocks; whnf assumed to return its argument (the kernel whnf is covered by tests/RecBuildDiff.lean only)',
    ('inductive.cpp', 'add_inductive_fn::declare_recursors'): 'non-nested blocks and the auxiliary declaration of a nested one; restoration of nested recursors is not covered',
    ('level.cpp', 'mk_max', 81): 'binary smart constructor, mirrored as mkMax2; it reads the cached depth, which agrees on explicit levels (mkMaxC_kernel)',
    ('level.cpp', 'mk_max', 429): 'component: list form, mirrored as mkMaxList',
    ('level.cpp', 'mk_imax'): 'mirrored as mkImax; the C++ reading of depth and operator== agrees (mkImaxC_kernel)',
    ('level.cpp', 'mk_succ', 446): 'component: mk_succ(l, k), mirrored as mkSuccN',
    ('level.cpp', 'to_offset'): 'component: mirrored as toOffset',
    ('level.cpp', 'is_explicit'): 'component: mirrored as isExplicit',
    ('level.cpp', 'push_max_args'): 'component: mirrored as maxArgs',
    ('level.cpp', 'level::hash'): 'reads the cached word through a Lean export; the hash function is a parameter',
    ('level.cpp', 'get_depth'): 'reads the cached word; exact below the panic bound 16777215',
    ('level.cpp', 'operator=='): 'name equality and is_eqp soundness assumed; any hash and depth function',
    ('level.cpp', 'is_lt'): 'both overloads; no caller in src/kernel at the pin, not reachable from a test',
    ('level.cpp', 'instantiate'): 'has_param and pointer equality as sound oracles; the real flag is exact (eval_instantiate_data)',
    ('level.cpp', 'replace_level_fn::apply'): 'component: mirrored as replace inside instantiate',
    ('level.h', 'replace'): 'component: wrapper of replace_level_fn',
    ('level.cpp', 'update_succ'): 'component of instantiate',
    ('level.cpp', 'update_max'): 'component of instantiate',
    ('expr.cpp', 'hash_core'): 'calls the computed field Expr.data of Expr.lean, which the mirror computes; the hash is a parameter',
    ('expr.cpp', 'has_fvar_core'): 'calls the computed field of Expr.lean, mirrored',
    ('expr.cpp', 'has_expr_mvar_core'): 'calls the computed field of Expr.lean, mirrored',
    ('expr.cpp', 'has_univ_mvar_core'): 'calls the computed field of Expr.lean; level flags through TB-K-LEVELDATA',
    ('expr.cpp', 'has_univ_param'): 'calls the computed field of Expr.lean; level flags through TB-K-LEVELDATA',
    ('expr.cpp', 'get_loose_bvar_range'): 'exact below the range panic bound 1048575',
    ('expr.cpp', 'get_approx_depth'): 'component of lean_expr_mk_app_data',
    ('expr.cpp', 'get_bvar_range'): 'component of lean_expr_mk_app_data',
    ('expr_eq_fn.cpp', 'expr_eq_fn::apply'): 'the pointer test and the pair cache are parameters constrained by soundness and HitSound; check_cache itself is not mirrored',
    ('environment.cpp', 'check_no_metavar'): 'component: one half of check_no_metavar_no_fvar',
    ('environment.cpp', 'check_no_fvar'): 'component: one half of check_no_metavar_no_fvar',
    ('replace_fn.cpp', 'replace_rec_fn::apply'): 'mirrored without its (pointer, offset) cache, which is assumed transparent, not proved',
    ('replace_fn.cpp', 'replace'): 'component: wrapper of replace_rec_fn, cache omitted',
    ('instantiate.cpp', 'instantiate'): 'every overload; the kernel calls it only at offset 0, and only offset 0 is tested',
    ('abstract.cpp', 'abstract'): 'both overloads; a repeated free variable binds its last occurrence',
    ('expr.cpp', 'lower_loose_bvars'): 'both overloads; a renaming only under s >= d, a compiled-out assertion (lower_needs_precondition)',
    ('expr.cpp', 'lift_loose_bvars'): 'both overloads',
    ('expr.cpp', 'mk_rev_app', 216): 'the (f, n, args) form; the two-argument-head overload is not mirrored',
    ('instantiate.cpp', 'is_head_beta'): 'component of head_beta_reduce',
    ('instantiate.cpp', 'apply_beta_rec'): 'zeta = false only; no caller in src/kernel',
    ('instantiate.cpp', 'apply_beta'): 'zeta = false only; no caller in src/kernel',
    ('instantiate.cpp', 'head_beta_reduce'): 'one round proved; no caller in src/kernel',
    ('instantiate.cpp', 'cheap_beta_reduce'): 'sound under its loose-range precondition; out-of-bounds read without it',
    ('inductive.h', 'inductive_reduce_rec'): 'whnf, infer, is_def_eq and is_prop as oracles; the string-literal branch is not mirrored',
    ('inductive.h', 'to_cnstr_when_K'): 'inference and is_def_eq as oracles; the has_expr_mvar exit cannot fire (no metavariables)',
    ('inductive.h', 'to_cnstr_when_structure'): 'is_non_rec_structure is an environment field (Env.nonRecStruct), not mirrored',
    ('inductive.cpp', 'is_constructor_app'): 'component: the environment lookup is the Env interface',
    ('instantiate.cpp', 'instantiate_lparams'): 'mirrored without its has_param_univ exits, proved identities (instLParams_of_noParam)',
    ('expr.cpp', 'mk_app', 198): 'component: mirrored as mkAppN; the other overloads are not',
    ('type_checker.cpp', 'type_checker::ensure_sort_core'): 'whnf an oracle',
    ('type_checker.cpp', 'type_checker::ensure_sort'): 'component: wrapper of ensure_sort_core',
    ('type_checker.h', 'type_checker::ensure_type'): 'component: ensure_sort of the inferred type, mirrored as ensureType over the infer oracle',
    ('type_checker.cpp', 'type_checker::ensure_pi_core'): 'component: mirrored as ensurePi, whnf an oracle; characterized as a premise of the application rules',
    ('type_checker.cpp', 'type_checker::check_level'): 'component: mirrored as checkLevel, a premise of the checking-mode rules; not reached through the API in the test',
    ('level.cpp', 'get_undef_param'): 'component: mirrored as undefParam inside checkLevel; no theorem characterizes it beyond its definition',
    ('type_checker.cpp', 'type_checker::infer_fvar'): 'the declaration lookup is the local context; one declaration per name is decl_fixed, under FVarCache\'s hypotheses',
    ('type_checker.cpp', 'type_checker::infer_constant'): 'the environment is a parameter',
    ('instantiate.cpp', 'instantiate_type_lparams'): 'after its length check; the panic is not mirrored',
    ('type_checker.cpp', 'type_checker::infer_lambda'): 'the type is characterized exactly for one binder (lam_one_iff); telescopes only through determinism, mode agreement and closure',
    ('type_checker.cpp', 'type_checker::infer_let'): 'the type is characterized exactly for one binder (let_one_iff, let_type)',
    ('type_checker.cpp', 'is_eager_reduce'): 'component; the flag is passed to the is_def_eq oracle',
    ('type_checker.cpp', 'type_checker::infer_lit'): 'Nat literals only; string literals are not modelled',
    ('type_checker.cpp', 'type_checker::infer_type_core'): 'dispatch and the loose-variable guard (Infer), the cache-first lookup (FVarCache, under Scoped and Local); metavariables and string literals not modelled',
    ('type_checker.cpp', 'type_checker::infer_type'): 'component: the infer-only entry',
    ('type_checker.cpp', 'type_checker::check'): 'component: the checking-mode entry with universe parameters',
    ('type_checker.cpp', 'type_checker::check_ignore_undefined_universes'): 'component: the checking-mode entry without universe parameters',
    ('type_checker.cpp', 'type_checker::is_prop'): 'inference and whnf as oracles',
    ('local_ctx.cpp', 'local_ctx::mk_binding'): 'characterized for one binder and for the dead-let branch; binder names and information dropped; an unknown free variable is unreachable from the rules',
    ('type_checker.cpp', 'type_checker::state::state'): 'the seeding m_ngen(*g_kernel_fresh); every checker restarts the same sequence',
    ('local_ctx.h', 'local_ctx::mk_local_decl'): 'both name-generator overloads; the context insertion itself is Lean code, modelled as a stack',
    ('type_checker.cpp', 'type_checker::whnf_core'): 'environment, local context, inference, is_def_eq, is_prop and GMP as an interface; meaning preservation, the cheap flags in the test and string literals not covered',
    ('type_checker.cpp', 'type_checker::whnf_fvar'): 'the let value comes from the local context (an oracle)',
    ('type_checker.cpp', 'is_let_fvar'): 'component: the local-context read is an oracle',
    ('type_checker.cpp', 'type_checker::reduce_recursor'): 'dispatches to the RECREDUCE and quotient mirrors',
    ('declaration.h', 'constant_info::has_value'): 'component: mirrored as Kind.hasValue',
    ('type_checker.cpp', 'type_checker::whnf'): 'reduce_nat through TB-K-NATLIT\'s mirror; meaning preservation not covered',
    ('type_checker.cpp', 'type_checker::reduce_nat'): 'GMP assumed to meet its manual (Gmp.Spec); whnf of the arguments an oracle',
    ('type_checker.cpp', 'type_checker::reduce_bin_nat_op'): 'GMP assumed to meet its manual (Gmp.Spec)',
    ('type_checker.cpp', 'type_checker::reduce_pow'): 'GMP assumed; refuses 0^(2^32) and 1^(2^32) (the exponent is checked before the base)',
    ('type_checker.cpp', 'type_checker::reduce_shiftLeft'): 'GMP assumed; the bound overshoots by up to 7 bytes (shiftLeft_overshoot)',
    ('type_checker.cpp', 'type_checker::reduce_bin_nat_pred'): 'GMP assumed (mpz_cmp)',
    ('type_checker.cpp', 'get_count_arg'): 'component of reduce_pow and reduce_shiftLeft',
    ('type_checker.cpp', 'get_nat_val'): 'component',
    ('type_checker.cpp', 'is_nat_lit_ext'): 'component',
    ('type_checker.cpp', 'nat_size_in_bytes'): 'component: the runtime size, through the mpz_size model',
    ('type_checker.cpp', 'type_checker::is_def_eq', 1209): 'with the cache layer of TB-K-DEFEQCACHE; that a true answer agrees with the typing judgment is not covered',
    ('type_checker.cpp', 'type_checker::quick_is_def_eq'): 'the cache lookup (802-804) is DEFEQCACHE\'s; Sort against Sort through is_equivalent',
    ('type_checker.cpp', 'type_checker::is_def_eq', 781): 'levels, through TB-K-LEVELNORM\'s is_equivalent',
    ('type_checker.cpp', 'type_checker::is_def_eq', 789): 'level lists',
    ('type_checker.cpp', 'type_checker::try_eta_struct_core'): 'inference and whnf as oracles',
    ('type_checker.h', 'type_checker::try_eta_expansion'): 'component: both argument orders',
    ('type_checker.h', 'type_checker::try_eta_struct'): 'component: both argument orders',
    ('type_checker.cpp', 'type_checker::is_def_eq_proof_irrel'): 'is_prop through TB-K-ISPROP on the inference oracle',
    ('type_checker.cpp', 'type_checker::failed_before'): 'cache layer only, any term type and hash; not differentially testable',
    ('type_checker.cpp', 'type_checker::cache_failure'): 'cache layer only; not differentially testable',
    ('type_checker.cpp', 'type_checker::succeeded_before'): 'cache layer only (#14806 fix); not differentially testable',
    ('type_checker.cpp', 'type_checker::cache_success'): 'cache layer only (#14806 fix); not differentially testable',
    ('type_checker.cpp', 'type_checker::lazy_delta_reduction_step'): 'is_delta and unfold_definition are TB-K-WHNF\'s mirrors',
    ('type_checker.cpp', 'is_nat_zero'): 'component of is_def_eq_offset; NatLit.lean\'s isNatZero_val is in no node list',
    ('type_checker.cpp', 'is_nat_succ'): 'component of is_def_eq_offset; NatLit.lean\'s isNatSucc_val is in no node list',
    ('type_checker.cpp', 'type_checker::is_def_eq_offset'): 'one rule of isDefEq_deriv; NatLit.lean\'s isDefEqOffset_true is in no node list',
    ('type_checker.cpp', 'type_checker::lazy_delta_reduction'): 'reduce_nat an oracle',
    ('type_checker.cpp', 'type_checker::is_def_eq_unit_like'): 'inference and whnf as oracles',
    ('type_checker.cpp', 'type_checker::is_def_eq_core'): 'whnf_core, whnf, inference and string expansion as oracles; the string-literal rule is vacuous on mirror terms',
    ('inductive.cpp', 'check_no_nested_aux'): 'with its call loop in environment::add_inductive (guardDecl)',
    ('inductive.cpp', 'check_uniform_ind_occs'): 'the for_each traversal mirrored with its callback; the whnf half of its comment is not stated',
    ('inductive.cpp', 'add_inductive_fn::elim_only_at_universe_zero'): 'over a Shape of levels and occurrence facts; the telescope walk and the inference that fill it are not mirrored',
    ('inductive.cpp', 'add_inductive_fn::init_K_target'): 'over a Shape; the field count is read from it, not from the Pi walk',
    ('inductive.cpp', 'add_inductive_fn::mk_local_decl_for'): 'component: the name generator and consume_type_annotations are oracles',
    ('inductive.cpp', 'add_inductive_fn::check_inductive_types'): 'whnf, infer, is_def_eq and tc().check as oracles; get_params reads the first type without whnf',
    ('inductive.cpp', 'add_inductive_fn::is_valid_ind_app'): 'both overloads',
    ('inductive.cpp', 'add_inductive_fn::check_positivity'): 'whnf an oracle (also run on TB-K-WHNF\'s mirror)',
    ('inductive.cpp', 'add_inductive_fn::check_constructors'): 'whnf, infer, is_def_eq, check_name and tc().check as oracles; the field-universe gate is TB-K-INDELIM\'s, is_geq TB-K-LEVELGEQ\'s',
    ('inductive.cpp', 'elim_nested_inductive_fn::get_params'): 'component of elimination',
    ('inductive.cpp', 'elim_nested_inductive_fn::replace_if_nested'): 'against the elimination loop\'s final table; that the auxiliary types are well typed (#14576) is not covered',
    ('inductive.cpp', 'elim_nested_inductive_result::restore_nested'): 'constructor types with the empty recursor-name map, auxiliary lookups as a table; recursor restoration not covered',
    ('environment.cpp', 'environment::check_name'): 'component: wrapper',
    ('environment.cpp', 'environment::check_duplicated_univ_params'): 'component: wrapper',
    ('environment.cpp', 'check_constant_val'): 'every overload; check and ensure_sort over the checker oracle',
    ('environment.cpp', 'environment::add_core'): 'component: a map insert on the Lean side (Env.add)',
    ('environment.cpp', 'environment::add'): 'both overloads; add_inductive is dispatched to an oracle (TB-K-INDUCTIVE)',
    ('environment.cpp', 'environment::add_opaque'): 'checks in safe mode whatever its unsafe flag (completeness only)',
    ('environment.cpp', 'lean_add_decl'): 'component: the exported entry',
    ('quot.cpp', 'check_eq_type'): 'does not check the constructor\'s name',
}

# Differential tests: the compiled kernel's answer is compared with a mirror's. Each function lists
# every test with its scope and a note: "function" when the function's own answer is what the test
# compares (directly, or as the answer of the entry point it is), "branch" when the test reaches it
# only through a caller or compares one path through it.
TESTS = {
    ('inductive.cpp', 'add_inductive_fn::declare_recursors'): [('tests/RecBuildDiff.lean', 'function', '3803 recursors and 5482 rules from 2600 accepted declarations and 26 Prelude types')],
    ('inductive.cpp', 'add_inductive_fn::mk_rec_rules'): [('tests/RecBuildDiff.lean', 'function', '5482 rules')],
    ('inductive.cpp', 'add_inductive_fn::check_recursors'): [('tests/RecBuildAnnotProbe.lean', 'branch', 'only the rejection of a recursor built through a non-identity outParam')],
    # Levels
    ('level.cpp', 'normalizes_to_zero'): [('tests/LevelPredDiff.lean', 'function', None), ('tests/InductiveGateDiff.lean', 'branch', 'the K and field-universe gates')],
    ('level.cpp', 'is_not_zero'): [('tests/LevelPredDiff.lean', 'function', None), ('tests/InductiveGateDiff.lean', 'branch', 'the large-elimination gate')],
    ('level.cpp', 'is_geq'): [('tests/LevelGeqDiff.lean', 'function', None), ('tests/InductiveGateDiff.lean', 'branch', 'the field-universe gate')],
    ('level.cpp', 'is_geq_core'): [('tests/LevelGeqDiff.lean', 'function', None)],
    ('level.cpp', 'normalize'): [('tests/LevelNormalizeDiff.lean', 'function', None)],
    ('level.cpp', 'is_equivalent'): [('tests/LevelNormalizeDiff.lean', 'function', None)],
    ('level.cpp', 'operator=='): [('tests/LevelDataDiff.lean', 'function', 'through lean_level_eq on 3002 pairs, two reaching the structural comparison'),
                                  ('tests/LevelNormalizeDiff.lean', 'branch', 'only on the pairs the test sends')],
    ('level.cpp', 'lean_level_mk_data'): [('tests/LevelDataDiff.lean', 'function', 'the whole data word on 3000 levels')],
    ('level.cpp', 'lean_level_eq'): [('tests/LevelDataDiff.lean', 'function', 'Level.beq against structural equality')],
    ('level.cpp', 'instantiate'): [('tests/LevelInstDiff.lean', 'function', 'through the inferred type of 1508 constant instances')],
    # Terms
    ('expr.cpp', 'lean_expr_mk_data'): [('tests/ExprDataDiff.lean', 'function', 'the whole data word on 3010 terms')],
    ('expr.cpp', 'lean_expr_mk_app_data'): [('tests/ExprDataDiff.lean', 'function', 'the whole data word of the application terms')],
    ('expr_eq_fn.cpp', 'expr_eq_fn::apply'): [('tests/ExprDataDiff.lean', 'function', 'through Expr.eqv and Expr.equal on 4050 pairs; pointer sharing not reached')],
    ('expr_eq_fn.cpp', 'lean_expr_eqv'): [('tests/ExprDataDiff.lean', 'function', None)],
    ('expr_eq_fn.cpp', 'lean_expr_equal'): [('tests/ExprDataDiff.lean', 'function', None)],
    ('environment.cpp', 'check_no_metavar_no_fvar'): [('tests/ExprDataDiff.lean', 'function', 'the closure verdict on 9030 declarations'), ('tests/EnvDiff.lean', 'branch', None)],
    ('instantiate.cpp', 'instantiate'): [('tests/DeBruijnDiff.lean', 'function', 'at offset 0, through instantiate1, Kernel.whnf and Kernel.check')],
    ('instantiate.cpp', 'lean_expr_instantiate1'): [('tests/DeBruijnDiff.lean', 'function', None)],
    ('instantiate.cpp', 'lean_expr_instantiate_core'): [('tests/DeBruijnDiff.lean', 'function', 'an exported copy of instantiate, matched to it by reading')],
    ('instantiate.cpp', 'lean_expr_instantiate'): [('tests/DeBruijnDiff.lean', 'function', None)],
    ('instantiate.cpp', 'lean_expr_instantiate_range'): [('tests/DeBruijnDiff.lean', 'function', None)],
    ('instantiate.cpp', 'lean_expr_instantiate_rev_core'): [('tests/DeBruijnDiff.lean', 'function', 'an exported copy of instantiate_rev, matched to it by reading')],
    ('instantiate.cpp', 'lean_expr_instantiate_rev'): [('tests/DeBruijnDiff.lean', 'function', None)],
    ('instantiate.cpp', 'lean_expr_instantiate_rev_range'): [('tests/DeBruijnDiff.lean', 'function', None)],
    ('abstract.cpp', 'lean_expr_abstract_core'): [('tests/DeBruijnDiff.lean', 'function', 'an exported copy of abstract, matched to it by reading')],
    ('abstract.cpp', 'lean_expr_abstract_range'): [('tests/DeBruijnDiff.lean', 'function', None)],
    ('abstract.cpp', 'lean_expr_abstract'): [('tests/DeBruijnDiff.lean', 'function', None)],
    ('expr.cpp', 'lean_expr_has_loose_bvar'): [('tests/DeBruijnDiff.lean', 'function', None)],
    ('expr.cpp', 'lean_expr_lower_loose_bvars'): [('tests/DeBruijnDiff.lean', 'function', 'returns its argument when s < d')],
    ('expr.cpp', 'lean_expr_lift_loose_bvars'): [('tests/DeBruijnDiff.lean', 'function', None)],
    ('expr.cpp', 'has_loose_bvar'): [('tests/DeBruijnDiff.lean', 'function', None)],
    ('expr.cpp', 'lower_loose_bvars'): [('tests/DeBruijnDiff.lean', 'function', None)],
    ('expr.cpp', 'lift_loose_bvars'): [('tests/DeBruijnDiff.lean', 'function', None)],
    ('instantiate.cpp', 'cheap_beta_reduce'): [('tests/DeBruijnDiff.lean', 'branch', 'through Kernel.check of a lambda, 2000 cases')],
    # Inference, reduction, conversion
    ('type_checker.cpp', 'type_checker::infer_type_core'): [('tests/InferDiff.lean', 'function', 'against Kernel.check, on the kernel\'s own whnf and is_def_eq')],
    ('type_checker.cpp', 'type_checker::check'): [('tests/InferDiff.lean', 'function', None)],
    ('type_checker.cpp', 'type_checker::infer_app'): [('tests/InferDiff.lean', 'branch', None)],
    ('type_checker.cpp', 'type_checker::infer_pi'): [('tests/InferDiff.lean', 'branch', None)],
    ('type_checker.cpp', 'type_checker::infer_lambda'): [('tests/InferDiff.lean', 'branch', None)],
    ('type_checker.cpp', 'type_checker::infer_let'): [('tests/InferDiff.lean', 'branch', None)],
    ('type_checker.cpp', 'type_checker::infer_proj'): [('tests/InferDiff.lean', 'branch', None)],
    ('type_checker.cpp', 'type_checker::infer_constant'): [('tests/InferDiff.lean', 'branch', None)],
    ('type_checker.cpp', 'type_checker::infer_lit'): [('tests/NatLitDiff.lean', 'branch', 'Nat literals at the size guard'), ('tests/InferDiff.lean', 'branch', None)],
    ('type_checker.cpp', 'type_checker::is_prop'): [('tests/IsPropDiff.lean', 'function', '1530 types, through add_theorem and proof irrelevance'),
                                                    ('tests/LevelPredDiff.lean', 'branch', 'only on axioms P : Sort L')],
    ('type_checker.cpp', 'type_checker::whnf'): [('tests/WhnfDiff.lean', 'function', 'against Kernel.whnf on 1938 terms'), ('tests/DeBruijnDiff.lean', 'branch', 'closed beta redexes')],
    ('type_checker.cpp', 'type_checker::whnf_core'): [('tests/WhnfDiff.lean', 'branch', 'reached through whnf; the cheap flags not tested')],
    ('type_checker.cpp', 'type_checker::reduce_proj_core'): [('tests/WhnfDiff.lean', 'branch', None)],
    ('type_checker.cpp', 'type_checker::unfold_definition_core'): [('tests/WhnfDiff.lean', 'branch', None)],
    ('quot.h', 'quot_reduce_rec'): [('tests/WhnfDiff.lean', 'branch', None)],
    ('type_checker.cpp', 'type_checker::reduce_recursor'): [('tests/RecReduceDiff.lean', 'branch', None), ('tests/WhnfDiff.lean', 'branch', None)],
    ('inductive.h', 'inductive_reduce_rec'): [('tests/RecReduceDiff.lean', 'function', 'against Kernel.whnf on 8281 recursor applications')],
    ('inductive.h', 'to_cnstr_when_K'): [('tests/RecReduceDiff.lean', 'branch', '70 K cases')],
    ('inductive.h', 'to_cnstr_when_structure'): [('tests/RecReduceDiff.lean', 'branch', '165 structure-eta cases')],
    ('inductive.cpp', 'nat_lit_to_constructor'): [('tests/RecReduceDiff.lean', 'branch', '16 literal cases')],
    ('type_checker.cpp', 'type_checker::reduce_nat'): [('tests/NatLitDiff.lean', 'function', '13,304 rfl theorems at two limits')],
    ('type_checker.cpp', 'type_checker::reduce_bin_nat_op'): [('tests/NatLitDiff.lean', 'function', None)],
    ('type_checker.cpp', 'type_checker::reduce_pow'): [('tests/NatLitDiff.lean', 'function', None)],
    ('type_checker.cpp', 'type_checker::reduce_shiftLeft'): [('tests/NatLitDiff.lean', 'function', None)],
    ('type_checker.cpp', 'type_checker::reduce_bin_nat_pred'): [('tests/NatLitDiff.lean', 'function', None)],
    ('type_checker.cpp', 'check_nat_size'): [('tests/NatLitDiff.lean', 'function', None)],
    ('type_checker.cpp', 'type_checker::is_def_eq_offset'): [('tests/NatLitDiff.lean', 'branch', 'literal and succ offsets'), ('tests/DefEqDiff.lean', 'branch', None)],
    ('type_checker.cpp', 'type_checker::is_def_eq', 1209): [('tests/DefEqDiff.lean', 'function', 'against Kernel.isDefEq on 739 pairs (2084 in full mode)')],
    ('type_checker.cpp', 'type_checker::is_def_eq_core'): [('tests/DefEqDiff.lean', 'branch', None)],
    ('type_checker.cpp', 'type_checker::quick_is_def_eq'): [('tests/DefEqDiff.lean', 'branch', None), ('tests/LevelNormalizeDiff.lean', 'branch', 'only the Sort/Sort case')],
    ('type_checker.cpp', 'type_checker::lazy_delta_reduction_step'): [('tests/DefEqDiff.lean', 'branch', 'a lower-height mirror is not caught: the order changes the path, not the verdict')],
    ('type_checker.cpp', 'type_checker::is_def_eq_proof_irrel'): [('tests/DefEqDiff.lean', 'branch', None), ('tests/IsPropDiff.lean', 'branch', None)],
    ('type_checker.cpp', 'type_checker::try_eta_expansion_core'): [('tests/DefEqDiff.lean', 'branch', None)],
    ('local_ctx.h', 'local_ctx::mk_local_decl'): [('tests/FVarCacheDiff.lean', 'branch', 'names observed through type errors in 4572 declarations, against a predictor')],
    # Inductive declarations and the environment
    ('inductive.cpp', 'add_inductive_fn::check_constructors'): [('tests/InductivePositivityDiff.lean', 'branch', 'accept or reject through addDecl'), ('tests/InductiveGateDiff.lean', 'branch', 'the field-universe gate'), ('tests/LevelGeqDiff.lean', 'branch', 'the field-universe gate')],
    ('inductive.cpp', 'add_inductive_fn::check_positivity'): [('tests/InductivePositivityDiff.lean', 'branch', 'accept or reject through addDecl, on the kernel\'s whnf and on TB-K-WHNF\'s mirror')],
    ('inductive.cpp', 'add_inductive_fn::check_inductive_types'): [('tests/InductivePositivityDiff.lean', 'branch', None)],
    ('inductive.cpp', 'add_inductive_fn::elim_only_at_universe_zero'): [('tests/InductiveGateDiff.lean', 'branch', 'read off the recursor\'s universe parameters'), ('tests/LevelPredDiff.lean', 'branch', 'the is_not_zero shortcut and the two-constructor case')],
    ('inductive.cpp', 'add_inductive_fn::init_elim_level'): [('tests/InductiveGateDiff.lean', 'branch', 'only whether the recursor gains a universe parameter'), ('tests/LevelPredDiff.lean', 'branch', 'only whether the recursor gains a universe parameter')],
    ('inductive.cpp', 'add_inductive_fn::init_K_target'): [('tests/InductiveGateDiff.lean', 'branch', 'RecursorVal.k, 3 K targets')],
    ('inductive.cpp', 'add_inductive_fn::operator()'): [('tests/InductivePositivityDiff.lean', 'branch', 'the order types, declare, constructors only; recursor construction not mirrored')],
    ('inductive.cpp', 'check_no_nested_aux'): [('tests/NestedGuardDiff.lean', 'function', '2416 declarations, 856 reserved-prefix rejections')],
    ('inductive.cpp', 'elim_nested_inductive_result::restore_nested'): [('tests/InductiveNestedDiff.lean', 'branch', 'the round trip on 7299 constructor types; the auxiliary declaration is not observable')],
    ('inductive.cpp', 'elim_nested_inductive_fn::replace_if_nested'): [('tests/InductiveNestedDiff.lean', 'branch', 'only through the round trip')],
    ('inductive.cpp', 'environment::add_inductive'): [('tests/NestedGuardDiff.lean', 'branch', 'the reserved-name loop'), ('tests/InductivePositivityDiff.lean', 'branch', 'the positivity and constructor checks'),
                                                      ('tests/InductiveNestedDiff.lean', 'branch', 'constructor types stored unchanged'), ('tests/InductiveGateDiff.lean', 'branch', 'the universe gates')],
    ('environment.cpp', 'environment::add'): [('tests/EnvDiff.lean', 'function', 'against addDecl on 6000 non-inductive declarations and 30 targeted cases')],
    ('environment.cpp', 'lean_add_decl'): [('tests/EnvDiff.lean', 'function', None)],
    ('environment.cpp', 'environment::add_axiom'): [('tests/EnvDiff.lean', 'branch', None)],
    ('environment.cpp', 'environment::add_definition'): [('tests/EnvDiff.lean', 'branch', None)],
    ('environment.cpp', 'environment::add_theorem'): [('tests/EnvDiff.lean', 'branch', None)],
    ('environment.cpp', 'environment::add_opaque'): [('tests/EnvDiff.lean', 'branch', None)],
    ('environment.cpp', 'environment::add_mutual'): [('tests/EnvDiff.lean', 'branch', None)],
    ('quot.cpp', 'environment::add_quot'): [('tests/EnvDiff.lean', 'function', 'ten Eq variants from an empty environment')],
}

# Bug sites. Every bug in bugs.js is listed: an empty list means no function in src/kernel is the
# site (runtime, build, export). "fix" is where the pinned fix lives, "site" where the bug lived.
BUG_SITES = {
    'BUG-14576': [('inductive.cpp', 'elim_nested_inductive_fn::replace_if_nested', 'site: the auxiliary type drops the parametric arguments of a nested occurrence'),
                  ('inductive.cpp', 'check_uniform_ind_occs', 'fix (#14582, receipt K062): occurrences must be uniform before elimination')],
    'CVE-2026-72711': [('environment.cpp', 'environment::add_opaque', 'fix (receipt K061): closure check added'),
                       ('type_checker.cpp', 'type_checker::infer_type_core', 'site: the inference cache answers before the context check (receipt K080), still present'),
                       ('type_checker.cpp', 'type_checker::infer_fvar', 'site: the context check the cache bypassed')],
    'BUG-14613': [('type_checker.cpp', 'type_checker::is_prop', 'fix (receipt K058): Prop up to normalization')],
    'BUG-14616': [('inductive.cpp', 'check_no_nested_aux', 'fix (receipt K063): reserved _nested prefix'),
                  ('inductive.cpp', 'environment::add_inductive', 'call site of the fix')],
    'BUG-14806': [('type_checker.cpp', 'type_checker::cache_success', 'fix (receipt K059): canonical key order'),
                  ('type_checker.cpp', 'type_checker::succeeded_before', 'fix: lookup in canonical order'),
                  ('type_checker.cpp', 'type_checker::cache_failure', 'same keying as the success cache'),
                  ('type_checker.cpp', 'type_checker::failed_before', 'same keying as the success cache')],
    'BUG-14807': [('type_checker.cpp', 'type_checker::is_prop', 'fix (receipt K057): ensure_sort before the level test'),
                  ('inductive.h', 'to_cnstr_when_structure', 'fix #14843: the same check in the structure-eta helper')],
    'BUG-14838': [],
    'BUG-14833': [],
    'BUG-14849': [('type_checker.cpp', 'check_nat_size', 'fix (receipt K060): numeral size bound'),
                  ('type_checker.cpp', 'type_checker::reduce_bin_nat_op', 'bound applied to results'),
                  ('type_checker.cpp', 'type_checker::reduce_pow', 'bound applied before the power'),
                  ('type_checker.cpp', 'type_checker::reduce_nat', 'bound applied to literals')],
    'BUG-14607': [('inductive.cpp', 'add_inductive_fn::check_inductive_types', 'fix: check_no_metavar_no_fvar on the types (which call was added is not stated)'),
                  ('inductive.cpp', 'add_inductive_fn::check_constructors', 'fix: check_no_metavar_no_fvar on constructor fields'),
                  ('inductive.cpp', 'environment::add_inductive', 'fix: check_no_metavar_no_fvar on the declaration')],
    'BUG-14608': [('environment.cpp', 'environment::add_mutual', 'fix: universe parameters of every mutual definition checked')],
    'BUG-14609': [],
    'BUG-14615': [('inductive.cpp', 'add_inductive_fn::elim_only_at_universe_zero', 'fix: inductive predicates decided up to universe normalization')],
}
# Known gaps that are not bugs.js entries but are on the map (node TB-K-LEVELEQ).
GAPS = {
    'LEVELEQ-12747': {'cls': 'completeness', 'node': 'TB-K-LEVELEQ', 'what': 'normalize does not re-normalize mk_imax output; is_equivalent incomplete (leanprover/lean4#12747)',
                      'sites': [('level.cpp', 'normalize', 'site (receipt K095): the imax case'), ('level.cpp', 'is_equivalent', 'consequence (receipt K094)')]},
}
BUG_WEIGHT = {'soundness': 1.0, 'runtime-soundness': 1.0, 'hardening': 0.5, 'non-soundness': 0.3, 'completeness': 0.3}

# TB node of each function: first matching rule wins. A function under TB-KERNEL directly has no
# dedicated node; the report lists those groups.
NODE_RULES = [
    (r'level\.cpp', r'^(normalizes_to_zero|is_not_zero)$', 'TB-K-LEVEL'),
    (r'level\.cpp', r'^(is_geq|is_geq_core|is_norm_lt|mk_max|mk_imax|to_offset|is_explicit|mk_succ|push_max_args)$', 'TB-K-LEVELGEQ'),
    (r'level\.cpp', r'^(normalize|is_equivalent)$', 'TB-K-LEVELNORM'),
    (r'level\.(cpp|h)', r'.', 'TB-K-PROP'),
    (r'type_checker\.(cpp|h)', r'(is_prop|ensure_sort|ensure_type|is_def_eq_proof_irrel)', 'TB-K-PROP'),
    (r'type_checker\.cpp', r'(nat|reduce_pow|reduce_shiftLeft|is_def_eq_offset|string_lit|infer_lit|get_count_arg)', 'TB-K-NAT'),
    (r'type_checker\.cpp', r'reduce_recursor', 'TB-K-INDUCTIVE'),
    (r'type_checker\.(cpp|h)', r'(whnf|is_def_eq|lazy_delta|unfold|cache|_before|eta|proj|is_delta|is_let_fvar)', 'TB-K-DEFEQ'),
    (r'inductive\.cpp', r'(nat_lit_to_constructor|string_lit_to_constructor)', 'TB-K-NAT'),
    (r'inductive\.(cpp|h)', r'.', 'TB-K-INDUCTIVE'),
    (r'(environment|declaration)\.(cpp|h)', r'.', 'TB-K-ENV'),
    (r'local_ctx\.(cpp|h)', r'.', 'TB-K-DEFEQ'),
    (r'(kernel_exception\.h|trace\.(cpp|h))', r'.', None),
    (r'.', r'.', 'TB-KERNEL'),
]

# Mirrorability overrides with a one-line justification. Everything else is classified by the
# heuristic in mirrorability() from what the body touches.
MIRROR_OVERRIDE = {
    ('type_checker.cpp', 'type_checker::is_prop'): ('medium', 'one line on top of infer_type and whnf; the claim (Prop iff the sort normalizes to zero) needs only a mirror of ensure_sort on sorts, given infer as an oracle'),
    ('type_checker.cpp', 'type_checker::cache_success'): ('high', 'pure keying logic over a set: the claim (lookup is symmetric in t, s) is a lemma about hash-ordered pairs'),
    ('type_checker.cpp', 'type_checker::succeeded_before'): ('high', 'pure keying logic over a set, the dual of cache_success'),
    ('type_checker.cpp', 'type_checker::cache_failure'): ('high', 'pure keying logic over a set'),
    ('type_checker.cpp', 'type_checker::failed_before'): ('high', 'pure keying logic over a set'),
    ('type_checker.cpp', 'type_checker::reduce_bin_nat_op'): ('high', 'literal arithmetic: Nat in, Nat out; GMP is below the mirror, the size bound is a guard'),
    ('type_checker.cpp', 'type_checker::reduce_pow'): ('high', 'literal arithmetic with a size guard'),
    ('type_checker.cpp', 'type_checker::reduce_shiftLeft'): ('high', 'literal arithmetic with a size guard'),
    ('type_checker.cpp', 'type_checker::reduce_bin_nat_pred'): ('high', 'literal comparison returning Bool.true/false constants'),
    ('type_checker.cpp', 'type_checker::reduce_nat'): ('medium', 'dispatch on the head constant plus whnf of the arguments; pure given whnf as an oracle'),
    ('type_checker.cpp', 'type_checker::is_def_eq_offset'): ('medium', 'succ/literal offset comparison; pure given is_def_eq as an oracle'),
    ('type_checker.cpp', 'check_nat_size'): ('high', 'a size comparison and a throw'),
    ('inductive.cpp', 'check_uniform_ind_occs'): ('high', 'syntactic traversal of constructor types with de Bruijn offsets; no environment state beyond the declaration'),
    ('inductive.cpp', 'check_no_nested_aux'): ('high', 'syntactic name-prefix scan of an expression'),
    ('inductive.cpp', 'add_inductive_fn::check_positivity'): ('medium', 'structural recursion on Pi telescopes, but each step calls whnf and has_ind_occ on the environment under construction'),
    ('inductive.cpp', 'add_inductive_fn::elim_only_at_universe_zero'): ('medium', 'decision procedure over the constructor telescope; needs ensure_type (inference) for each field and fresh locals'),
    ('inductive.cpp', 'elim_nested_inductive_fn::replace_if_nested'): ('low', 'builds auxiliary declarations with generated names inside an environment it extends'),
    ('inductive.cpp', 'add_inductive_fn::mk_rec_infos'): ('low', 'constructs recursor types with fresh locals and inference over the extended environment'),
    ('inductive.cpp', 'add_inductive_fn::mk_rec_rules'): ('low', 'constructs recursor rules with fresh locals over the extended environment'),
    ('inductive.h', 'inductive_reduce_rec'): ('medium', 'iota reduction is pure term surgery given the recursor rule and whnf as an oracle; K and structure-eta paths add inference'),
    ('quot.h', 'quot_reduce_rec'): ('medium', 'quotient reduction is pure term surgery given whnf as an oracle'),
    ('instantiate.cpp', 'instantiate'): ('high', 'de Bruijn substitution on terms; the replace cache is semantically transparent'),
    ('instantiate.cpp', 'instantiate_rev'): ('high', 'de Bruijn substitution on terms; cache transparent'),
    ('instantiate.cpp', 'instantiate_lparams'): ('high', 'universe-parameter substitution on terms; cache transparent'),
    ('abstract.cpp', 'abstract'): ('high', 'replaces free variables by de Bruijn indices; cache transparent'),
    ('expr.cpp', 'lift_loose_bvars'): ('high', 'de Bruijn shift on terms'),
    ('expr.cpp', 'lower_loose_bvars'): ('high', 'de Bruijn shift on terms'),
    ('expr.cpp', 'has_loose_bvar'): ('high', 'pure predicate on terms'),
    ('expr_eq_fn.cpp', 'expr_eq_fn::apply'): ('high', 'structural equality modulo a transparent pointer-pair cache'),
    ('replace_fn.cpp', 'replace_rec_fn::apply'): ('high', 'generic structural map; cache keyed by (pointer, offset) is transparent for a pure callback'),
    ('type_checker.cpp', 'type_checker::infer_type_core'): ('low', 'the inference judgment itself: mutual recursion with whnf and is_def_eq, a cache keyed on terms with free variables, and the local context'),
    ('type_checker.cpp', 'type_checker::whnf_core'): ('low', 'reduction engine: caches, recursor and quotient reduction, projections, let-fvars from the local context'),
    ('type_checker.cpp', 'type_checker::is_def_eq_core'): ('low', 'the conversion check: every rule, both caches, lazy delta, and mutual recursion with whnf and inference'),
    ('type_checker.cpp', 'type_checker::lazy_delta_reduction_step'): ('low', 'unfolding heuristics over definition heights and the environment'),
    ('environment.cpp', 'environment::add_opaque'): ('medium', 'short sequence of checks; a mirror states which checks run, with the checker as an oracle'),
    ('environment.cpp', 'environment::add_mutual'): ('medium', 'short sequence of checks with a shared checker; a mirror states the order of checks'),
}

# Target units. A proof target is rarely one C++ function: a mirror takes a function with the
# helpers whose meaning its claim needs. Each unit lists its members ((file, name) matches every
# overload) and the claim a mirror and proof would make. Ranked functions not in a unit are units
# of one.
UNITS = [
    ('defeq-cache-keys', 'Definitional-equality cache keying',
     'a pair is found in the success (failure) cache iff it or its swap was stored: lookups are symmetric, the property #14806 broke',
     [('type_checker.cpp', 'type_checker::cache_success'), ('type_checker.cpp', 'type_checker::succeeded_before'),
      ('type_checker.cpp', 'type_checker::cache_failure'), ('type_checker.cpp', 'type_checker::failed_before')]),
    ('is-prop', 'is_prop and ensure_sort',
     'given inference and whnf as oracles, is_prop answers true only when the type of its argument reduces to a sort whose level is zero under every assignment (closing #14613 and #14807 at the level of this function)',
     [('type_checker.cpp', 'type_checker::is_prop'), ('type_checker.cpp', 'type_checker::ensure_sort_core'), ('type_checker.cpp', 'type_checker::ensure_sort')]),
    ('nat-literals', 'Nat literal arithmetic',
     'each GMP-backed reduction (add, sub, mul, div, mod, gcd, beq, ble, land, lor, xor, shiftLeft, shiftRight, pow) returns the literal the unary definition computes, and the size guard only rejects',
     [('type_checker.cpp', 'type_checker::reduce_nat'), ('type_checker.cpp', 'type_checker::reduce_bin_nat_op'), ('type_checker.cpp', 'type_checker::reduce_pow'),
      ('type_checker.cpp', 'type_checker::reduce_shiftLeft'), ('type_checker.cpp', 'type_checker::reduce_bin_nat_pred'), ('type_checker.cpp', 'check_nat_size'),
      ('type_checker.cpp', 'get_nat_val'), ('type_checker.cpp', 'is_nat_lit_ext'), ('type_checker.cpp', 'read_nat_size_env')]),
    ('nat-offset', 'Nat offset equality',
     'is_def_eq_offset answers true only when both sides denote the same numeral offset (succ^k t against literal n)',
     [('type_checker.cpp', 'type_checker::is_def_eq_offset'), ('type_checker.cpp', 'is_nat_zero'), ('type_checker.cpp', 'is_nat_succ')]),
    ('nested-aux-guard', 'Reserved _nested names',
     'no constant whose name carries the reserved auxiliary prefix survives check_no_nested_aux in a declared type or constructor (#14616)',
     [('inductive.cpp', 'check_no_nested_aux')]),
    ('uniform-occs', 'Uniform occurrences of inductive types',
     'after check_uniform_ind_occs, every occurrence of a type being declared is applied to exactly the declaration parameters, as de Bruijn variables at the right offsets (#14576 and #14582)',
     [('inductive.cpp', 'check_uniform_ind_occs')]),
    ('debruijn', 'De Bruijn operations',
     'instantiate, instantiate_rev, abstract, lift and lower satisfy the substitution lemmas (instantiate after abstract is the identity, lifting commutes with instantiation, loose-bvar ranges are exact) for a mirror of replace_rec_fn',
     [('instantiate.cpp', 'instantiate'), ('instantiate.cpp', 'instantiate_rev'), ('abstract.cpp', 'abstract'), ('expr.cpp', 'lift_loose_bvars'),
      ('expr.cpp', 'lower_loose_bvars'), ('expr.cpp', 'has_loose_bvar'), ('expr.cpp', 'has_loose_bvars_in_domain'), ('replace_fn.cpp', 'replace_rec_fn::apply'),
      ('replace_fn.cpp', 'replace_rec_fn::save_result'), ('replace_fn.cpp', 'replace')]),
    ('level-instantiate', 'Universe instantiation',
     'eval of instantiate(l, ps, ls) under an assignment equals eval of l under the composed assignment, reusing the proved mk_max and mk_imax facts; plus has_param flag exactness',
     [('level.cpp', 'instantiate'), ('level.cpp', 'replace_level_fn::apply'), ('level.cpp', 'for_each_level_fn::apply'), ('level.cpp', 'update_succ'),
      ('level.cpp', 'update_max'), ('level.cpp', 'get_undef_param'), ('level.cpp', 'occurs')]),
    ('expr-instantiate-lparams', 'Universe instantiation in terms',
     'instantiate_lparams replaces every universe parameter occurrence in a term by the level instantiate gives, and nothing else',
     [('instantiate.cpp', 'instantiate_lparams'), ('instantiate.cpp', 'instantiate_type_lparams'), ('instantiate.cpp', 'instantiate_value_lparams')]),
    ('expr-equality', 'Structural term equality',
     'expr_eq_fn decides structural equality of terms (with or without binder info), and its pointer-pair cache never changes an answer',
     [('expr_eq_fn.cpp', 'expr_eq_fn::apply'), ('expr_eq_fn.cpp', 'expr_eq_fn::check_cache'), ('expr_eq_fn.cpp', 'is_equal'),
      ('expr_eq_fn.cpp', 'is_bi_equal'), ('expr.cpp', 'operator==')]),
    ('app-spine', 'Application spines',
     'get_app_fn, get_app_args, get_app_rev_args and mk_app/mk_rev_app are inverse decompositions of an application spine',
     [('expr.cpp', 'get_app_fn'), ('expr.cpp', 'get_app_args'), ('expr.cpp', 'get_app_rev_args'), ('expr.cpp', 'get_app_num_args'),
      ('expr.cpp', 'get_app_args_at_most'), ('expr.cpp', 'mk_app'), ('expr.cpp', 'mk_rev_app')]),
    ('beta', 'Beta reduction helpers',
     'head_beta_reduce and cheap_beta_reduce return a beta-equivalent term (instantiate_rev on the spine)',
     [('instantiate.cpp', 'apply_beta_rec'), ('instantiate.cpp', 'apply_beta'), ('instantiate.cpp', 'head_beta_reduce'),
      ('instantiate.cpp', 'cheap_beta_reduce'), ('instantiate.cpp', 'is_head_beta')]),
    ('recursor-reduction', 'Recursor (iota) reduction',
     'given whnf, inference and is_def_eq as oracles, a recursor application reduces only by the rule of its major premise constructor, including the K and structure-eta paths',
     [('type_checker.cpp', 'type_checker::reduce_recursor'), ('inductive.h', 'inductive_reduce_rec'), ('inductive.h', 'to_cnstr_when_K'),
      ('inductive.h', 'to_cnstr_when_structure'), ('inductive.h', 'inductive_is_stuck'), ('inductive.cpp', 'get_rec_rule_for'),
      ('inductive.cpp', 'mk_nullary_cnstr'), ('inductive.cpp', 'expand_eta_struct')]),
    ('quotient', 'Quotient primitives',
     'add_quot declares exactly the four quotient constants with the expected types, and quot_reduce_rec fires only on Quot.lift/Quot.ind of Quot.mk',
     [('quot.cpp', 'check_eq_type'), ('quot.cpp', 'environment::add_quot'), ('quot.h', 'quot_reduce_rec'), ('quot.h', 'quot_is_stuck')]),
    ('declaration-paths', 'Declaration paths',
     'every add_* path runs the name, universe-parameter, closure (no fvar, no mvar) and type checks before extending the environment (the CVE-2026-72711 and #14608 class), as a mirror of the check sequence with the checker as an oracle',
     [('environment.cpp', 'environment::add_axiom'), ('environment.cpp', 'environment::add_definition'), ('environment.cpp', 'environment::add_theorem'),
      ('environment.cpp', 'environment::add_opaque'), ('environment.cpp', 'environment::add_mutual'), ('environment.cpp', 'environment::add'),
      ('environment.cpp', 'check_constant_val'), ('environment.cpp', 'check_no_metavar'), ('environment.cpp', 'check_no_fvar'),
      ('environment.cpp', 'check_no_metavar_no_fvar'), ('environment.cpp', 'check_name'), ('environment.cpp', 'check_duplicated_univ_params')]),
    ('positivity', 'Strict positivity',
     'check_positivity accepts a constructor only if every recursive occurrence is strictly positive, relative to whnf as an oracle',
     [('inductive.cpp', 'add_inductive_fn::check_positivity'), ('inductive.cpp', 'add_inductive_fn::is_valid_ind_app'), ('inductive.cpp', 'add_inductive_fn::is_ind_occ'),
      ('inductive.cpp', 'add_inductive_fn::has_ind_occ'), ('inductive.cpp', 'add_inductive_fn::is_rec_argument')]),
    ('elim-level', 'Large elimination',
     'elim_only_at_universe_zero answers false only for types that may eliminate into every universe (not an inductive predicate, or a syntactic subsingleton)',
     [('inductive.cpp', 'add_inductive_fn::elim_only_at_universe_zero'), ('inductive.cpp', 'add_inductive_fn::init_elim_level')]),
    ('nested-elimination', 'Nested inductive elimination and restoration',
     'restore_nested after elim_nested_inductive is the identity on the user-visible declarations, and the auxiliary types carry every parameter (the #14576 class)',
     [('inductive.cpp', 'elim_nested_inductive_fn::replace_if_nested'), ('inductive.cpp', 'elim_nested_inductive_fn::is_nested_inductive_app'),
      ('inductive.cpp', 'elim_nested_inductive_fn::instantiate_pi_params'), ('inductive.cpp', 'elim_nested_inductive_fn::replace_all_nested'),
      ('inductive.cpp', 'elim_nested_inductive_fn::get_params'), ('inductive.cpp', 'elim_nested_inductive_fn::operator()'),
      ('inductive.cpp', 'elim_nested_inductive_result::restore_nested'), ('inductive.cpp', 'elim_nested_inductive_result::restore_constructor_name'),
      ('inductive.cpp', 'elim_nested_inductive_result::get_nested_if_aux_constructor'), ('inductive.cpp', 'mk_aux_rec_name_map')]),
    ('projections', 'Projections',
     'reduce_proj returns the field of a constructor application and infer_proj types it by the structure constructor',
     [('type_checker.cpp', 'type_checker::reduce_proj_core'), ('type_checker.cpp', 'type_checker::reduce_proj'), ('type_checker.cpp', 'type_checker::infer_proj'),
      ('type_checker.cpp', 'to_proj_idx'), ('type_checker.cpp', 'type_checker::try_unfold_proj_app')]),
    ('eta-rules', 'Eta and unit-like rules',
     'function eta, structure eta and unit-like equality answer true only on the shapes their rules state',
     [('type_checker.cpp', 'type_checker::try_eta_expansion_core'), ('type_checker.cpp', 'type_checker::try_eta_struct_core'),
      ('type_checker.cpp', 'type_checker::is_def_eq_unit_like'), ('type_checker.cpp', 'type_checker::eta_expand')]),
    ('lazy-delta', 'Lazy delta unfolding',
     'unfolding by reducibility height only ever replaces a constant by its instantiated value (a refinement of delta, whatever the heuristic chooses)',
     [('type_checker.cpp', 'type_checker::lazy_delta_reduction_step'), ('type_checker.cpp', 'type_checker::lazy_delta_reduction'),
      ('type_checker.cpp', 'type_checker::lazy_delta_proj_reduction'), ('type_checker.cpp', 'type_checker::unfold_definition_core'),
      ('type_checker.cpp', 'type_checker::unfold_definition'), ('type_checker.cpp', 'type_checker::is_delta'), ('declaration.cpp', 'compare')]),
    ('fvar-inference', 'Free-variable inference and its cache',
     'infer_fvar returns the declared type from the local context, and the inference cache entry for a free variable agrees with it (the CVE-2026-72711 shape, K080)',
     [('type_checker.cpp', 'type_checker::infer_fvar')]),
    ('expr-update', 'Term rebuilding',
     'each update_* returns the node rebuilt from the new children, and the original node when they are pointer-equal; let_nondep and get_dummy build what they name',
     [('expr.cpp', n) for n in ('update_mdata', 'update_proj', 'update_app', 'update_binding', 'update_sort', 'update_const', 'update_let',
                                'let_nondep_core', 'get_dummy', 'is_arrow', 'is_atomic', 'infer_implicit', 'operator<')] + [('expr.h', 'let_nondep')]),
    ('expr-flags', 'Cached term data',
     'the cached hash, loose-bvar range, has_fvar, has_mvar and has_univ_param bits computed at construction are exact; check_no_fvar (the CVE-2026-72711 closure check) reads has_fvar',
     [('expr.cpp', 'lean_expr_mk_data'), ('expr.cpp', 'lean_expr_mk_app_data'), ('expr.h', 'hash'), ('expr.h', 'has_expr_mvar'),
      ('expr.h', 'has_univ_mvar'), ('expr.h', 'has_fvar'), ('expr.cpp', 'has_expr_metavar_strict')]),
    ('level-basics', 'Level equality, order and flags',
     'operator== on levels is structural equality, is_lt is a strict order, and the cached has_param / has_mvar / depth data are exact',
     [('level.cpp', 'operator=='), ('level.cpp', 'is_lt'), ('level.cpp', 'levels_has_param'), ('level.cpp', 'levels_has_mvar'),
      ('level.cpp', 'lean_level_mk_data'), ('level.cpp', 'to_explicit'), ('level.cpp', 'lparams_to_levels')]),
    ('declaration-records', 'Declaration records',
     'the safety, hints, height and major-premise accessors of declaration records return the stored fields, and unsafety propagates as use_unsafe states',
     [('declaration.cpp', n) for n in ('recursor_val::get_major_induct', 'declaration::is_unsafe', 'use_unsafe', 'get_max_height', 'mk_definition_val',
                                        'mk_definition', 'mk_definition_inferring_unsafe', 'constant_info::get_hints', 'constant_info::is_unsafe')]
     + [('declaration.h', 'constant_info::get_value')]),
    ('env-lookup', 'Environment lookup',
     'find and get return the declaration added under a name, and the is_inductive / is_constructor / is_recursor predicates read its kind',
     [('environment.cpp', 'environment::get'), ('environment.cpp', 'environment::for_each_constant'), ('inductive.cpp', 'is_non_rec_structure'),
      ('inductive.cpp', 'is_inductive'), ('inductive.cpp', 'is_constructor'), ('inductive.cpp', 'is_recursor'), ('inductive.cpp', 'is_constructor_app'),
      ('inductive.cpp', 'get_all_inductive_names'), ('inductive.cpp', 'get_first_cnstr')]),
    ('local-context', 'Local context',
     'mk_local_decl returns a fresh free variable with the given type, and mk_pi / mk_lambda abstract the given free variables in order',
     [('local_ctx.cpp', 'local_ctx::mk_local_decl'), ('local_ctx.cpp', 'local_ctx::get_local_decl'), ('local_ctx.cpp', 'local_ctx::get_local'),
      ('local_ctx.cpp', 'local_ctx::mk_binding'), ('local_ctx.h', 'local_decl::get_value')]),
    ('traversals', 'Generic traversals',
     'for_each, for_each_offset, find and the non-recursive replace_fn visit every subterm (with the right binder offset), modulo transparent visit caches',
     [('for_each_fn.cpp', 'for_each_fn::visited'), ('for_each_fn.cpp', 'for_each_fn::apply_fn'), ('for_each_fn.cpp', 'for_each_fn::apply'),
      ('for_each_fn.cpp', 'for_each_offset_fn::visited'), ('for_each_fn.cpp', 'for_each_offset_fn::apply'), ('find_fn.h', 'find'),
      ('replace_fn.cpp', 'replace_fn::save_result'), ('replace_fn.cpp', 'replace_fn::apply'),
      ('expr_cache.cpp', 'expr_cache::find'), ('expr_cache.cpp', 'expr_cache::insert'), ('expr_cache.cpp', 'expr_cache::clear')]),
    ('literal-expansion', 'Literal expansion',
     'Nat and String literals expand to the canonical constructor terms (Nat.succ chains, String.mk of a char list), and string-literal defeq tries only that expansion',
     [('inductive.cpp', 'nat_lit_to_constructor'), ('inductive.cpp', 'string_lit_to_constructor'),
      ('type_checker.cpp', 'type_checker::try_string_lit_expansion_core'), ('type_checker.cpp', 'type_checker::try_string_lit_expansion'),
      ('type_checker.cpp', 'type_checker::infer_lit'), ('type_checker.cpp', 'get_count_arg')]),
    ('inductive-admission', 'Inductive declaration admission',
     'add_inductive admits a declaration only if its types, constructors, universe constraints and positivity checks pass, in a mirror with the checker as an oracle (the ind-models specification is the reference)',
     [('inductive.cpp', 'environment::add_inductive'), ('inductive.cpp', 'add_inductive_fn::operator()'), ('inductive.cpp', 'add_inductive_fn::check_inductive_types'),
      ('inductive.cpp', 'add_inductive_fn::check_constructors'), ('inductive.cpp', 'add_inductive_fn::declare_inductive_types'),
      ('inductive.cpp', 'add_inductive_fn::declare_constructors'), ('inductive.cpp', 'add_inductive_fn::is_rec'), ('inductive.cpp', 'add_inductive_fn::is_reflexive'),
      ('inductive.cpp', 'add_inductive_fn::init_K_target'), ('inductive.cpp', 'add_inductive_fn::mk_local_decl_for'),
      ('inductive.cpp', 'elim_nested_inductive_fn::mk_unique_name'), ('inductive.cpp', 'elim_nested_inductive_fn::replace_params')]),
    ('recursor-construction', 'Recursor construction',
     'the generated recursor type and rules are the standard eliminator of the declared types (the part ind-models checks by building models)',
     [('inductive.cpp', n) for n in ('add_inductive_fn::get_I_indices', 'add_inductive_fn::mk_rec_infos', 'add_inductive_fn::get_rec_levels',
                                      'add_inductive_fn::get_rec_lparams', 'add_inductive_fn::collect_Cs', 'add_inductive_fn::collect_minor_premises',
                                      'add_inductive_fn::mk_rec_rules', 'add_inductive_fn::declare_recursors', 'add_inductive_fn::check_recursors')]),
    ('inference', 'Type inference',
     'infer_type returns a type of its argument under the typing judgment, given whnf and is_def_eq as oracles (lean4lean states this judgment)',
     [('type_checker.cpp', n) for n in ('type_checker::infer_type_core', 'type_checker::infer_constant', 'type_checker::infer_lambda', 'type_checker::infer_pi',
                                         'type_checker::infer_app', 'type_checker::infer_let', 'type_checker::check', 'type_checker::check_ignore_undefined_universes',
                                         'type_checker::check_level', 'type_checker::ensure_pi_core')]),
    ('whnf', 'Weak head normalization',
     'whnf_core and whnf return a term reachable by beta, zeta, delta, iota and projection steps, and their caches never change an answer',
     [('type_checker.cpp', n) for n in ('type_checker::whnf_core', 'type_checker::whnf', 'type_checker::whnf_fvar', 'is_let_fvar')]),
    ('defeq-core', 'Conversion checking',
     'is_def_eq answers true only for terms equal under the definitional-equality judgment, given every rule as a lemma',
     [('type_checker.cpp', n) for n in ('type_checker::is_def_eq_core', 'type_checker::quick_is_def_eq', 'type_checker::is_def_eq_binding', 'type_checker::is_def_eq',
                                         'type_checker::is_def_eq_args', 'type_checker::is_def_eq_app', 'type_checker::is_def_eq_proof_irrel')]),
]

# ---------------------------------------------------------------------------------------------
# Kernel source.

def git_blob_sha1(b):
    return hashlib.sha1(b'blob %d\0' % len(b) + b).hexdigest()

def kernel_sources(inv, src_dir):
    files = [f for f in inv['files'] if f['path'].startswith('src/kernel/') and re.search(r'\.(cpp|h)$', f['path'])]
    os.makedirs(src_dir, exist_ok=True)
    out = {}
    for f in files:
        base = os.path.basename(f['path'])
        p = os.path.join(src_dir, base)
        if not os.path.exists(p):
            url = f"https://raw.githubusercontent.com/leanprover/lean4/{inv['commit']}/{f['path']}"
            with urllib.request.urlopen(url) as r:
                open(p, 'wb').write(r.read())
        b = open(p, 'rb').read()
        if git_blob_sha1(b) != f['blob']:
            sys.exit(f'{p}: git blob hash {git_blob_sha1(b)} != inventory {f["blob"]}; refusing')
        if b.count(b'\n') != f['lines']:
            sys.exit(f'{p}: line count differs from inventory')
        out[base] = {'path': f['path'], 'blob': f['blob'], 'lines': f['lines'], 'text': b.decode('utf-8')}
    return out

def blank(src):
    """Comments, string and character literals, and preprocessor lines become spaces; newlines stay."""
    out, i, n, bol = [], 0, len(src), True
    sp = lambda s: ''.join('\n' if ch == '\n' else ' ' for ch in s)
    while i < n:
        c = src[i]
        if bol:
            j = i
            while j < n and src[j] in ' \t': j += 1
            if j < n and src[j] == '#':
                while j < n and not (src[j] == '\n' and src[j - 1] != '\\'): j += 1
                out.append(sp(src[i:j])); i = j; continue
        bol = False
        if src.startswith('//', i):
            j = src.find('\n', i); j = n if j < 0 else j
            out.append(' ' * (j - i)); i = j; continue
        if src.startswith('/*', i):
            j = src.find('*/', i + 2); j = n if j < 0 else j + 2
            out.append(sp(src[i:j])); i = j; continue
        if c == '"' or (c == "'" and not (i > 0 and src[i - 1].isalnum())):
            j = i + 1
            while j < n and src[j] != c:
                if src[j] == '\\': j += 1
                j += 1
            j += 1
            out.append(c + sp(src[i + 1:j - 1]) + c); i = j; continue
        if c == '\n': bol = True
        out.append(c); i += 1
    return ''.join(out)

NOT_FUNC = {'if', 'for', 'while', 'switch', 'catch', 'return', 'sizeof', 'decltype', 'static_assert'}

def split_top(s, open_='(<{[', close=')>}]'):
    """Split s on top-level commas."""
    parts, depth, cur = [], 0, ''
    for ch in s:
        if ch in open_: depth += 1
        elif ch in close: depth -= 1
        if ch == ',' and depth == 0:
            parts.append(cur); cur = ''
        else:
            cur += ch
    if cur.strip(): parts.append(cur)
    return parts

INT_TYPES = {'int', 'unsigned', 'long', 'short', 'size_t', 'uint64', 'uint64_t', 'uint32', 'uint32_t', 'uint8', 'uint8_t', 'uint16', 'char', 'signed', 'usize'}
TYPE_ALIAS = {'levels': 'list_ref', 'names': 'list_ref', 'level_pair': 'pair', 'obj_arg': 'lean_object', 'b_obj_arg': 'lean_object',
              'u_obj_arg': 'lean_object', 'object': 'lean_object', 'definition_vals': 'list_ref', 'constructors': 'list_ref',
              'inductive_types': 'list_ref', 'recursor_rules': 'list_ref', 'expr_pair': 'pair', 'name_set': 'rb_tree'}

def param_type(p, demangled):
    """Base name of a parameter's type, for overload matching: integers collapse to 'int', known
    typedefs to what the demangler prints, template arguments and qualifiers are dropped."""
    p = p.split('=')[0]
    while True:
        q = re.sub(r'<[^<>]*>', '', p)
        if q == p: break
        p = q
    p = re.sub(r'\(.*\)', '', p)
    toks = [t for t in re.findall(r'[A-Za-z_][\w:]*', p) if t not in ('const', 'volatile', 'struct', 'class', 'typename')]
    if not toks: return '?'
    if any(t.split('::')[-1] in INT_TYPES for t in toks): return 'int'
    if not demangled and len(toks) >= 2: toks = toks[:-1]
    t = toks[-1].split('::')[-1]
    if t in INT_TYPES: return 'int'
    return TYPE_ALIAS.get(t, t)

def header_name(h):
    h = re.sub(r'\b(public|private|protected)\s*:(?!:)', ' ', h)
    m = re.search(r'((?:[A-Za-z_]\w*\s*(?:<[^()<>]*>)?\s*::\s*)*(?:operator\s*(?:\(\s*\)|[^\s(]+)|~?[A-Za-z_]\w*))\s*\(', h)
    if not m: return None
    name = re.sub(r'<[^()<>]*>', '', re.sub(r'\s+', '', m.group(1)))
    if name.split('::')[-1] in NOT_FUNC: return None
    depth, j = 0, m.end() - 1
    for k in range(j, len(h)):
        if h[k] == '(': depth += 1
        elif h[k] == ')':
            depth -= 1
            if depth == 0: break
    params = h[j + 1:k].strip()
    types = () if params in ('', 'void') else tuple(param_type(x, False) for x in split_top(params))
    return name, types, h.lstrip().startswith('friend') or ' friend ' in h[:m.start()]

def extract(base, text):
    b = blank(text)
    line_of, ln = [], 1
    for ch in b:
        line_of.append(ln)
        if ch == '\n': ln += 1
    line_of.append(ln)
    stack, funcs, boundary, paren = [], [], 0, 0
    for i, ch in enumerate(b):
        if ch == '(': paren += 1
        elif ch == ')': paren -= 1
        elif ch == ';' and paren == 0:
            if not stack or stack[-1][0] in ('ns', 'class'): boundary = i + 1
        elif ch == '{':
            if stack and stack[-1][0] in ('func', 'block', 'other'):
                stack.append(('block',)); continue
            raw = b[boundary:i]
            hs = boundary + (len(raw) - len(raw.lstrip()))
            h = ' '.join(raw.split())
            if re.search(r'\bnamespace\b', h) or re.fullmatch(r'extern\s*""', h):
                stack.append(('ns',))
            elif re.search(r'\benum\b', h) or re.search(r'=\s*$', h):
                stack.append(('other',))
            elif re.search(r'\b(class|struct|union)\s+[A-Za-z_]\w*[^()]*$', h) and not re.search(r'\)\s*(const)?\s*$', h):
                stack.append(('class', re.search(r'\b(?:class|struct|union)\s+([A-Za-z_]\w*)', h).group(1)))
            else:
                fn = header_name(h) if '(' in h else None
                if fn:
                    scope = [s[1] for s in stack if s[0] == 'class']
                    stack.append(('func', fn, hs, scope))
                else:
                    stack.append(('other',))
            boundary = i + 1
        elif ch == '}':
            if not stack: continue
            top = stack.pop()
            if top[0] == 'func':
                (name, types, friend), hs, scope = top[1], top[2], top[3]
                qual = name if (friend or '::' in name or not scope) else '::'.join(scope + [name])
                a, z = line_of[hs], line_of[i]
                funcs.append({'file': base, 'name': qual, 'nparams': len(types), 'types': types, 'start': a, 'end': z,
                              'body': '\n'.join(text.split('\n')[a - 1:z]), 'blank': '\n'.join(b.split('\n')[a - 1:z])})
            if not stack or stack[-1][0] in ('ns', 'class'): boundary = i + 1
    return funcs

# ---------------------------------------------------------------------------------------------
# Exercise: callgrind call counts and the kernel's symbol table.

def parse_sym(s):
    s = re.sub(r"'\d+$", '', s.strip())
    s = s.replace('(anonymous namespace)::', '')
    if s.startswith('lean::'): s = s[6:]
    depth, k = 0, None
    for idx, ch in enumerate(s):
        if ch == '<': depth += 1
        elif ch == '>': depth -= 1
        elif ch == '(' and depth == 0 and not s[:idx].endswith('operator'):
            k = idx; break
        elif ch == '(' and depth == 0 and s[:idx].endswith('operator') and s[idx:idx + 2] == '()':
            continue
    if k is None: return re.sub(r'<.*>', '', s), None
    name = s[:k]
    # strip template arguments from every qualifier
    while True:
        n2 = re.sub(r'<[^<>]*>', '', name)
        if n2 == name: break
        name = n2
    depth, j = 0, k
    for idx in range(k, len(s)):
        if s[idx] == '(': depth += 1
        elif s[idx] == ')':
            depth -= 1
            if depth == 0: j = idx; break
    params = s[k + 1:j].strip()
    return name, (() if params in ('', 'void') else tuple(param_type(x, True) for x in split_top(params)))

def load_exercise():
    calls, selfir = defaultdict(int), defaultdict(int)
    for line in open(os.path.join(TRACE, 'cg-counts.tsv')):
        if line.startswith('#') or not line.strip(): continue
        c, ir, sym = line.rstrip('\n').split('\t')
        key = parse_sym(sym)
        calls[key] += int(c); selfir[key] += int(ir)
    syms = set()
    for line in open(os.path.join(TRACE, 'kernel-symbols.tsv')):
        if line.startswith('#') or not line.strip(): continue
        syms.add(parse_sym(line.rstrip('\n')))
    return calls, selfir, syms

LOOSE = {'?', 'list_ref', 'pair', 'lean_object', 'auto', 'T', 'F', 'P', 'R'}

def match_symbol(f, sym_index):
    """The (name, parameter types) key of f's out-of-line symbol, or None."""
    cands = sym_index.get(f['name'], set())
    if f['types'] in cands: return (f['name'], f['types']), 'exact signature'
    if None in cands and f['name'].startswith('lean_'): return (f['name'], None), 'C symbol'
    ok = [t for t in cands if t is not None and len(t) == len(f['types'])
          and all(a == b or a in LOOSE or b in LOOSE for a, b in zip(t, f['types']))]
    if len(ok) == 1: return (f['name'], ok[0]), 'signature up to typedefs'
    return None, None

def run_trace():
    """Regenerate reports/coverage/cg-counts.tsv and kernel-symbols.tsv."""
    env = dict(os.environ, PATH=os.path.expanduser('~/.elan/bin') + ':' + os.path.join(TOOLCHAIN_DIR, 'bin') + ':' + os.environ['PATH'])
    tmp = os.path.join(ROOT, '.lake', 'coverage-trace'); os.makedirs(tmp, exist_ok=True)
    full = os.path.join(tmp, 'full.ndjson')
    subprocess.run(['lake', 'build'], cwd=ROOT, env=env, check=True)
    with open(full, 'w') as f:
        subprocess.run(['lake', 'env', 'leanexport', 'Formalization'], cwd=ROOT, env=env, check=True, stdout=f)
    names = subprocess.run([sys.executable, os.path.join(ROOT, 'scripts/kernel-trace/declnames.py'), full], capture_output=True, text=True, check=True).stdout
    closed = sorted({l.split('\t')[1] for l in names.splitlines() if re.match(r'(thm|def|inductive)\tFormalization\.', l)})
    exp = os.path.join(tmp, 'closed.ndjson')
    with open(exp, 'w') as f:
        subprocess.run(['lake', 'env', 'leanexport', 'Formalization', '--'] + closed, cwd=ROOT, env=env, check=True, stdout=f)
    digest = hashlib.sha256(open(exp, 'rb').read()).hexdigest()
    cg = os.path.join(tmp, 'cg.out')
    subprocess.run(['valgrind', '--tool=callgrind', '--dump-instr=no', '--dump-line=no', f'--callgrind-out-file={cg}',
                    os.path.join(TOOLCHAIN_DIR, 'bin', 'leanchecker'), '--from-export', exp], env=env, check=True)
    counts = subprocess.run([sys.executable, os.path.join(ROOT, 'scripts/kernel-trace/cgcounts.py'), cg], capture_output=True, text=True, check=True).stdout
    os.makedirs(TRACE, exist_ok=True)
    with open(os.path.join(TRACE, 'cg-counts.tsv'), 'w') as f:
        f.write(f'# callgrind replay of the closure of {len(closed)} closed-library declarations through leanchecker --from-export\n')
        f.write(f'# export sha256 {digest}\n# calls\tself_Ir\tsymbol\n')
        f.write(counts)
    nm = subprocess.run(['nm', '-C', os.path.join(TOOLCHAIN_DIR, 'lib', 'lean', 'libleanshared.so')], capture_output=True, text=True, check=True).stdout
    syms = sorted({l.split(' ', 2)[2] for l in nm.splitlines() if re.match(r'^[0-9a-f]+ [tTwW] (lean::|lean_)', l)})
    with open(os.path.join(TRACE, 'kernel-symbols.tsv'), 'w') as f:
        f.write('# text symbols named lean::* or lean_* in libleanshared.so (nm -C), toolchain v4.35.0-rc3\n')
        f.write('\n'.join(syms) + '\n')

# ---------------------------------------------------------------------------------------------
# Classification.

DIAG = re.compile(r'(^|::)(print\w*|operator<<|pp\w*|to_string|io_eprint|record_unfold|get_diag|set_diag|register_trace_class|is_trace_class_enabled|what)$')

def role(fn):
    f, n = fn['file'], fn['name']
    last = n.split('::')[-1]
    if re.match(r'(kernel_exception\.h|trace\.(cpp|h))$', f) or DIAG.search(n) or n.startswith('diagnostics') or n.startswith('scoped_diagnostics'):
        return 'diagnostic'
    if re.match(r'(initialize|finalize)_|new_persistent_expr_const$', last) or last.startswith('~') or last == 'operator=' or 'key_hasher' in n \
            or (len(n.split('::')) >= 2 and n.split('::')[-1] == n.split('::')[-2]) or n.endswith('::state::state'):
        return 'infrastructure'
    if n.startswith('lean_'):
        return 'ffi'
    if fn['end'] - fn['start'] + 1 <= 3 and (f.endswith('.h') or re.search(r'::(get_|is_|to_)\w*$', n) or fn['body'].count(';') <= 1):
        return 'accessor'
    return 'logic'

def features(fn):
    b = fn['blank']
    feats = []
    if re.search(r'\bm_st\b|m_infer_type|m_whnf|m_success|m_failure|\bcache_(success|failure)\b|_before\(', b): feats.append('kernel caches')
    if re.search(r'mk_fresh|m_ngen|ngen\(\)|name_generator|mk_unique_name|mk_local_decl', b): feats.append('fresh names')
    if re.search(r'\badd_core\b|environment::add|\.add\(|new_env|m_env\s*=|\bm_env\.add', b) or fn['name'].startswith('environment::add'): feats.append('extends the environment')
    if re.search(r'\benv\(\)|\bm_env\b|\benv\.(find|get)|\benvironment const\b|\benv\b', b) or (fn['name'].startswith('environment::') and 'extends the environment' not in feats):
        feats.append('reads the environment')
    if re.search(r'\b(whnf|whnf_core|infer_type|infer_type_core|is_def_eq|is_def_eq_core|ensure_sort|ensure_pi|ensure_type|tc\(\)|check)\s*\(', b) and fn['name'] not in ('type_checker::check',):
        feats.append('calls the type checker')
    if re.search(r'local_ctx|m_lctx|\blctx\b', b): feats.append('local context')
    if re.search(r'\bnat\b|mpz|lean_nat|nat_lit', b): feats.append('Nat literals (GMP)')
    if re.search(r'\bm_[a-z]\w*', b) and 'kernel caches' not in feats: feats.append('mutable object state')
    if re.search(r'\b(cache|m_cache|visited)\b', b) and 'kernel caches' not in feats: feats.append('local memo cache')
    return feats

def mirrorability(fn, feats):
    key = (fn['file'], fn['name'])
    if key in MIRROR_OVERRIDE: return MIRROR_OVERRIDE[key]
    if fn['status'] == 'proved':
        return 'high', 'mirrored and proved (PROVED)'
    low = [x for x in feats if x in ('kernel caches', 'fresh names', 'extends the environment')]
    if fn['file'].startswith('type_checker') and 'calls the type checker' in feats: low.append('mutual recursion with the checker')
    if low: return 'low', 'depends on ' + ', '.join(dict.fromkeys(low))
    med = [x for x in feats if x in ('reads the environment', 'calls the type checker', 'local context', 'mutable object state', 'Nat literals (GMP)')]
    if med: return 'medium', 'pure modulo ' + ', '.join(med)
    kind = {'level': 'levels', 'declaration': 'declaration records', 'local_ctx': 'local declarations'}.get(re.sub(r'\..*', '', fn['file']), 'expressions')
    extra = ' (memo cache is semantically transparent)' if 'local memo cache' in feats else ''
    return 'high', f'pure function on {kind} and names, no environment or kernel state{extra}'

def node_of(fn):
    for fr, nr, node in NODE_RULES:
        if re.match(fr + '$', fn['file']) and re.search(nr, fn['name'].split('::')[-1] if fr.startswith('level') else fn['name']):
            return node
    return 'TB-KERNEL'

# ---------------------------------------------------------------------------------------------

def load_js(rel, sym):
    out = subprocess.run(['node', '-e', f'process.stdout.write(JSON.stringify(require("./{rel}").{sym}))'], cwd=ROOT, capture_output=True, text=True, check=True).stdout
    return json.loads(out)

def lookup(funcs, key, what):
    file, name = key[0], key[1]
    start = key[2] if len(key) > 2 else None
    hits = [f for f in funcs if f['file'] == file and f['name'] == name and (start is None or f['start'] == start)]
    if not hits: sys.exit(f'{what}: {key} matches no function')
    return hits

def r4(x): return None if x is None else round(x, 4)

def score_all(rows, wB, wE, wT, form='geometric'):
    out = {}
    for r in rows:
        if not r['rankable']: continue
        s = r['score_inputs']
        B, E, T, U = s['bug'], s['exercise'], s['tractability'], s['status_factor']
        if form == 'geometric':
            v = U * ((0.1 + 0.9 * B) ** wB) * ((0.05 + 0.95 * E) ** wE) * (T ** wT)
            v = v ** (1.0 / (wB + wE + wT))
        else:
            v = U * (wB * B + wE * E + wT * T) / (wB + wE + wT)
        out[r['id']] = v
    return out

def rank(scores):
    return [k for k, _ in sorted(scores.items(), key=lambda kv: (-kv[1], kv[0]))]

def kendall_top(a, b, k=30):
    """Kendall tau between two rankings restricted to the union of their top k."""
    items = list(dict.fromkeys(a[:k] + b[:k]))
    pa = {x: i for i, x in enumerate(a)}; pb = {x: i for i, x in enumerate(b)}
    conc = disc = 0
    for i in range(len(items)):
        for j in range(i + 1, len(items)):
            x, y = items[i], items[j]
            s = (pa[x] - pa[y]) * (pb[x] - pb[y])
            if s > 0: conc += 1
            elif s < 0: disc += 1
    return (conc - disc) / max(1, conc + disc)

def build(src_dir):
    inv = json.load(open(os.path.join(ROOT, 'trusted-base', 'kernel-inventory.json')))
    srcs = kernel_sources(inv, src_dir)
    receipts = load_js('trusted-base/receipts.js', 'RECEIPTS')
    bugs = load_js('trusted-base/bugs.js', 'BUGS')
    nodes = {n['id']: n for n in load_js('trusted-base/nodes.js', 'NODES')}
    funcs = []
    for base in sorted(srcs):
        funcs.extend(extract(base, srcs[base]['text']))

    # Receipts: a receipt quoting kernel source at the pin marks every function its quote overlaps.
    rec_of = defaultdict(list)
    for r in receipts:
        m = re.match(r'lean4-470d5ce-(\w+)$', r['source'])
        if not m: continue
        meta = json.load(open(os.path.join(ROOT, 'trusted-base', 'sources', r['source'], 'meta.json')))
        path = meta['original']['url'].split(inv['commit'] + '/')[1]
        base = os.path.basename(path)
        if base not in srcs: continue
        text = srcs[base]['text']
        pos = text.find(r['quote'])
        if pos < 0: sys.exit(f"{r['id']}: quote not found in {path}")
        a = text.count('\n', 0, pos) + 1; z = a + r['quote'].count('\n')
        hit = False
        for f in funcs:
            if f['file'] == base and f['start'] <= z and a <= f['end']:
                rec_of[(f['file'], f['name'], f['start'])].append(r['id']); hit = True
        if not hit:
            # the quote is a comment or declaration outside any body: attach to the next function
            nxt = min((f for f in funcs if f['file'] == base and f['start'] > z), key=lambda f: f['start'], default=None)
            if nxt: rec_of[(nxt['file'], nxt['name'], nxt['start'])].append(r['id'] + ' (comment above)')

    bug_of = defaultdict(list)
    bug_ids = {b['id'] for b in bugs}
    if set(BUG_SITES) != bug_ids: sys.exit(f'BUG_SITES does not list exactly the bugs in bugs.js: {sorted(set(BUG_SITES) ^ bug_ids)}')
    bug_cls = {b['id']: b['cls'] for b in bugs}
    bug_node = {b['id']: b['node'] for b in bugs}
    for bid, sites in BUG_SITES.items():
        for file, name, why in sites:
            for f in lookup(funcs, (file, name), bid):
                bug_of[(f['file'], f['name'], f['start'])].append({'id': bid, 'cls': bug_cls[bid], 'role': why})
    for gid, g in GAPS.items():
        bug_cls[gid] = g['cls']; bug_node[gid] = g['node']
        for file, name, why in g['sites']:
            for f in lookup(funcs, (file, name), gid):
                bug_of[(f['file'], f['name'], f['start'])].append({'id': gid, 'cls': g['cls'], 'role': why})

    proved = {}
    for key, thms in PROVED.items():
        for f in lookup(funcs, key, 'PROVED'): proved[(f['file'], f['name'], f['start'])] = (thms, PROVED_NOTE.get(key))
    tested = {}
    listed = {t for n in nodes.values() if n['status'] == 'proved' for t in n.get('lean', [])}
    for key, thms in PROVED.items():
        missing = [t for t in thms if t not in listed]
        if missing: sys.exit(f'PROVED {key}: {missing} in no proved node\'s lean list')
    for key, ts in TESTS.items():
        for tf, sc, _ in ts:
            if sc not in ('function', 'branch') or not os.path.exists(os.path.join(ROOT, tf)): sys.exit(f'TESTS {key}: bad test {tf} or scope {sc}')
    for key, t in TESTS.items():
        for f in lookup(funcs, key, 'TESTS'): tested[(f['file'], f['name'], f['start'])] = t
    for key in MIRROR_OVERRIDE: lookup(funcs, key, 'MIRROR_OVERRIDE')

    calls, selfir, syms = load_exercise()
    sym_index = defaultdict(set)
    for k in set(syms) | set(calls): sym_index[k[0]].add(k[1])

    rows = []
    for f in funcs:
        k3 = (f['file'], f['name'], f['start'])
        if k3 in proved: status = 'proved'
        elif k3 in tested: status = 'tested'
        elif rec_of.get(k3): status = 'receipted'
        else: status = 'untouched'
        f['status'] = status
        key, how = match_symbol(f, sym_index)
        same = [g for g in funcs if g is not f and match_symbol(g, sym_index)[0] == key] if key else []
        if key:
            ex = calls.get(key, 0)
            ex_note = 'out-of-line symbol, ' + how + ('' if not same else f'; count shared with {len(same)} other definition(s) mapping to the same symbol')
        else:
            ex = None; ex_note = 'no symbol in libleanshared.so (inlined or not compiled); not observable'
        feats = features(f)
        rl = role(f)
        mir, why = mirrorability(f, feats)
        node = node_of(f)
        nlines = f['end'] - f['start'] + 1
        bugs_here = bug_of.get(k3, [])
        rows.append({
            'id': f"{f['file']}:{f['name']}:{f['start']}",
            'file': srcs[f['file']]['path'], 'function': f['name'], 'params': f['nparams'],
            'lines': [f['start'], f['end']], 'nlines': nlines,
            'node': node, 'role': rl,
            'status': status,
            'proved_by': proved[k3][0] if k3 in proved else [],
            'proved_note': proved[k3][1] if k3 in proved else None,
            'tests': [{'file': tf, 'scope': sc, 'note': nt} for tf, sc, nt in tested.get(k3, [])],
            'receipts': rec_of.get(k3, []),
            'bugs': bugs_here,
            'calls': ex, 'self_instructions': (selfir.get(key) if ex is not None else None), 'exercise_note': ex_note,
            'mirrorability': mir, 'mirrorability_why': why, 'touches': feats,
            'rankable': rl == 'logic' and node is not None,
        })

    # Exercise for functions without a symbol: the largest observed count among their callers (a
    # proxy: the caller ran that often, and the inlined body sat on its path), else the median of
    # ranked functions in the same file.
    cmax = max((r['calls'] or 0) for r in rows)
    lg = lambda c: math.log10(1 + c) / math.log10(1 + cmax)
    med = {}
    for file in {r['file'] for r in rows}:
        vals = [lg(r['calls']) for r in rows if r['file'] == file and r['rankable'] and r['calls'] is not None]
        med[file] = statistics.median(vals) if vals else 0.0
    rowf = list(zip(rows, funcs))
    for r, f in rowf:
        if r['calls'] is not None: continue
        last = f['name'].split('::')[-1]
        if last.startswith('operator') or last.startswith('~'):
            r['exercise_proxy'] = None; continue
        pat = re.compile(r'(?<![\w.>])' + re.escape(last) + r'\s*\(')
        callers = [(g['calls'], g['id']) for g, h in rowf if h is not f and g['calls'] is not None and pat.search(h['blank'])]
        r['exercise_proxy'] = max(callers) if callers else None

    # Score inputs, per function.
    node_bug = defaultdict(float)
    for bid, cls in bug_cls.items(): node_bug[bug_node[bid]] += BUG_WEIGHT[cls]
    MIR = {'high': 1.0, 'medium': 0.5, 'low': 0.2}
    UF = {'proved': 0.0, 'tested': 0.6, 'receipted': 1.0, 'untouched': 1.0}
    def bug_raw(bug_list, node):
        own = sum(BUG_WEIGHT[b['cls']] for b in {b['id']: b for b in bug_list}.values())
        return own + 0.1 * node_bug.get(node, 0.0)
    def exercise(r):
        if r['calls'] is not None: return lg(r['calls']), 'observed'
        if r.get('exercise_proxy'): return lg(r['exercise_proxy'][0]), 'caller ' + r['exercise_proxy'][1]
        return med[r['file']], 'file median'
    def status_factor(r):
        if r['status'] == 'tested' and all(t['scope'] == 'branch' for t in r['tests']): return 0.85
        return UF[r['status']]
    for r in rows:
        E, how = exercise(r)
        r['score_inputs'] = {'bug_raw': r4(bug_raw(r['bugs'], r['node'])), 'exercise': r4(E), 'exercise_source': how,
                             'mirror_weight': MIR[r['mirrorability']], 'status_factor': status_factor(r)}

    # Units: the named target units, and every other ranked function on its own.
    by_key = defaultdict(list)
    for r, f in rowf: by_key[(f['file'], f['name'])].append(r)
    units, unit_of = [], {}
    for uid, title, claim, members in UNITS:
        rs = []
        for key in members:
            lookup(funcs, key, 'UNITS ' + uid)
            for r in by_key[key]:
                if r['id'] in unit_of: sys.exit(f"{r['id']} is in two units")
                unit_of[r['id']] = uid; rs.append(r)
        units.append({'id': uid, 'title': title, 'claim': claim, 'rows': rs})
    for r in rows:
        if r['rankable'] and r['id'] not in unit_of:
            unit_of[r['id']] = r['id']
            units.append({'id': r['id'], 'title': r['function'], 'claim': None, 'rows': [r]})
    for r in rows: r['unit'] = unit_of.get(r['id'])
    for u in units:
        rs = u['rows']; L = sum(r['nlines'] for r in rs)
        bl = [b for r in rs for b in r['bugs']]
        node = max({r['node'] for r in rs if r['node']}, key=lambda n: sum(r['nlines'] for r in rs if r['node'] == n))
        u['node'] = node; u['nlines'] = L
        u['B_raw'] = bug_raw(bl, node)
        u['E'] = max(r['score_inputs']['exercise'] for r in rs)
        top = max(rs, key=lambda r: (r['score_inputs']['exercise'], r['calls'] is not None))
        u['E_imputed'] = top['calls'] is None
        u['M'] = sum(MIR[r['mirrorability']] * r['nlines'] for r in rs) / L
        u['S'] = min(1.0, math.sqrt(40.0 / L))
        u['U'] = sum(r['score_inputs']['status_factor'] * r['nlines'] for r in rs) / L
        u['bugs'] = sorted({b['id'] for b in bl})
        u['status_lines'] = dict(sorted({s: sum(r['nlines'] for r in rs if r['status'] == s) for s in {r['status'] for r in rs}}.items()))
        u['calls_max'] = max((r['calls'] or 0) for r in rs)
    bmax = max(u['B_raw'] for u in units)
    for u in units:
        u['inputs'] = {'B': u['B_raw'] / bmax, 'E': u['E'], 'T': u['M'] * u['S'], 'U': u['U']}

    def score_units(wB, wE, wT, form='geometric'):
        out = {}
        for u in units:
            B, E, T, U = (u['inputs'][k] for k in 'BETU')
            if form == 'geometric':
                v = (((0.1 + 0.9 * B) ** wB) * ((0.05 + 0.95 * E) ** wE) * (T ** wT)) ** (1.0 / (wB + wE + wT))
            else:
                v = (wB * B + wE * E + wT * T) / (wB + wE + wT)
            out[u['id']] = U * v
        return out

    base = score_units(1, 1, 1)
    order = [k for k in rank(base) if base[k] > 0]
    pos = {k: i + 1 for i, k in enumerate(order)}

    # Robustness: every weight vector in {0.5, 1, 2}^3, in both forms.
    grid = [(a, b, c) for a in (0.5, 1, 2) for b in (0.5, 1, 2) for c in (0.5, 1, 2)]
    configs = [(form, w) for form in ('geometric', 'additive') for w in grid]
    top10 = order[:10]
    in_top10 = defaultdict(int); ranks = defaultdict(list); taus = []; jacc = []
    for form, (a, b, c) in configs:
        sc = score_units(a, b, c, form)
        o = [k for k in rank(sc) if sc[k] > 0]
        p = {k: i + 1 for i, k in enumerate(o)}
        for k in o[:10]: in_top10[k] += 1
        for k in top10: ranks[k].append(p[k])
        taus.append(kendall_top(order, o)); jacc.append(len(set(o[:10]) & set(top10)) / len(set(o[:10]) | set(top10)))
    robust = {
        'configs': len(configs),
        'grid': 'weights (wB, wE, wT) in {0.5, 1, 2}^3, geometric and additive forms (54 rankings)',
        'top10_jaccard_vs_base': {'min': r4(min(jacc)), 'median': r4(statistics.median(jacc))},
        'kendall_tau_top30_vs_base': {'min': r4(min(taus)), 'median': r4(statistics.median(taus))},
        'base_top10': [{'unit': k, 'rank_min': min(ranks[k]), 'rank_max': max(ranks[k]), 'in_top10_of': in_top10[k]} for k in top10],
        'other_units_in_some_top10': sorted([{'unit': k, 'in_top10_of': v} for k, v in in_top10.items() if k not in top10], key=lambda x: (-x['in_top10_of'], x['unit'])),
    }
    ranking = []
    for k in order:
        u = next(u for u in units if u['id'] == k)
        ranking.append({'rank': pos[k], 'unit': k, 'title': u['title'], 'score': r4(base[k]), 'node': u['node'],
                        'members': [r['id'] for r in u['rows']], 'lines': u['nlines'], 'calls_max': u['calls_max'],
                        'exercise_imputed': u['E_imputed'], 'bugs': u['bugs'], 'status_lines': u['status_lines'],
                        'inputs': {k2: r4(v) for k2, v in u['inputs'].items()}, 'claim': u['claim']})
    for r in rows:
        r['rank'] = pos.get(r['unit']) if r['unit'] else None

    # Line fractions.
    tot_lines = sum(s['lines'] for s in srcs.values())
    def frac(sel):
        d = defaultdict(int)
        for r in rows:
            if sel(r): d[r['status']] += r['nlines']
        return d
    in_fn = frac(lambda r: True)
    trust = frac(lambda r: r['role'] in ('logic', 'accessor', 'ffi'))
    logic = frac(lambda r: r['role'] == 'logic')
    branch_tested = sum(r['nlines'] for r in rows if r['status'] == 'tested' and all(t['scope'] == 'branch' for t in r['tests']))
    summary = {
        'kernel_lines': tot_lines, 'lines_in_function_bodies': sum(in_fn.values()),
        'functions': len(rows), 'logic_functions': sum(r['role'] == 'logic' for r in rows), 'ranked_units': len(order),
        'by_status_lines_all_functions': dict(sorted(in_fn.items())),
        'by_status_lines_logic': dict(sorted(logic.items())),
        'by_status_lines_logic_accessor_ffi': dict(sorted(trust.items())),
        'by_status_functions': dict(sorted({s: sum(1 for r in rows if r['status'] == s) for s in ('proved', 'tested', 'receipted', 'untouched')}.items())),
        'tested_lines_branch_only': branch_tested,
        'by_role_lines': dict(sorted({ro: sum(r['nlines'] for r in rows if r['role'] == ro) for ro in {r['role'] for r in rows}}.items())),
        'by_node_lines': dict(sorted({n or 'none': sum(r['nlines'] for r in rows if r['node'] == n) for n in {r['node'] for r in rows}}.items())),
        'exercised_functions': sum(1 for r in rows if (r['calls'] or 0) > 0),
        'unobservable_functions': sum(1 for r in rows if r['calls'] is None),
    }
    for r in rows:
        r.pop('rankable')

    cg_head = [l.rstrip('\n') for l in open(os.path.join(TRACE, 'cg-counts.tsv')) if l.startswith('#')]
    meta = {
        'generated_by': 'scripts/coverage.py',
        'pin': {'tag': inv['tag'], 'commit': inv['commit']},
        'sources': {s['path']: s['blob'] for s in sorted(srcs.values(), key=lambda s: s['path'])},
        'exercise': {'files': ['reports/coverage/cg-counts.tsv', 'reports/coverage/kernel-symbols.tsv'], 'provenance': cg_head,
                     'meaning': 'calls into the out-of-line copy of the function during one replay of the closed library through leanchecker --from-export (export parsing included); null when the binary has no symbol for it, so inlined calls are invisible'},
        'statuses': {'proved': 'mirrored in Formalization/ and covered by a proved theorem about the mirror',
                     'tested': 'a differential test compares the compiled kernel with a mirror; scope says whether the whole function or one branch',
                     'receipted': 'quoted at hashed offsets in a landed source (trusted-base/receipts.js)',
                     'untouched': 'none of the above'},
        'roles': {'logic': 'decides or computes something the judgment depends on; ranked',
                  'accessor': 'at most three lines, a field read or a one-line wrapper',
                  'ffi': 'C export (lean_*) used by Lean code, including the export parser',
                  'infrastructure': 'constructors, destructors, assignment, hashing helpers, module initialization',
                  'diagnostic': 'printing, exceptions, tracing, diagnostics counters'},
        'formula': {
            'unit': 'a target unit is a named group of functions (UNITS in scripts/coverage.py) or a single logic function outside every group; units are ranked, functions carry their unit',
            'score': 'U * ((0.1 + 0.9 B)^wB * (0.05 + 0.95 E)^wE * T^wT)^(1 / (wB + wE + wT)); base weights wB = wE = wT = 1; the floors keep a unit with no bug or no observed call from scoring zero',
            'B': 'bug density: (sum of class weights over distinct bugs and gaps sited in the unit + 0.1 * the same sum over the unit node) / max over units; class weights ' + json.dumps(BUG_WEIGHT, sort_keys=True),
            'E': 'exercise: max over members of log10(1 + calls) / log10(1 + max calls); a member with no symbol takes its largest observed caller count, else the median of logic functions in its file (exercise_source)',
            'T': 'tractability: line-weighted mean mirrorability (high 1, medium 0.5, low 0.2) * min(1, sqrt(40 / unit lines))',
            'U': 'remaining value: line-weighted mean of proved 0, tested 0.6 (0.85 when only a branch is tested), receipted and untouched 1',
            'robustness': 'the same units ranked under 54 alternatives: (wB, wE, wT) in {0.5, 1, 2}^3, in the geometric form and in the additive form U * (wB B + wE E + wT T) / (wB + wE + wT)',
        },
    }
    rows.sort(key=lambda r: (r['file'], r['lines'][0], r['function']))
    return {'meta': meta, 'summary': summary, 'ranking': ranking, 'robustness': robust, 'functions': rows}

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--src', default=None, help='directory holding the pinned kernel files (default $XDG_CACHE_HOME or ~/.cache, formalization/kernel-src/<commit>)')
    ap.add_argument('--check', action='store_true')
    ap.add_argument('--trace', action='store_true')
    a = ap.parse_args()
    if a.trace: run_trace()
    inv = json.load(open(os.path.join(ROOT, 'trusted-base', 'kernel-inventory.json')))
    cache = os.environ.get('XDG_CACHE_HOME') or os.path.join(os.path.expanduser('~'), '.cache')
    src_dir = a.src or os.path.join(cache, 'formalization', 'kernel-src', inv['commit'])
    data = build(src_dir)
    text = json.dumps(data, indent=1, sort_keys=False, ensure_ascii=False) + '\n'
    if a.check:
        if not os.path.exists(OUT) or open(OUT).read() != text:
            sys.exit('trusted-base/coverage.json is stale; run python3 scripts/coverage.py')
        print('coverage.json is current')
        return
    open(OUT, 'w').write(text)
    s = data['summary']
    print(f"{s['functions']} functions, {s['lines_in_function_bodies']} of {s['kernel_lines']} lines in bodies")
    print('lines by status:', s['by_status_lines_all_functions'])
    for t in data['ranking'][:15]: print(t['rank'], t['score'], t['unit'], t['lines'], t['inputs'])

if __name__ == '__main__':
    main()
