set pagination off
set confirm off
break main
run
delete 1
break *'lean::type_checker::is_def_eq_core(lean::expr const&, lean::expr const&)'
break *'lean::type_checker::quick_is_def_eq(lean::expr const&, lean::expr const&)'
break *'lean::type_checker::is_def_eq_proof_irrel(lean::expr const&, lean::expr const&)'
break *'lean::type_checker::is_def_eq_unit_like(lean::expr const&, lean::expr const&)'
break *'lean::type_checker::try_eta_expansion_core(lean::expr const&, lean::expr const&)'
break *'lean::type_checker::try_eta_struct_core(lean::expr const&, lean::expr const&)'
break *'lean::type_checker::try_string_lit_expansion_core(lean::expr const&, lean::expr const&)'
break *'lean::type_checker::is_def_eq_offset(lean::expr const&, lean::expr const&)'
break *'lean::type_checker::reduce_nat(lean::expr const&)'
break *'lean::type_checker::reduce_pow(lean::expr const&)'
break *'lean::type_checker::reduce_shiftLeft(lean::expr const&)'
break *'lean::type_checker::reduce_recursor(lean::expr const&, bool, bool)'
break *'lean::type_checker::reduce_proj(lean::expr const&, bool, bool)'
break *'lean::type_checker::lazy_delta_reduction_step(lean::expr&, lean::expr&)'
break *'lean::type_checker::lazy_delta_proj_reduction(lean::expr&, lean::expr&, lean::name const&, lean::nat const&)'
break *'lean::type_checker::unfold_definition_core(lean::expr const&)'
break *'lean::type_checker::whnf(lean::expr const&)'
break *'lean::type_checker::whnf_core(lean::expr const&, bool, bool)'
break *'lean::type_checker::whnf_fvar(lean::expr const&, bool, bool)'
break *'lean::type_checker::infer_type_core(lean::expr const&, bool)'
break *'lean::type_checker::infer_proj(lean::expr const&, bool)'
break *'lean::type_checker::infer_let(lean::expr const&, bool)'
break *'lean::type_checker::infer_lit(lean::expr const&)'
break *'lean::type_checker::succeeded_before(lean::expr const&, lean::expr const&) const'
break *'lean::type_checker::failed_before(lean::expr const&, lean::expr const&) const'
break *'lean::type_checker::cache_success(lean::expr const&, lean::expr const&)'
break *'lean::type_checker::cache_failure(lean::expr const&, lean::expr const&)'
break *'lean::type_checker::is_prop(lean::expr const&)'
break *'lean::type_checker::try_unfold_proj_app(lean::expr const&)'
break *'lean::type_checker::eta_expand(lean::expr const&)'
break *'lean::add_inductive_fn::operator()()'
break *'lean::add_inductive_fn::check_positivity(lean::expr, lean::name const&, int)'
break *'lean::add_inductive_fn::init_K_target()'
break *'lean::add_inductive_fn::is_reflexive()'
break *'lean::elim_nested_inductive_fn::operator()()'
break *'lean::elim_nested_inductive_result::restore_nested(lean::expr, lean::environment const&, lean::rb_map<lean::name, lean::name, lean::name_quick_cmp> const&)'
ignore 2 1000000000
ignore 3 1000000000
ignore 4 1000000000
ignore 5 1000000000
ignore 6 1000000000
ignore 7 1000000000
ignore 8 1000000000
ignore 9 1000000000
ignore 10 1000000000
ignore 11 1000000000
ignore 12 1000000000
ignore 13 1000000000
ignore 14 1000000000
ignore 15 1000000000
ignore 16 1000000000
ignore 17 1000000000
ignore 18 1000000000
ignore 19 1000000000
ignore 20 1000000000
ignore 21 1000000000
ignore 22 1000000000
ignore 23 1000000000
ignore 24 1000000000
ignore 25 1000000000
ignore 26 1000000000
ignore 27 1000000000
ignore 28 1000000000
ignore 29 1000000000
ignore 30 1000000000
ignore 31 1000000000
ignore 32 1000000000
ignore 33 1000000000
ignore 34 1000000000
ignore 35 1000000000
ignore 36 1000000000
ignore 37 1000000000
catch syscall exit_group
continue
info breakpoints
kill
