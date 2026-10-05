/-
Every theorem of the Teaching library rests on the three standard axioms only (propext,
Quot.sound, Classical.choice), like the closed library (CONTRACT.md). Run: lake env lean
tests/TeachingAxioms.lean; each line prints the axioms its theorem depends on.
-/
import Teaching

#print axioms Teaching.Foundations.evalEx_neg_two
#print axioms Teaching.Foundations.solve_linear
#print axioms Teaching.Foundations.solve_both_sides
#print axioms Teaching.Foundations.expand_product
#print axioms Teaching.Foundations.roots_of_factored
#print axioms Teaching.Foundations.lt_flip_of_neg
#print axioms Teaching.Foundations.add_equations
#print axioms Teaching.Foundations.system_example
#print axioms Teaching.Foundations.eps_sq_zero
#print axioms Teaching.Foundations.dual_product
#print axioms Teaching.Foundations.dual_pow
#print axioms Teaching.Foundations.factor_out
#print axioms Teaching.Foundations.factor_sum_product
#print axioms Teaching.Foundations.diff_sq
#print axioms Teaching.Foundations.complete_sq
#print axioms Teaching.Foundations.quad_formula
#print axioms Teaching.Foundations.sq_nonneg'
#print axioms Teaching.Foundations.no_real_root
#print axioms Teaching.Foundations.pow_mul_pow
#print axioms Teaching.Foundations.pow_pow
#print axioms Teaching.Foundations.cancel_factor
#print axioms Teaching.Foundations.abs_eq_two_cases
#print axioms Teaching.Foundations.euclid_triple
#print axioms Teaching.Foundations.scale_ratio
#print axioms Teaching.Foundations.exterior_sum
#print axioms Teaching.Foundations.area_scales
#print axioms Teaching.Foundations.midpoint_equidistant
#print axioms Teaching.Foundations.ratios_on_circle
#print axioms Teaching.Foundations.rational_circle_point
#print axioms Teaching.Foundations.deg_rad_inverse
#print axioms Teaching.Foundations.tan_sq_add_one
#print axioms Teaching.Foundations.norm_add_sq
#print axioms Teaching.Foundations.perp_pythagoras
#print axioms Teaching.Foundations.product_rule_slope
#print axioms Teaching.Foundations.dual_mul_comm
#print axioms Teaching.Foundations.dual_inv
#print axioms Teaching.Foundations.dual2_pow
#print axioms Teaching.Foundations.dual_pow_slope
#print axioms Teaching.Foundations.tangent_line
#print axioms Teaching.Foundations.newton_step
#print axioms Teaching.Foundations.f_eval_example
#print axioms Teaching.Foundations.slope_of_line
#print axioms Teaching.Foundations.intercept_from_point
#print axioms Teaching.Foundations.comp_inside_out
#print axioms Teaching.Foundations.linear_inverse
#print axioms Teaching.Foundations.same_height
#print axioms Teaching.Foundations.symmetric_about_vertex
#print axioms Teaching.Foundations.pow_inj
#print axioms Teaching.Foundations.sub_neg_eq_add
#print axioms Teaching.Foundations.neg_mul_neg'
#print axioms Teaching.Foundations.neg_mul'
#print axioms Teaching.Foundations.div_add_div'
#print axioms Teaching.Foundations.div_div_eq_mul_flip
#print axioms Teaching.Foundations.div_mul_div'
#print axioms Teaching.Foundations.pow_add'
#print axioms Teaching.Foundations.sqrt_unique
#print axioms Teaching.Foundations.percent_add
