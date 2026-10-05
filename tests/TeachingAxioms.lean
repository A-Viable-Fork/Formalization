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
