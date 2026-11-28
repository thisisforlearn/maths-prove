/-
  ci_check.lean — strict post-build audit for Collatz.lean.
  Every printed assumption set must be a subset of {propext, Quot.sound}:
  these two are part of Lean's own logical foundation, not new assumptions.
  Every declaration in Collatz.lean is audited, not only the hard theorems.
-/
import Collatz

#check Collatz.CollatzConjecture
#check Collatz.ReachesOne
#check Collatz.step
#check Collatz.orbit

#print axioms Collatz.step
#print axioms Collatz.orbit
#print axioms Collatz.step_zero
#print axioms Collatz.step_one
#print axioms Collatz.step_two
#print axioms Collatz.step_four
#print axioms Collatz.orbit_zero
#print axioms Collatz.step_even
#print axioms Collatz.step_odd
#print axioms Collatz.step_pos
#print axioms Collatz.orbit_pos
#print axioms Collatz.step_step_of_odd
#print axioms Collatz.orbit_add
#print axioms Collatz.orbit_three_one
#print axioms Collatz.orbit_one_cycle
#print axioms Collatz.no_positive_fixed_point
#print axioms Collatz.step_eq_one
#print axioms Collatz.step_eq_two
#print axioms Collatz.step_eq_four
#print axioms Collatz.no_positive_two_cycle
#print axioms Collatz.no_other_three_cycle
#print axioms Collatz.no_positive_four_cycle
#print axioms Collatz.no_positive_five_cycle
#print axioms Collatz.no_other_six_cycle
#print axioms Collatz.no_other_seven_cycle
#print axioms Collatz.no_other_eight_cycle
#print axioms Collatz.no_other_nine_cycle
#print axioms Collatz.small_cycle_classification
#print axioms Collatz.orbit_two_of_mod_four_zero
#print axioms Collatz.orbit_two_of_mod_four_two
#print axioms Collatz.orbit_two_of_odd
#print axioms Collatz.reaches_one_even_iff
#print axioms Collatz.counterexample_even_half
#print axioms Collatz.orbit_two_three
#print axioms Collatz.orbit_four_three
#print axioms Collatz.orbit_two_cycle
#print axioms Collatz.orbit_four_cycle
#print axioms Collatz.cycle_members_period_three
#print axioms Collatz.orbit_step
#print axioms Collatz.reaches_one_step_iff
#print axioms Collatz.collatz_odd_descent_conditional
#print axioms Collatz.least_counterexample_is_odd
#print axioms Collatz.descent_mod_four_one
#print axioms Collatz.collatz_mod_four_descent_conditional
#print axioms Collatz.reaches_one_unbounded
#print axioms Collatz.collatz_conditional
#print axioms Collatz.odd_three_add_one_even
#print axioms Collatz.two_dvd_three_add_one
#print axioms Collatz.accelerated_odd_of_mod_four_three
#print axioms Collatz.accelerated_even_of_mod_four_one
#print axioms Collatz.step_pow_two_succ
#print axioms Collatz.orbit_pow_two
#print axioms Collatz.reaches_pow_two_double
#print axioms Collatz.ReachesOne
#print axioms Collatz.CollatzConjecture
#print axioms Collatz.reachesOneWithin
#print axioms Collatz.verifyRange
#print axioms Collatz.verified_first_1000
