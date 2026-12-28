module

public import P10X.Criterion
public import P10.MixedRiskGuess
public import P10.MixedCost
public import P10.ToleranceStrict

/- Statements of the selected declarations, followed by their axiom reports. -/
set_option pp.maxSteps 1000000
set_option pp.deepTerms true
set_option pp.proofs true
#check P10.Arc.complementary_count
#check P10.Arc.equalLaw_apply
#check P10.Arc.grid_cost
#check P10.Arc.null_of_irrational_cover
#check P10.Arc.rational_period
#check P10.Two.Diffuse.countable_null
#check P10.Two.best_size
#check P10.Two.diffuse_of_coverage
#check P10.Two.diffuse_of_null
#check P10.Two.finite_component
#check P10.Two.finite_law_iff_rational
#check P10.Two.finite_mixture
#check P10.Two.finite_strict_of_irrational
#check P10.Two.finite_tests_strict
#check P10.Two.grid_component
#check P10.Two.irrational_phase
#check P10.Two.minimizer_diffuse
#check P10.Two.minimizer_exists
#check P10.Two.normalized_irrational
#check P10.Two.phase_value
#check P10.Two.rational_minimizer
#check P10.Two.three_diffuse
#check P10.Two.three_finite_tests_strict
#check P10.Two.three_irrational
#check P10.Two.three_minimizer_diffuse
#check P10.Two.three_value
#check P10.Two.unrestricted_diffuse
#check P10.Mixed.miss_hidden
#check P10.Mixed.count_unread
#check P10.Mixed.count_omitted
#check P10.Mixed.missed_open
#check P10.Mixed.pair_cost_le
#check P10.Mixed.angular_open
#check P10.Mixed.least
#check P10.Mixed.expected_misses
#check P10.Mixed.spread
#check P10.Mixed.sign_cover
#check P10.Mixed.real_lower
#check P10.Mixed.complex_lower
#check P10.Mixed.clipped_lower
#check P10.Mixed.real_any
#check P10.Mixed.complex_any
#check P10.Mixed.clipped_any
#check P10.Mixed.miss_iff
#check P10.Mixed.mask_omitted
#check P10.Mixed.plan_omits_one
#check P10.Mixed.target_one
#check P10.Mixed.simulate
#check P10.Mixed.value_one
#check P10.Mixed.least_one
#check P10.Mixed.phase_guess
#check P10.Mixed.wide_guess
#check P10.Mixed.real_guess
#check P10.Mixed.complex_guess
#check P10.Mixed.clipped_guess
#check P10.Mixed.strict_guess
#check P10.PairCost.revealed_le
#check P10.PairCost.replace_trace
#check P10.PairCost.entries_suffice
#check P10.PairCost.charged_action
#check P10.PairCost.charged_least
#check P10.PairCost.window_exact
#check P10.PairCost.required_le
#check P10.PairCost.zero_risk
#check P10.PairCost.free_risk
#check P10.PairCost.invert
#check P10.PairCost.prescribed
#check P10.Window.baseline
#check P10.Window.common_exact
#check P10.Window.common_lower
#check P10.Window.complex_exact
#check P10.Window.complex_iff
#check P10.Window.complex_lower
#check P10.Window.envelope_bound
#check P10.Window.incompatible
#check P10.Window.joint_trace
#check P10.Window.missed_relabel
#check P10.Window.optimal_plan
#check P10.Window.other_pair
#check P10.Window.pair_obstruction
#check P10.Window.prescribed_columns
#check P10.Window.prescribed_entries
#check P10.Window.real_iff
#check P10.Window.saved_term
#check P10.Window.separating_plan
#check P10.Window.strict_average
#check P10.Window.strict_game
#check P10.Window.strict_service
#check P10.Window.support_or_zero
#check P10.Window.symmetric_bound
#check P10.Window.symmetric_sum
#check P10.Window.transitive_edges
#check P10.Window.unique_phase
#check P10.Window.universal_upper

#print axioms P10.Arc.complementary_count
#print axioms P10.Arc.equalLaw_apply
#print axioms P10.Arc.grid_cost
#print axioms P10.Arc.null_of_irrational_cover
#print axioms P10.Arc.rational_period
#print axioms P10.Two.Diffuse.countable_null
#print axioms P10.Two.best_size
#print axioms P10.Two.diffuse_of_coverage
#print axioms P10.Two.diffuse_of_null
#print axioms P10.Two.finite_component
#print axioms P10.Two.finite_law_iff_rational
#print axioms P10.Two.finite_mixture
#print axioms P10.Two.finite_strict_of_irrational
#print axioms P10.Two.finite_tests_strict
#print axioms P10.Two.grid_component
#print axioms P10.Two.irrational_phase
#print axioms P10.Two.minimizer_diffuse
#print axioms P10.Two.minimizer_exists
#print axioms P10.Two.normalized_irrational
#print axioms P10.Two.phase_value
#print axioms P10.Two.rational_minimizer
#print axioms P10.Two.three_diffuse
#print axioms P10.Two.three_finite_tests_strict
#print axioms P10.Two.three_irrational
#print axioms P10.Two.three_minimizer_diffuse
#print axioms P10.Two.three_value
#print axioms P10.Two.unrestricted_diffuse
#print axioms P10.Mixed.miss_hidden
#print axioms P10.Mixed.count_unread
#print axioms P10.Mixed.count_omitted
#print axioms P10.Mixed.missed_open
#print axioms P10.Mixed.pair_cost_le
#print axioms P10.Mixed.angular_open
#print axioms P10.Mixed.least
#print axioms P10.Mixed.expected_misses
#print axioms P10.Mixed.spread
#print axioms P10.Mixed.sign_cover
#print axioms P10.Mixed.real_lower
#print axioms P10.Mixed.complex_lower
#print axioms P10.Mixed.clipped_lower
#print axioms P10.Mixed.real_any
#print axioms P10.Mixed.complex_any
#print axioms P10.Mixed.clipped_any
#print axioms P10.Mixed.miss_iff
#print axioms P10.Mixed.mask_omitted
#print axioms P10.Mixed.plan_omits_one
#print axioms P10.Mixed.target_one
#print axioms P10.Mixed.simulate
#print axioms P10.Mixed.value_one
#print axioms P10.Mixed.least_one
#print axioms P10.Mixed.phase_guess
#print axioms P10.Mixed.wide_guess
#print axioms P10.Mixed.real_guess
#print axioms P10.Mixed.complex_guess
#print axioms P10.Mixed.clipped_guess
#print axioms P10.Mixed.strict_guess
#print axioms P10.PairCost.revealed_le
#print axioms P10.PairCost.replace_trace
#print axioms P10.PairCost.entries_suffice
#print axioms P10.PairCost.charged_action
#print axioms P10.PairCost.charged_least
#print axioms P10.PairCost.window_exact
#print axioms P10.PairCost.required_le
#print axioms P10.PairCost.zero_risk
#print axioms P10.PairCost.free_risk
#print axioms P10.PairCost.invert
#print axioms P10.PairCost.prescribed
#print axioms P10.Window.baseline
#print axioms P10.Window.common_exact
#print axioms P10.Window.common_lower
#print axioms P10.Window.complex_exact
#print axioms P10.Window.complex_iff
#print axioms P10.Window.complex_lower
#print axioms P10.Window.envelope_bound
#print axioms P10.Window.incompatible
#print axioms P10.Window.joint_trace
#print axioms P10.Window.missed_relabel
#print axioms P10.Window.optimal_plan
#print axioms P10.Window.other_pair
#print axioms P10.Window.pair_obstruction
#print axioms P10.Window.prescribed_columns
#print axioms P10.Window.prescribed_entries
#print axioms P10.Window.real_iff
#print axioms P10.Window.saved_term
#print axioms P10.Window.separating_plan
#print axioms P10.Window.strict_average
#print axioms P10.Window.strict_game
#print axioms P10.Window.strict_service
#print axioms P10.Window.support_or_zero
#print axioms P10.Window.symmetric_bound
#print axioms P10.Window.symmetric_sum
#print axioms P10.Window.transitive_edges
#print axioms P10.Window.unique_phase
#print axioms P10.Window.universal_upper
