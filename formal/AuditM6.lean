/- Complete signatures, original proposition bodies, and transitive axiom audits for the round9 final acceptance. -/
module
import RigidBodyFlatness

set_option pp.deepTerms true
set_option pp.proofs false

-- The definitions expose the physical slice, order conventions and both scopes of Theorem 3.
#print RigidBodyFlatness.FlatChart.CompleteOrderLE
#print RigidBodyFlatness.FullFormalRank
#print RigidBodyFlatness.qMin
#print RigidBodyFlatness.worstOrder
#print RigidBodyFlatness.LocallyUnbounded
#print RigidBodyFlatness.Guarantee
#print RigidBodyFlatness.Geometric
#print RigidBodyFlatness.ParallelStatement
#print RigidBodyFlatness.SignedThrustStatement
#print RigidBodyFlatness.OptimalOrderStatement

-- Earlier-stage inputs checked against the locked round9 statements.
#check RigidBodyFlatness.Height.heightMinor_of_order_eq
#print axioms RigidBodyFlatness.Height.heightMinor_of_order_eq
#check RigidBodyFlatness.Perturbation.minor_degree_leadingCoeff
#print axioms RigidBodyFlatness.Perturbation.minor_degree_leadingCoeff
#check RigidBodyFlatness.Perturbation.exists_small_nonzero_minor
#print axioms RigidBodyFlatness.Perturbation.exists_small_nonzero_minor
#check RigidBodyFlatness.OrderBridge.orderFour_configuration
#print axioms RigidBodyFlatness.OrderBridge.orderFour_configuration
#check RigidBodyFlatness.M2.parallel_nonzero_order_eq_four
#print axioms RigidBodyFlatness.M2.parallel_nonzero_order_eq_four
#check RigidBodyFlatness.WeightedOperator.center_vanishes_of_support
#print axioms RigidBodyFlatness.WeightedOperator.center_vanishes_of_support
#check RigidBodyFlatness.M3.axisRank_six_select
#print axioms RigidBodyFlatness.M3.axisRank_six_select
#check RigidBodyFlatness.M3.axis_flat
#print axioms RigidBodyFlatness.M3.axis_flat
#check RigidBodyFlatness.M4.planar_constant_order_eq_five
#print axioms RigidBodyFlatness.M4.planar_constant_order_eq_five
#check RigidBodyFlatness.M4.worstOrder_four
#print axioms RigidBodyFlatness.M4.worstOrder_four
#check RigidBodyFlatness.M4.worstOrder_five_attained
#print axioms RigidBodyFlatness.M4.worstOrder_five_attained
#check RigidBodyFlatness.M4.finite_order_branches
#print axioms RigidBodyFlatness.M4.finite_order_branches
#check RigidBodyFlatness.M5.signed_failure_certificate
#print axioms RigidBodyFlatness.M5.signed_failure_certificate

-- The infinite raw annihilator and its canonical spatial affine row.
#check RigidBodyFlatness.M6.rank_certificate_of_deficient
#print axioms RigidBodyFlatness.M6.rank_certificate_of_deficient
#check RigidBodyFlatness.M6.affine_row_of_deficient
#print axioms RigidBodyFlatness.M6.affine_row_of_deficient
#check RigidBodyFlatness.M6.AffineRow.row_ne_zero
#print axioms RigidBodyFlatness.M6.AffineRow.row_ne_zero
#check RigidBodyFlatness.M6.pureThrust_column
#print axioms RigidBodyFlatness.M6.pureThrust_column
#check RigidBodyFlatness.M6.AffineRow.thrust_zero
#print axioms RigidBodyFlatness.M6.AffineRow.thrust_zero
#check RigidBodyFlatness.M6.AffineRow.canonical
#print axioms RigidBodyFlatness.M6.AffineRow.canonical
#check RigidBodyFlatness.M6.AffineRow.thrust_derivatives
#print axioms RigidBodyFlatness.M6.AffineRow.thrust_derivatives
#check RigidBodyFlatness.M6.AffineRow.body_derivatives
#print axioms RigidBodyFlatness.M6.AffineRow.body_derivatives
#check RigidBodyFlatness.M6.AffineRow.angular_derivatives
#print axioms RigidBodyFlatness.M6.AffineRow.angular_derivatives
#check RigidBodyFlatness.M6.shearT_deriv
#print axioms RigidBodyFlatness.M6.shearT_deriv
#check RigidBodyFlatness.M6.shearRow_eq_adjoint
#print axioms RigidBodyFlatness.M6.shearRow_eq_adjoint
#check RigidBodyFlatness.M6.SpatialAffine.angularWeight_eq_shear
#print axioms RigidBodyFlatness.M6.SpatialAffine.angularWeight_eq_shear
#check RigidBodyFlatness.M6.SpatialAffine.colObs_succ
#print axioms RigidBodyFlatness.M6.SpatialAffine.colObs_succ

-- The actual raw jet, the six slope columns, and the two-sided flat chart.
#check RigidBodyFlatness.M6.analytic_same_prefix
#print axioms RigidBodyFlatness.M6.analytic_same_prefix
#check RigidBodyFlatness.M6.bump_prefix
#print axioms RigidBodyFlatness.M6.bump_prefix
#check RigidBodyFlatness.M6.axis_rank_of_slope_minor
#print axioms RigidBodyFlatness.M6.axis_rank_of_slope_minor
#check RigidBodyFlatness.M6.perturb_rotation
#print axioms RigidBodyFlatness.M6.perturb_rotation
#check RigidBodyFlatness.M6.rotor_congr
#print axioms RigidBodyFlatness.M6.rotor_congr
#check RigidBodyFlatness.M6.original_rotors
#print axioms RigidBodyFlatness.M6.original_rotors
#check RigidBodyFlatness.M6.RawPath.axis_taylor
#print axioms RigidBodyFlatness.M6.RawPath.axis_taylor
#check RigidBodyFlatness.M6.realize_rotation
#print axioms RigidBodyFlatness.M6.realize_rotation
#check RigidBodyFlatness.M6.full_axis_path
#print axioms RigidBodyFlatness.M6.full_axis_path
#check RigidBodyFlatness.M6.full_axis_same_prefix
#print axioms RigidBodyFlatness.M6.full_axis_same_prefix
#check RigidBodyFlatness.M6.analytic_axis_prefix
#print axioms RigidBodyFlatness.M6.analytic_axis_prefix

-- The weighted test for every chart and its strict order bound on the same perturbed jet.
#check RigidBodyFlatness.M6.chart_slot_weighted
#print axioms RigidBodyFlatness.M6.chart_slot_weighted
#check RigidBodyFlatness.M6.completeOrder_prefixSpan
#print axioms RigidBodyFlatness.M6.completeOrder_prefixSpan
#check RigidBodyFlatness.M6.varColumn_prefix
#print axioms RigidBodyFlatness.M6.varColumn_prefix
#check RigidBodyFlatness.M6.covector_lt_qMin
#print axioms RigidBodyFlatness.M6.covector_lt_qMin
#check RigidBodyFlatness.M6.prefix_order_lower
#print axioms RigidBodyFlatness.M6.prefix_order_lower
#check RigidBodyFlatness.M6.SpatialAffine.thrustObs_iter_eval
#print axioms RigidBodyFlatness.M6.SpatialAffine.thrustObs_iter_eval
#check RigidBodyFlatness.M6.SpatialAffine.angularObs_iter_eval
#print axioms RigidBodyFlatness.M6.SpatialAffine.angularObs_iter_eval
#check RigidBodyFlatness.M6.SpatialAffine.angular_zero_iff
#print axioms RigidBodyFlatness.M6.SpatialAffine.angular_zero_iff
#check RigidBodyFlatness.M6.SpatialAffine.weighted_columns_zero
#print axioms RigidBodyFlatness.M6.SpatialAffine.weighted_columns_zero
#check RigidBodyFlatness.M6.SpatialAffine.weighted_not_completeOrder
#print axioms RigidBodyFlatness.M6.SpatialAffine.weighted_not_completeOrder
#check RigidBodyFlatness.M6.SpatialAffine.weighted_spatial_lt_qMin
#print axioms RigidBodyFlatness.M6.SpatialAffine.weighted_spatial_lt_qMin
#check RigidBodyFlatness.M6.SpatialAffine.thrust_prefix
#print axioms RigidBodyFlatness.M6.SpatialAffine.thrust_prefix
#check RigidBodyFlatness.M6.AffineRow.weighted_prefix
#print axioms RigidBodyFlatness.M6.AffineRow.weighted_prefix
#check RigidBodyFlatness.M6.deficient_weighted_certificate
#print axioms RigidBodyFlatness.M6.deficient_weighted_certificate
#check RigidBodyFlatness.M6.flat_perturbations
#print axioms RigidBodyFlatness.M6.flat_perturbations

-- Arbitrary physical neighborhoods, the signed supremum and the zero-thrust boundary.
#check RigidBodyFlatness.M6.locally_unbounded
#print axioms RigidBodyFlatness.M6.locally_unbounded
#check RigidBodyFlatness.M6.neighborhood_perturbation
#print axioms RigidBodyFlatness.M6.neighborhood_perturbation
#check RigidBodyFlatness.M6.flat_qMin_lt_top
#print axioms RigidBodyFlatness.M6.flat_qMin_lt_top
#check RigidBodyFlatness.M6.slice_of_locallyUnbounded
#print axioms RigidBodyFlatness.M6.slice_of_locallyUnbounded
#check RigidBodyFlatness.M6.worstOrder_of_locallyUnbounded
#print axioms RigidBodyFlatness.M6.worstOrder_of_locallyUnbounded
#check RigidBodyFlatness.M6.worstOrder_infinite
#print axioms RigidBodyFlatness.M6.worstOrder_infinite
#check RigidBodyFlatness.M6.signed_slice_order
#print axioms RigidBodyFlatness.M6.signed_slice_order
#check RigidBodyFlatness.M6.free_fall_certificate
#print axioms RigidBodyFlatness.M6.free_fall_certificate
#check RigidBodyFlatness.M6.free_fall_neighborhood
#print axioms RigidBodyFlatness.M6.free_fall_neighborhood
#check RigidBodyFlatness.M6.worstOrder_zero_thrust
#print axioms RigidBodyFlatness.M6.worstOrder_zero_thrust

-- The three complete, assumption-audited statements and their transitive axiom closures.
#check RigidBodyFlatness.M3.parallel_flat_locus
#print axioms RigidBodyFlatness.M3.parallel_flat_locus
#check RigidBodyFlatness.M3.parallelStatement
#print axioms RigidBodyFlatness.M3.parallelStatement
#check RigidBodyFlatness.M5.signed_thrust_classification
#print axioms RigidBodyFlatness.M5.signed_thrust_classification
#check RigidBodyFlatness.M6.optimal_inverse_orders
#print axioms RigidBodyFlatness.M6.optimal_inverse_orders

-- The same public declarations inhabit all three frozen M1 proposition types.
example : RigidBodyFlatness.ParallelStatement := RigidBodyFlatness.M3.parallelStatement
example : RigidBodyFlatness.SignedThrustStatement := RigidBodyFlatness.M5.signed_thrust_classification
example : RigidBodyFlatness.OptimalOrderStatement := RigidBodyFlatness.M6.optimal_inverse_orders
