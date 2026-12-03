/- Reproduce M2 theorem types and transitive axioms, including both signed branches. -/
module
import RigidBodyFlatness

-- Raw allocation, signed force, and the actual Cayley spin patch.
#check RigidBodyFlatness.M2.controlEquiv
#check RigidBodyFlatness.M2.controlEquiv_apply
#check RigidBodyFlatness.M2.force_split
#check RigidBodyFlatness.M2.parallel_acceleration
#check RigidBodyFlatness.M2.signed_recover
#check RigidBodyFlatness.M2.decode_after_encode
#check RigidBodyFlatness.M2.encode_after_decode
#check RigidBodyFlatness.M2.attitudePatch
#check RigidBodyFlatness.M2.exists_rotation_curve
#print axioms RigidBodyFlatness.M2.controlEquiv
#print axioms RigidBodyFlatness.M2.controlEquiv_apply
#print axioms RigidBodyFlatness.M2.force_split
#print axioms RigidBodyFlatness.M2.parallel_acceleration
#print axioms RigidBodyFlatness.M2.signed_recover
#print axioms RigidBodyFlatness.M2.decode_after_encode
#print axioms RigidBodyFlatness.M2.encode_after_decode
#print axioms RigidBodyFlatness.M2.attitudePatch
#print axioms RigidBodyFlatness.M2.exists_rotation_curve

-- Finite inverse, both physical open domains, and prolongation of both identities.
#check RigidBodyFlatness.M2.parallelInverse
#check RigidBodyFlatness.M2.parallel_forward_smooth
#check RigidBodyFlatness.M2.parallel_inverse_smooth
#check RigidBodyFlatness.M2.parallel_forward_into
#check RigidBodyFlatness.M2.parallel_inverse_into
#check RigidBodyFlatness.M2.parallel_physical
#check RigidBodyFlatness.M2.parallel_dynamics
#check RigidBodyFlatness.M2.parallel_motion_zero
#check RigidBodyFlatness.M2.parallel_output_zero
#check RigidBodyFlatness.Prolongation.recover_motion
#check RigidBodyFlatness.Prolongation.recover_output
#check RigidBodyFlatness.ChartMaps.prolongFlatChart
#check RigidBodyFlatness.M2.parallelChart
#check RigidBodyFlatness.M2.parallel_nonzero_order_upper
#print axioms RigidBodyFlatness.M2.parallelInverse
#print axioms RigidBodyFlatness.M2.parallel_forward_smooth
#print axioms RigidBodyFlatness.M2.parallel_inverse_smooth
#print axioms RigidBodyFlatness.M2.parallel_forward_into
#print axioms RigidBodyFlatness.M2.parallel_inverse_into
#print axioms RigidBodyFlatness.M2.parallel_physical
#print axioms RigidBodyFlatness.M2.parallel_dynamics
#print axioms RigidBodyFlatness.M2.parallel_motion_zero
#print axioms RigidBodyFlatness.M2.parallel_output_zero
#print axioms RigidBodyFlatness.Prolongation.recover_motion
#print axioms RigidBodyFlatness.Prolongation.recover_output
#print axioms RigidBodyFlatness.ChartMaps.prolongFlatChart
#print axioms RigidBodyFlatness.M2.parallelChart
#print axioms RigidBodyFlatness.M2.parallel_nonzero_order_upper

-- Weighted variations, the arbitrary-chart obstruction, and independent translations.
#check RigidBodyFlatness.WeightedObstruction.vertical_commute
#check RigidBodyFlatness.WeightedObstruction.coefficient_eq
#check RigidBodyFlatness.WeightedObstruction.weighted_descent
#check RigidBodyFlatness.M2.orderThree_dynamics_germ
#check RigidBodyFlatness.M2.position_plane_of_coefficients
#check RigidBodyFlatness.M2.position_slots_in_proper_plane
#check RigidBodyFlatness.M2.position_variations_surjective
#check RigidBodyFlatness.M2.parallel_not_orderThree
#check RigidBodyFlatness.M2.parallel_nonzero_order_lower
#print axioms RigidBodyFlatness.WeightedObstruction.vertical_commute
#print axioms RigidBodyFlatness.WeightedObstruction.coefficient_eq
#print axioms RigidBodyFlatness.WeightedObstruction.weighted_descent
#print axioms RigidBodyFlatness.M2.orderThree_dynamics_germ
#print axioms RigidBodyFlatness.M2.position_plane_of_coefficients
#print axioms RigidBodyFlatness.M2.position_slots_in_proper_plane
#print axioms RigidBodyFlatness.M2.position_variations_surjective
#print axioms RigidBodyFlatness.M2.parallel_not_orderThree
#print axioms RigidBodyFlatness.M2.parallel_nonzero_order_lower

-- Formal operators tested on all Taylor variations, with finite channels and free outputs.
#check RigidBodyFlatness.WeightedOperator.act_eq_sum
#check RigidBodyFlatness.WeightedOperator.compare_coefficients
#check RigidBodyFlatness.WeightedOperator.derivativeAt_product
#check RigidBodyFlatness.WeightedOperator.center_vanishes_of_support
#check RigidBodyFlatness.WeightedOperator.center_vanishes
#check RigidBodyFlatness.WeightedOperator.order_witness
#check RigidBodyFlatness.WeightedOperator.row_order_witness
#print axioms RigidBodyFlatness.WeightedOperator.act_eq_sum
#print axioms RigidBodyFlatness.WeightedOperator.compare_coefficients
#print axioms RigidBodyFlatness.WeightedOperator.derivativeAt_product
#print axioms RigidBodyFlatness.WeightedOperator.center_vanishes_of_support
#print axioms RigidBodyFlatness.WeightedOperator.center_vanishes
#print axioms RigidBodyFlatness.WeightedOperator.order_witness
#print axioms RigidBodyFlatness.WeightedOperator.row_order_witness

-- Minimization over every permitted flat chart.
#check RigidBodyFlatness.FlatChart.CompleteOrderLE.mono
#check RigidBodyFlatness.qMin_spec
#check RigidBodyFlatness.M2.parallel_nonzero_order_eq_four
#print axioms RigidBodyFlatness.FlatChart.CompleteOrderLE.mono
#print axioms RigidBodyFlatness.qMin_spec
#print axioms RigidBodyFlatness.M2.parallel_nonzero_order_eq_four

-- Inspect the quantified chart obligations and the complete order on the source and target cylinders.
#print RigidBodyFlatness.ChartMaps.FiniteChecks
#print RigidBodyFlatness.FlatChart
#print RigidBodyFlatness.FlatChart.CompleteOrderLE
#print RigidBodyFlatness.qMin

-- Exercise the theorem independently on either strict sign, with unrestricted reference data.
open RigidBodyFlatness in
example (P : Plant) (j : MotionJet) (hC : P.coupling = 0) (hp : 0 < centerThrust P j) :
    qMin P j = 4 := M2.parallel_nonzero_order_eq_four P j hC hp.ne'

open RigidBodyFlatness in
example (P : Plant) (j : MotionJet) (hC : P.coupling = 0) (hn : centerThrust P j < 0) :
    qMin P j = 4 := M2.parallel_nonzero_order_eq_four P j hC hn.ne

-- Realize a prescribed signed thrust with original rotor data at an identity-attitude reference.
open RigidBodyFlatness in
example (P : Plant) (hC : P.coupling = 0) (μ : ℝ) (hμ : μ ≠ 0) :
    ∃ j : MotionJet, centerThrust P j = μ ∧ qMin P j = 4 := by
  let u := (M2.controlEquiv P).symm (μ, 0)
  let j : MotionJet := ⟨⟨0, ((0, 0), (1, 0)), fun k => if k = 0 then u else 0⟩,
    by simp [ProperRotation]⟩
  have hu := congrArg Prod.fst ((M2.controlEquiv P).apply_symm_apply (μ, 0))
  have hj : centerThrust P j = μ := by
    change P.thrust u = μ
    exact hu
  exact ⟨j, hj, M2.parallel_nonzero_order_eq_four P j hC (by rwa [hj])⟩
