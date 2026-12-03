/- Reproduce the complete statements, dependencies and axiom closures for round9 thm:positive. -/
module
import RigidBodyFlatness

set_option pp.deepTerms true

-- The exact original model, tangent geometry and analytic integration.
#check RigidBodyFlatness.M5.case_partition
#print axioms RigidBodyFlatness.M5.case_partition
#check RigidBodyFlatness.M5.hess_pair
#print axioms RigidBodyFlatness.M5.hess_pair
#check RigidBodyFlatness.M5.bordered_kernel
#print axioms RigidBodyFlatness.M5.bordered_kernel
#check RigidBodyFlatness.M5.AnalyticODE.analytic_implicit
#print axioms RigidBodyFlatness.M5.AnalyticODE.analytic_implicit
#check RigidBodyFlatness.M5.AnalyticODE.exists_analytic_integralCurve
#print axioms RigidBodyFlatness.M5.AnalyticODE.exists_analytic_integralCurve
#check RigidBodyFlatness.M5.AnalyticODE.exists_analytic_timeCurve
#print axioms RigidBodyFlatness.M5.AnalyticODE.exists_analytic_timeCurve
#check RigidBodyFlatness.M5.regular_arc
#print axioms RigidBodyFlatness.M5.regular_arc
#check RigidBodyFlatness.M5.BodyArc.raw_alloc
#print axioms RigidBodyFlatness.M5.BodyArc.raw_alloc
#check RigidBodyFlatness.M5.BodyArc.lift
#print axioms RigidBodyFlatness.M5.BodyArc.lift
#check RigidBodyFlatness.M5.Lift.analytic
#print axioms RigidBodyFlatness.M5.Lift.analytic
#check RigidBodyFlatness.M5.Lift.thrust_zero
#print axioms RigidBodyFlatness.M5.Lift.thrust_zero

-- The physical first variation, the arbitrary-chart obstruction and the all-orders witness.
#check RigidBodyFlatness.M5.flat_fullFormalRank
#print axioms RigidBodyFlatness.M5.flat_fullFormalRank
#check RigidBodyFlatness.M5.adjoint_input
#print axioms RigidBodyFlatness.M5.adjoint_input
#check RigidBodyFlatness.M5.adjoint_drift
#print axioms RigidBodyFlatness.M5.adjoint_drift
#check RigidBodyFlatness.M5.Lift.row_deriv
#print axioms RigidBodyFlatness.M5.Lift.row_deriv
#check RigidBodyFlatness.M5.Lift.row_nonzero
#print axioms RigidBodyFlatness.M5.Lift.row_nonzero
#check RigidBodyFlatness.M5.Lift.all_columns
#print axioms RigidBodyFlatness.M5.Lift.all_columns
#check RigidBodyFlatness.M5.Lift.rank_certificate
#print axioms RigidBodyFlatness.M5.Lift.rank_certificate
#check RigidBodyFlatness.M5.RankCertificate.deficient
#print axioms RigidBodyFlatness.M5.RankCertificate.deficient
#check RigidBodyFlatness.M5.BodyArc.singular_witness
#print axioms RigidBodyFlatness.M5.BodyArc.singular_witness

-- Case I, including positive mass moment, planar equality and the prescribed thrust multiplier.
#check RigidBodyFlatness.M5.physical_quadratic_norm
#print axioms RigidBodyFlatness.M5.physical_quadratic_norm
#check RigidBodyFlatness.M5.Block.candidate_norm
#print axioms RigidBodyFlatness.M5.Block.candidate_norm
#check RigidBodyFlatness.M5.multiplier_alternative
#print axioms RigidBodyFlatness.M5.multiplier_alternative
#check RigidBodyFlatness.M5.AxisFrame.isotropic_of_missed
#print axioms RigidBodyFlatness.M5.AxisFrame.isotropic_of_missed
#check RigidBodyFlatness.M5.isotropic_kernel_equation
#print axioms RigidBodyFlatness.M5.isotropic_kernel_equation
#check RigidBodyFlatness.M5.kernel_not_posDef
#print axioms RigidBodyFlatness.M5.kernel_not_posDef
#check RigidBodyFlatness.M5.mass_rank_two
#print axioms RigidBodyFlatness.M5.mass_rank_two
#check RigidBodyFlatness.M5.mass_mem_range
#print axioms RigidBodyFlatness.M5.mass_mem_range
#check RigidBodyFlatness.M5.Residual.spin_initial
#print axioms RigidBodyFlatness.M5.Residual.spin_initial
#check RigidBodyFlatness.M5.Residual.scalar_initial
#print axioms RigidBodyFlatness.M5.Residual.scalar_initial
#check RigidBodyFlatness.M5.Residual.skew_initial
#print axioms RigidBodyFlatness.M5.Residual.skew_initial
#check RigidBodyFlatness.M5.nondegenerate_initial
#print axioms RigidBodyFlatness.M5.nondegenerate_initial
#check RigidBodyFlatness.M5.nondegenerate_arc
#print axioms RigidBodyFlatness.M5.nondegenerate_arc
#check RigidBodyFlatness.M5.case_Ia_arc
#print axioms RigidBodyFlatness.M5.case_Ia_arc
#check RigidBodyFlatness.M5.case_Ib_axial_arc
#print axioms RigidBodyFlatness.M5.case_Ib_axial_arc
#check RigidBodyFlatness.M5.nondegenerate_singular_witness
#print axioms RigidBodyFlatness.M5.nondegenerate_singular_witness

-- Everywhere-degenerate Cases II and III, including all equality and zero-column branches.
#check RigidBodyFlatness.M5.Degenerate.caseII_mixed
#print axioms RigidBodyFlatness.M5.Degenerate.caseII_mixed
#check RigidBodyFlatness.M5.Degenerate.axis_slope_arc
#print axioms RigidBodyFlatness.M5.Degenerate.axis_slope_arc
#check RigidBodyFlatness.M5.Degenerate.second_of_intertwine
#print axioms RigidBodyFlatness.M5.Degenerate.second_of_intertwine
#check RigidBodyFlatness.M5.Degenerate.equality_axis
#print axioms RigidBodyFlatness.M5.Degenerate.equality_axis
#check RigidBodyFlatness.M5.Degenerate.boundary_action
#print axioms RigidBodyFlatness.M5.Degenerate.boundary_action
#check RigidBodyFlatness.M5.Degenerate.zero_mixed_arc
#print axioms RigidBodyFlatness.M5.Degenerate.zero_mixed_arc
#check RigidBodyFlatness.M5.Degenerate.caseII
#print axioms RigidBodyFlatness.M5.Degenerate.caseII
#check RigidBodyFlatness.M5.Degenerate.square_from_plant
#print axioms RigidBodyFlatness.M5.Degenerate.square_from_plant
#check RigidBodyFlatness.M5.Degenerate.nonzero_rho_arc
#print axioms RigidBodyFlatness.M5.Degenerate.nonzero_rho_arc
#check RigidBodyFlatness.M5.Degenerate.positive_null_arc
#print axioms RigidBodyFlatness.M5.Degenerate.positive_null_arc
#check RigidBodyFlatness.M5.Degenerate.affine_directions
#print axioms RigidBodyFlatness.M5.Degenerate.affine_directions
#check RigidBodyFlatness.M5.Degenerate.affine_axis_arc
#print axioms RigidBodyFlatness.M5.Degenerate.affine_axis_arc
#check RigidBodyFlatness.M5.Degenerate.caseIII_nonzero_column
#print axioms RigidBodyFlatness.M5.Degenerate.caseIII_nonzero_column
#check RigidBodyFlatness.M5.Degenerate.zero_shift_residual
#print axioms RigidBodyFlatness.M5.Degenerate.zero_shift_residual
#check RigidBodyFlatness.M5.Degenerate.zero_shift_choices
#print axioms RigidBodyFlatness.M5.Degenerate.zero_shift_choices
#check RigidBodyFlatness.M5.Degenerate.zero_shift_original_arc
#print axioms RigidBodyFlatness.M5.Degenerate.zero_shift_original_arc
#check RigidBodyFlatness.M5.Degenerate.Plane.exceptional_samples
#print axioms RigidBodyFlatness.M5.Degenerate.Plane.exceptional_samples
#check RigidBodyFlatness.M5.Degenerate.caseIII_zero_rho_column
#print axioms RigidBodyFlatness.M5.Degenerate.caseIII_zero_rho_column
#check RigidBodyFlatness.M5.Degenerate.caseIII
#print axioms RigidBodyFlatness.M5.Degenerate.caseIII
#check RigidBodyFlatness.M5.degenerate_zero_witness
#print axioms RigidBodyFlatness.M5.degenerate_zero_witness
#check RigidBodyFlatness.M5.degenerate_nonzero_witness
#print axioms RigidBodyFlatness.M5.degenerate_nonzero_witness

-- Reference sign and the two conclusions on the original force allocation.
#check RigidBodyFlatness.M5.reverse_thrust
#print axioms RigidBodyFlatness.M5.reverse_thrust
#check RigidBodyFlatness.M5.reverse_rhs
#print axioms RigidBodyFlatness.M5.reverse_rhs
#check RigidBodyFlatness.M5.reverse_geometric
#print axioms RigidBodyFlatness.M5.reverse_geometric
#check RigidBodyFlatness.M5.BodyArc.unreverse
#print axioms RigidBodyFlatness.M5.BodyArc.unreverse
#check RigidBodyFlatness.M5.geometric_opposite
#print axioms RigidBodyFlatness.M5.geometric_opposite
#check RigidBodyFlatness.M5.posDef_excludes_geometric
#print axioms RigidBodyFlatness.M5.posDef_excludes_geometric
#check RigidBodyFlatness.M5.positive_failure_arc
#print axioms RigidBodyFlatness.M5.positive_failure_arc
#check RigidBodyFlatness.M5.negative_failure_arc
#print axioms RigidBodyFlatness.M5.negative_failure_arc
#check RigidBodyFlatness.M5.signed_failure_certificate
#print axioms RigidBodyFlatness.M5.signed_failure_certificate
#check RigidBodyFlatness.M5.guarantee_iff
#print axioms RigidBodyFlatness.M5.guarantee_iff
#check RigidBodyFlatness.M5.posDef_guarantee_iff
#print axioms RigidBodyFlatness.M5.posDef_guarantee_iff
#check RigidBodyFlatness.M5.opposite_guarantees_iff
#print axioms RigidBodyFlatness.M5.opposite_guarantees_iff
#check RigidBodyFlatness.M5.signed_thrust_classification
#print axioms RigidBodyFlatness.M5.signed_thrust_classification

-- Unfold the mathematical hypotheses and the full target frozen in M1.
#print RigidBodyFlatness.M5.RegularInitial
#print RigidBodyFlatness.M5.BodyArc
#print RigidBodyFlatness.M5.RankCertificate
#print RigidBodyFlatness.AnalyticAtJet
#print RigidBodyFlatness.FullFormalRank
#print RigidBodyFlatness.Geometric
#print RigidBodyFlatness.Guarantee
#print RigidBodyFlatness.SignedThrustStatement

open RigidBodyFlatness

-- The certified witness must satisfy the two obstructions on exactly the same raw jet.
example (P : Plant) (h : P.massMoment.PosSemidef) (μ : ℝ) (hm : μ ≠ 0)
    (outside : ¬(P.force.rank=1 ∨ Geometric P μ)) :
    ∃ j : MotionJet, centerThrust P j=μ ∧ AnalyticAtJet P j ∧ M5.RankCertificate P j ∧ ¬FullFormalRank P j ∧ ¬FlatAt P j :=
  M5.signed_failure_certificate P h μ hm outside

-- A closed declaration with the precise unaltered M1 proposition type.
example : SignedThrustStatement := M5.signed_thrust_classification
