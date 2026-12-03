/- Reproduce the actual complete types, axiom closures and signed boundary tests for round9 M4. -/
module
import RigidBodyFlatness
import Mathlib.Tactic

-- Raw geometry, the two real implicit solves, and the complete original four-actuator chart.
#check RigidBodyFlatness.M4.coupling_zero_iff_force_rank_one
#print axioms RigidBodyFlatness.M4.coupling_zero_iff_force_rank_one
#check RigidBodyFlatness.M4.exists_planarFrame
#print axioms RigidBodyFlatness.M4.exists_planarFrame
#check RigidBodyFlatness.M4.PlanarFrame.spectral_invariants
#print axioms RigidBodyFlatness.M4.PlanarFrame.spectral_invariants
#check RigidBodyFlatness.M4.PlanarFrame.spectral_ineq
#print axioms RigidBodyFlatness.M4.PlanarFrame.spectral_ineq
#check RigidBodyFlatness.M4.shifted_force_Q
#print axioms RigidBodyFlatness.M4.shifted_force_Q
#check RigidBodyFlatness.M4.PlanarFrame.shifted_force
#print axioms RigidBodyFlatness.M4.PlanarFrame.shifted_force
#check RigidBodyFlatness.M4.implicit_branch
#print axioms RigidBodyFlatness.M4.implicit_branch
#check RigidBodyFlatness.M4.Chart.normal_deriv_apply
#print axioms RigidBodyFlatness.M4.Chart.normal_deriv_apply
#check RigidBodyFlatness.M4.Chart.normal_bijective
#print axioms RigidBodyFlatness.M4.Chart.normal_bijective
#check RigidBodyFlatness.M4.Chart.normalBranch
#print axioms RigidBodyFlatness.M4.Chart.normalBranch
#check RigidBodyFlatness.M4.Chart.angle_deriv
#print axioms RigidBodyFlatness.M4.Chart.angle_deriv
#check RigidBodyFlatness.M4.Chart.angleBranch
#print axioms RigidBodyFlatness.M4.Chart.angleBranch
#check RigidBodyFlatness.M4.Chart.physical_equations
#print axioms RigidBodyFlatness.M4.Chart.physical_equations
#check RigidBodyFlatness.M4.Chart.Reference.inverse_order
#print axioms RigidBodyFlatness.M4.Chart.Reference.inverse_order
#check RigidBodyFlatness.M4.Chart.Reference.source_recovery
#print axioms RigidBodyFlatness.M4.Chart.Reference.source_recovery
#check RigidBodyFlatness.M4.Chart.Reference.dynamics
#print axioms RigidBodyFlatness.M4.Chart.Reference.dynamics
#check RigidBodyFlatness.M4.Chart.Reference.output_recovery
#print axioms RigidBodyFlatness.M4.Chart.Reference.output_recovery
#check RigidBodyFlatness.M4.regular_planar_chart
#print axioms RigidBodyFlatness.M4.regular_planar_chart
#check RigidBodyFlatness.M4.planar_rest_tests
#print axioms RigidBodyFlatness.M4.planar_rest_tests
#check RigidBodyFlatness.M4.geometric_tests
#print axioms RigidBodyFlatness.M4.geometric_tests

-- Every allowed fourth-order inverse and the true physical variation of its output jets.
#check RigidBodyFlatness.M4.Lower.rest_probe
#print axioms RigidBodyFlatness.M4.Lower.rest_probe
#check RigidBodyFlatness.M4.Lower.rest_descent
#print axioms RigidBodyFlatness.M4.Lower.rest_descent
#check RigidBodyFlatness.M4.Lower.rest_shifted_variation
#print axioms RigidBodyFlatness.M4.Lower.rest_shifted_variation
#check RigidBodyFlatness.M4.transverse_surjection
#print axioms RigidBodyFlatness.M4.transverse_surjection
#check RigidBodyFlatness.M4.rank_two_body
#print axioms RigidBodyFlatness.M4.rank_two_body
#check RigidBodyFlatness.M4.Lower.fourth_coeff
#print axioms RigidBodyFlatness.M4.Lower.fourth_coeff
#check RigidBodyFlatness.M4.Lower.third_square
#print axioms RigidBodyFlatness.M4.Lower.third_square
#check RigidBodyFlatness.M4.Lower.angular_coefficients
#print axioms RigidBodyFlatness.M4.Lower.angular_coefficients
#check RigidBodyFlatness.M4.Lower.transverse_coefficients
#print axioms RigidBodyFlatness.M4.Lower.transverse_coefficients
#check RigidBodyFlatness.M4.Lower.ChartData.row_at
#print axioms RigidBodyFlatness.M4.Lower.ChartData.row_at
#check RigidBodyFlatness.M4.Lower.ChartData.chart_planes
#print axioms RigidBodyFlatness.M4.Lower.ChartData.chart_planes
#check RigidBodyFlatness.M4.Lower.chart_tangent_plane
#print axioms RigidBodyFlatness.M4.Lower.chart_tangent_plane
#check RigidBodyFlatness.M4.Lower.maurer_cartan
#print axioms RigidBodyFlatness.M4.Lower.maurer_cartan
#check RigidBodyFlatness.M4.planar_constant_not_four
#print axioms RigidBodyFlatness.M4.planar_constant_not_four

-- Round9 local sharpness, the signed structural guarantee and both attained finite order branches.
#check RigidBodyFlatness.M4.planar_constant_order_upper
#print axioms RigidBodyFlatness.M4.planar_constant_order_upper
#check RigidBodyFlatness.M4.planar_constant_order_eq_five
#print axioms RigidBodyFlatness.M4.planar_constant_order_eq_five
#check RigidBodyFlatness.M4.geometric_order_upper
#print axioms RigidBodyFlatness.M4.geometric_order_upper
#check RigidBodyFlatness.M4.geometric_qMin_le_five
#print axioms RigidBodyFlatness.M4.geometric_qMin_le_five
#check RigidBodyFlatness.M4.signed_thrust_sufficient
#print axioms RigidBodyFlatness.M4.signed_thrust_sufficient
#check RigidBodyFlatness.M4.geometric_force_rank_ne_one
#print axioms RigidBodyFlatness.M4.geometric_force_rank_ne_one
#check RigidBodyFlatness.M4.constantWitness_spec
#print axioms RigidBodyFlatness.M4.constantWitness_spec
#check RigidBodyFlatness.M4.worstOrder_four
#print axioms RigidBodyFlatness.M4.worstOrder_four
#check RigidBodyFlatness.M4.worstOrder_five
#print axioms RigidBodyFlatness.M4.worstOrder_five
#check RigidBodyFlatness.M4.worstOrder_five_attained
#print axioms RigidBodyFlatness.M4.worstOrder_five_attained
#check RigidBodyFlatness.M4.finite_order_branches
#print axioms RigidBodyFlatness.M4.finite_order_branches

-- Expand the local design, the uniform design and the precise optimization domain.
#print RigidBodyFlatness.M4.Planar
#print RigidBodyFlatness.M4.ConstantAttitude
#print RigidBodyFlatness.M4.JetRegular
#print RigidBodyFlatness.Plant.PlaneMoments
#print RigidBodyFlatness.Geometric
#print RigidBodyFlatness.Guarantee
#print RigidBodyFlatness.worstOrder

open RigidBodyFlatness Matrix
open scoped Matrix.Norms.Elementwise

-- Every scalar thrust history, including arbitrary nonzero higher derivatives, has actual raw jets.
example (P : Plant) (β : ℝ) (hP : M4.Planar P β) (a : ℕ → ℝ) (h0 : a 0 ≠ 0) :
    ∃ j : MotionJet, M4.ConstantAttitude P j ∧ (∀ k, P.thrust (j.val.rotor k) = a k) ∧ qMin P j = 5 := by
  let raw (k : ℕ) := (M2.controlEquiv P).symm (a k,0)
  let j : MotionJet := ⟨⟨0,((0,0),(1,0)),raw⟩,by simp [ProperRotation]⟩
  have eq (k : ℕ) := (M2.controlEquiv P).apply_symm_apply (a k,0)
  have ft (k : ℕ) : P.thrust (j.val.rotor k) = a k := congrArg Prod.fst (eq k)
  have rest : M4.ConstantAttitude P j := ⟨rfl,fun k => congrArg Prod.snd (eq k)⟩
  exact ⟨j,rest,ft,M4.planar_constant_order_eq_five P j β hP rest ((ft 0).trans_ne h0)⟩

-- The local sharp result also specializes to the opposite side of the uniform sign test.
example (P : Plant) (β : ℝ) (hp : M4.Planar P β) (j : MotionJet)
    (hr : M4.ConstantAttitude P j) (hs : 0 < β * centerThrust P j) : qMin P j = 5 :=
  M4.planar_constant_order_eq_five P j β hp hr (right_ne_zero_of_mul hs.ne')

-- Instantiate the M1 theorem types at their exact physical inertia and nonzero-center quantifiers.
example (P : Plant) (_ : P.massMoment.PosSemidef) (μ : ℝ) (hn : μ ≠ 0) :
    (P.force.rank = 1 ∨ Geometric P μ) → Guarantee P μ :=
  M4.signed_thrust_sufficient P μ hn

example (P : Plant) (_ : P.massMoment.PosSemidef) (μ : ℝ) (hn : μ ≠ 0)
    (h : P.force.rank = 1 ∨ Geometric P μ) :
    worstOrder P μ = if P.force.rank = 1 then 4 else 5 :=
  M4.finite_order_branches P μ hn h
