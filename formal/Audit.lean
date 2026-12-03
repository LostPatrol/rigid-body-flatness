/- Reprint the public proof interfaces, their transitive axioms, and the candidate statements. -/
module
import RigidBodyFlatness

-- A: normalization of the time Taylor jet, column recurrence, and consecutive determinant.
#check RigidBodyFlatness.Height.derivativeAt_eq_factorial_mul_coeff
#check RigidBodyFlatness.Height.derivativeAt_taylorAt
#check RigidBodyFlatness.Height.column_succ_eq
#check RigidBodyFlatness.Height.heightMinor_of_order_eq
#check RigidBodyFlatness.Height.heightMinor_taylorAt
#print axioms RigidBodyFlatness.Height.derivativeAt_eq_factorial_mul_coeff
#print axioms RigidBodyFlatness.Height.derivativeAt_taylorAt
#print axioms RigidBodyFlatness.Height.column_succ_eq
#print axioms RigidBodyFlatness.Height.heightMinor_of_order_eq
#print axioms RigidBodyFlatness.Height.heightMinor_taylorAt

-- B: the degree and sign, evaluation back on the real matrix, and the strict radius bound.
#check RigidBodyFlatness.Perturbation.minor_degree_leadingCoeff
#check RigidBodyFlatness.Perturbation.eval_minorPolynomial
#check RigidBodyFlatness.Perturbation.exists_small_nonzero_minor
#print axioms RigidBodyFlatness.Perturbation.minor_degree_leadingCoeff
#print axioms RigidBodyFlatness.Perturbation.eval_minorPolynomial
#print axioms RigidBodyFlatness.Perturbation.exists_small_nonzero_minor

-- C: local free-jet descent, complete inverse order, and its minimum over chart domains.
#check RigidBodyFlatness.OrderBridge.drop_highest
#check RigidBodyFlatness.OrderBridge.configuration_lowers_twice
#check RigidBodyFlatness.OrderBridge.freeD_congr_germ
#check RigidBodyFlatness.OrderBridge.orderFour_configuration
#check RigidBodyFlatness.FlatChart.completeOrderLE_inverseLevel
#check RigidBodyFlatness.qMin_spec
#print axioms RigidBodyFlatness.OrderBridge.drop_highest
#print axioms RigidBodyFlatness.OrderBridge.configuration_lowers_twice
#print axioms RigidBodyFlatness.OrderBridge.freeD_congr_germ
#print axioms RigidBodyFlatness.OrderBridge.orderFour_configuration
#print axioms RigidBodyFlatness.FlatChart.completeOrderLE_inverseLevel
#print axioms RigidBodyFlatness.qMin_spec

-- Model and statement audit. These commands expand the propositions without asserting them.
#print RigidBodyFlatness.Plant
#print RigidBodyFlatness.MotionJet
#print RigidBodyFlatness.FlatChart
#print RigidBodyFlatness.FlatChart.CompleteOrderLE
#print RigidBodyFlatness.FlatChart.ConfigThroughTwoAt
#print RigidBodyFlatness.OrderFourConfigurationStatement
#print RigidBodyFlatness.ParallelStatement
#print RigidBodyFlatness.SignedThrustStatement
#print RigidBodyFlatness.OptimalOrderStatement

-- Recheck the two endpoints with the same index and sign conventions as the source.
open RigidBodyFlatness in
example (h : PowerSeries ℝ) (h₀ : h.order = 0) :
    Height.heightMinor h 0 = -(PowerSeries.constantCoeff h) ^ 2 ∧ Height.heightMinor h 0 ≠ 0 := by
  simpa [Height.derivativeAt] using Height.heightMinor_of_order_eq h 0 h₀

open RigidBodyFlatness.Perturbation in
example (f₁ f₂ : ℕ → ℝ) (r : ℝ) (hr : 0 < r) :
    ∃ ε : ℝ, ε ≠ 0 ∧ |ε| < r ∧ (coefficientMatrix 2 f₁ f₂ ε).det ≠ 0 :=
  exists_small_nonzero_minor 2 (by decide) f₁ f₂ r hr
