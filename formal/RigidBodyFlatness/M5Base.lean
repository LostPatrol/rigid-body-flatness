/- The original quadratic action, its tangent Hessian and analytic constrained body motion for round9 §5.2. -/
module
public import RigidBodyFlatness.M4PlanarForce
public import RigidBodyFlatness.M4Allocation
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace RigidBodyFlatness.M5
open Matrix Filter
open scoped Topology Matrix.Norms.Elementwise

/-- The transverse coupling tensor calculated from the original allocations and inertia. -/
def Mc (P : Plant) : Mat3 := P.mass⁻¹ • (P.coupling * P.inertia)

/-- Polarization of the actual homogeneous quadratic force. -/
def polar (P : Plant) (u v : V3) : V3 := M4.Q P (u+v) - M4.Q P u - M4.Q P v

/-- The Hessian of the quadratic scalar readout in the body direction n. -/
def hess (P : Plant) (n : V3) : Mat3 := Matrix.of fun i k =>
  n ⬝ᵥ polar P (Pi.single i 1) (Pi.single k 1)

/-- Determinant on the ordered pair of constrained tangent directions (n,a). -/
def detK (P : Plant) (n : V3) : ℝ :=
  (n ⬝ᵥ (hess P n *ᵥ n))*(P.axis ⬝ᵥ (hess P n *ᵥ P.axis)) - (n ⬝ᵥ (hess P n *ᵥ P.axis))^2

/-- Degeneracy throughout the physical horizontal unit circle. -/
def TangentDegenerate (P : Plant) : Prop :=
  ∀ n : V3, n ⬝ᵥ n = 1 → n ⬝ᵥ P.axis = 0 → detK P n = 0

/-- Body angular momentum of the affine constrained action. -/
def momentum (P : Plant) (n r w : V3) : V3 := hess P n *ᵥ w - (Mc P)ᵀ *ᵥ r

/-- Euler–Lagrange residual before adding the physical signed thrust multiplier. -/
def EL (P : Plant) (n r w dw : V3) : V3 :=
  M4.Q P w ⨯₃ n - ((Mc P *ᵥ w) ⨯₃ r) + (momentum P n r w) ⨯₃ w -
    (hess P (r-w ⨯₃ n) *ᵥ w + hess P n *ᵥ dw + (Mc P)ᵀ *ᵥ (w ⨯₃ r))

/-- Initial data, through one angular acceleration, on the nonsingular constraint surface. -/
def RegularInitial (P : Plant) (μ : ℝ) : Prop :=
  ∃ n r w dw : V3, n ⬝ᵥ n = 1 ∧ n ⬝ᵥ P.axis = 0 ∧ P.axis ⬝ᵥ (r-w ⨯₃ n) = 0 ∧
    P.axis ⬝ᵥ (-(w ⨯₃ r)-dw ⨯₃ n-w ⨯₃ (r-w ⨯₃ n)) = 0 ∧
    EL P n r w dw + μ • (P.axis ⨯₃ n) = 0 ∧ detK P n ≠ 0

/-- The local analytic constrained motion in body coordinates, before integrating the original plant. -/
structure BodyArc (P : Plant) (μ : ℝ) where
  /-- The body components of the affine inertial adjoint. -/
  n : ℝ → V3
  /-- The body components of its constant inertial slope. -/
  r : ℝ → V3
  /-- The body's angular velocity. -/
  w : ℝ → V3
  /-- The angular constraint multiplier in signed thrust units. -/
  thrust : ℝ → ℝ
  /-- All four histories are analytic on one neighborhood. -/
  regular : ∀ᶠ t in 𝓝 0, AnalyticAt ℝ n t ∧ AnalyticAt ℝ r t ∧ AnalyticAt ℝ w t ∧ AnalyticAt ℝ thrust t
  /-- Initial adjoint normalized without changing the homogeneous action equation. -/
  unit : n 0 ⬝ᵥ n 0 = 1
  /-- The prescribed reference thrust. -/
  center : thrust 0 = μ
  /-- Affineness in space, orthogonality to the thrust axis, and constrained stationarity. -/
  equations : ∀ᶠ t in 𝓝 0, HasDerivAt n (r t - w t ⨯₃ n t) t ∧ HasDerivAt r (-(w t ⨯₃ r t)) t ∧
    n t ⬝ᵥ P.axis = 0 ∧ EL P (n t) (r t) (w t) (deriv w t) + thrust t • (P.axis ⨯₃ n t) = 0

/-- These three branches partition all physical parameter values, including Hessian equality. -/
theorem case_partition (P : Plant) :
    (∃ n : V3, n ⬝ᵥ n=1 ∧ n ⬝ᵥ P.axis=0 ∧ detK P n ≠ 0) ∨
    (TangentDegenerate P ∧ M4.Q P P.axis = 0) ∨ (TangentDegenerate P ∧ M4.Q P P.axis ≠ 0) := by
  by_cases h : TangentDegenerate P
  · by_cases e : M4.Q P P.axis = 0
    · exact Or.inr (Or.inl ⟨h,e⟩)
    · exact Or.inr (Or.inr ⟨h,e⟩)
  · unfold TangentDegenerate at h
    push Not at h
    exact Or.inl h

end RigidBodyFlatness.M5
