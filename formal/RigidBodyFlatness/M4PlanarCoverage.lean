/- Physical jet coverage of the two implicit Jacobian tests on the guaranteed side and at rest. -/
module
public import RigidBodyFlatness.M4PlanarFrameExists
public import RigidBodyFlatness.M4Spectral
public import RigidBodyFlatness.M4ChartProjection
public import RigidBodyFlatness.M4Base
import Mathlib.Tactic

@[expose] public section
noncomputable section
open Matrix
open scoped Matrix.Norms.Elementwise
namespace RigidBodyFlatness.M4
variable {P : Plant}

/-- The exact tests used by the first and second physical implicit branch constructors. -/
def JetRegular (F : PlanarFrame P) (β : ℝ) (j : MotionJet) : Prop :=
  Chart.physicalForce F β j.val ≠ 0 ∧
    Chart.angleGradient β F.δ F.ε (Chart.physicalForce F β j.val) (Chart.normalRate F j.val.state)
      (j.val.state.2.1*F.E) ≠ 0

/-- The radian angular scalar supplied to a reference design is the tested physical derivative. -/
theorem JetRegular.angular_ne {F : PlanarFrame P} {β : ℝ} {j : MotionJet} (h : JetRegular F β j) :
    angularJac F β (P.thrust (j.val.rotor 0)) (F.Eᵀ *ᵥ j.val.state.2.2) ≠ 0 := by
  rw [← (Chart.physical_equations F β j).2.2.1]
  exact h.2

/-- Nonvanishing of the axial projection and of the explicit angular expression imply both jet tests. -/
private theorem PlanarFrame.jet_tests (F : PlanarFrame P) (β : ℝ) (j : MotionJet)
    (ht : bodyForce F β (centerThrust P j) (F.Eᵀ *ᵥ j.val.state.2.2) 2 ≠ 0 ∧
      angularJac F β (centerThrust P j) (F.Eᵀ *ᵥ j.val.state.2.2) ≠ 0) : JetRegular F β j := by
  have hp := Chart.column_projection (j.val.state.2.1*F.E) (M2.rotation_mul j.property F.proper)
    (bodyForce F β (centerThrust P j) (F.Eᵀ *ᵥ j.val.state.2.2)) 2
  change (Chart.physicalForce F β j.val) ⬝ᵥ _ = _ at hp
  constructor
  · intro h; rw [h,zero_dotProduct] at hp; exact ht.1 hp.symm
  · rw [(Chart.physical_equations F β j).2.2.1]; exact ht.2

/-- Every physical jet on the guaranteed side meets the two implicit tests from the invariant bound. -/
theorem PlanarFrame.side_tests (F : PlanarFrame P) {β lo hi : ℝ}
    (hm : P.PlaneMoments lo hi)
    (ha : P.axis ⬝ᵥ (P.inertia *ᵥ P.axis) ≤ 2*lo*hi/(lo+hi)) (j : MotionJet)
    (hside : β * centerThrust P j < 0) : JetRegular F β j :=
  F.jet_tests β j (F.side_regular (F.spectral_ineq hm ha) hside _)

/-- The two implicit tests are regular at each constant attitude for both nonzero thrust signs. -/
theorem PlanarFrame.rest_tests (F : PlanarFrame P) (β : ℝ) (j : MotionJet)
    (hrest : ConstantAttitude P j) (hμ : centerThrust P j ≠ 0) : JetRegular F β j := by
  apply F.jet_tests
  rw [hrest.1,mulVec_zero]
  exact F.rest_regular β hμ

/-- The original signed geometric condition furnishes a frame working at every jet on its thrust slice. -/
theorem geometric_tests {μ : ℝ} (h : Geometric P μ) :
    ∃ (β : ℝ) (F : PlanarFrame P), Planar P β ∧
      ∀ j : MotionJet, centerThrust P j = μ → JetRegular F β j := by
  obtain ⟨hr,ha,⟨lo,hi,hm,hI⟩,β,hM,hs⟩ := h
  obtain ⟨F⟩ := exists_planarFrame P hr ha
  refine ⟨β,F,⟨hr,ha,hM,left_ne_zero_of_mul (ne_of_lt hs)⟩,fun j hj => F.side_tests hm hI j ?_⟩
  rwa [hj]

/-- A single mass frame covers the constant-attitude nonzero-thrust jets of either sign for this plant. -/
theorem planar_rest_tests {β : ℝ} (hp : Planar P β) :
    ∃ F : PlanarFrame P, ∀ j : MotionJet, ConstantAttitude P j → centerThrust P j ≠ 0 →
      JetRegular F β j := by
  obtain ⟨F⟩ := exists_planarFrame P hp.1 hp.2.1
  exact ⟨F,F.rest_tests β⟩

end RigidBodyFlatness.M4
