/- A physical analytic realization of constrained body data on one original four-rotor jet. -/
module
public import RigidBodyFlatness.M5Base
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace RigidBodyFlatness.M5
open Filter Matrix Set
open scoped Topology Matrix.Norms.Elementwise

/-- A witnessed local realization in the original state and rotor coordinates. -/
structure Lift {P : Plant} {μ : ℝ} (B : BodyArc P μ) where
  /-- All original translational and angular state coordinates. -/
  x : ℝ → State
  /-- Four original signed rotor inputs. -/
  u : ℝ → Four
  /-- Analyticity at every time in a common neighborhood of the center. -/
  regular : ∀ᶠ t in 𝓝 0, AnalyticAt ℝ x t ∧ AnalyticAt ℝ u t
  /-- The original Newton--Euler equation and the proper rotation constraint. -/
  dynamics : ∀ᶠ t in 𝓝 0, ProperRotation (x t).2.1 ∧ HasDerivAt x (P.rhs (x t) (u t)) t
  /-- The angular velocity and signed physical thrust realize the prescribed body arc. -/
  agree : ∀ᶠ t in 𝓝 0, (x t).2.2 = B.w t ∧ P.thrust (u t) = B.thrust t
  /-- The inertial coordinates equal body coordinates at the reference time. -/
  rotation_zero : (x 0).2.1 = 1

namespace Lift
variable {P : Plant} {μ : ℝ} {B : BodyArc P μ} (L : Lift B)

/-- The actual infinite rotor jet consists of derivatives of the exhibited real analytic rotor curve. -/
def jet : MotionJet := ⟨⟨0,L.x 0,fun k => iteratedDeriv k L.u 0⟩,L.dynamics.self_of_nhds.1⟩

/-- Extract a single open neighborhood carrying every required item in the M1 analytic-jet definition. -/
theorem analytic : AnalyticAtJet P L.jet := by
  obtain ⟨U,hU,ho,h₀⟩ := mem_nhds_iff.mp (L.regular.and L.dynamics)
  refine ⟨U,L.x,L.u,ho,h₀,fun t ht => (hU ht).1.1,fun t ht => (hU ht).1.2,rfl,fun _ => rfl,?_⟩
  exact fun _ ht => (hU ht).2

/-- The lift realizes the prescribed signed center thrust in raw rotor coordinates. -/
theorem thrust_zero : centerThrust P L.jet = μ := by
  change P.thrust (iteratedDeriv 0 L.u 0) = μ
  rw [iteratedDeriv_zero]
  exact L.agree.self_of_nhds.2.trans B.center

end Lift
end RigidBodyFlatness.M5
