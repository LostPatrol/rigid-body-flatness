/- Two genuine time derivatives of an inertial axis reconstructed from a finite rotation signal. -/
module
public import RigidBodyFlatness.M3AttitudeSignal
public import RigidBodyFlatness.M3Linearization
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace RigidBodyFlatness.M4
open M3 Matrix Filter
open scoped Topology ContDiff Matrix.Norms.Elementwise
variable {J B : Type*} [TopologicalSpace J] [NormedAddCommGroup B] [NormedSpace ℝ B]
  {G : Geometry J B} {j : J}

/-- Evaluation on a fixed body vector is a linear readout of all nine attitude entries. -/
def axisRead (a : V3) : Mat3 →L[ℝ] V3 := LinearMap.toContinuousLinearMap
  { toFun := fun A => A *ᵥ a
    map_add' := fun A B => add_mulVec A B a
    map_smul' := fun c A => smul_mulVec c A a }

/-- Multiply an inertial attitude signal by a fixed body vector without increasing its order. -/
def axisSignal (r : Signal G j Mat3) (a : V3) : Signal G j V3 :=
  r.map (axisRead a) (.of_forall fun _ => (axisRead a).contDiff.contDiffAt)

/-- The first derivative is the body angular velocity acting on the body vector. -/
theorem axisSignal_dt (r : Signal G j Mat3) (w : Signal G j V3) (a : V3)
    (hr : r.dt.val =ᶠ[𝓝 j] fun x => r.val x * hat (w.val x)) :
    (axisSignal r a).dt.val =ᶠ[𝓝 j] fun x => r.val x *ᵥ (w.val x ⨯₃ a) := by
  filter_upwards [hr,r.probe_deriv,(axisSignal r a).probe_deriv] with x hx hR haxis
  have d := deriv_mulVec hR (hasDerivAt_const (0 : ℝ) a)
  have e := haxis.unique d
  simpa only [mulVec_zero,add_zero,hx,← mulVec_mulVec,hat_action] using e

/-- The second derivative includes both the centripetal and angular-acceleration terms. -/
theorem axisSignal_dt_dt (r : Signal G j Mat3) (w : Signal G j V3) (a : V3)
    (hr : r.dt.val =ᶠ[𝓝 j] fun x => r.val x * hat (w.val x)) :
    (axisSignal r a).dt.dt.val =ᶠ[𝓝 j] fun x =>
      r.val x *ᵥ (w.val x ⨯₃ (w.val x ⨯₃ a) + w.dt.val x ⨯₃ a) := by
  filter_upwards [hr,(axisSignal_dt r w a hr).eventuallyEq_nhds,r.probe_deriv,w.probe_deriv,
    (axisSignal r a).dt.probe_deriv] with x hx he hR hw haxis
  have dc := deriv_cross hw (hasDerivAt_const (0 : ℝ) a)
  have d := deriv_mulVec hR dc
  have e := (haxis.congr_of_eventuallyEq (he.comp_tendsto (G.tends x)).symm).unique d
  simpa only [G.center,hx,← mulVec_mulVec,hat_action,map_zero,add_zero,mulVec_add] using e

end RigidBodyFlatness.M4
