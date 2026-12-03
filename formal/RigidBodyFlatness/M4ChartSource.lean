/- The shifted output has the actual double time derivative on every physical source jet. -/
module
public import RigidBodyFlatness.M4ChartSignals
public import RigidBodyFlatness.M4ChartKinematics
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace RigidBodyFlatness.M4.Chart
open Matrix Filter M3
open scoped Topology ContDiff Matrix.Norms.Elementwise

/-- The shifted point is a smooth finite signal of the original unmodified state. -/
def shiftedSource (P : Plant) (j : MotionJet) (β : ℝ) : Signal (plantGeometry P) j V3 :=
  offset β (sourcePosition P j) (axisSignal (AttitudeObs.plantRotation P j) P.axis)

/-- The physical rotation signal along the original plant has the Newton--Euler tangent. -/
theorem source_kinematics (P : Plant) (j : MotionJet) :
    (AttitudeObs.plantRotation P j).dt.val =ᶠ[𝓝 j]
      fun x => x.val.state.2.1 * hat x.val.state.2.2 :=
  (AttitudeObs.plant_derivatives P j).mono fun _ h => h.1

/-- The actual acceleration of the shifted position, with arbitrary coupling and arbitrary rotor jets. -/
theorem shiftedSource_accel (P : Plant) (j : MotionJet) (β : ℝ) :
    (shiftedSource P j β).dt.dt.val =ᶠ[𝓝 j] fun z =>
      (P.rhs z.val.state (z.val.rotor 0)).1.2 + β • (z.val.state.2.1 *ᵥ
        (z.val.state.2.2 ⨯₃ (z.val.state.2.2 ⨯₃ P.axis) + (P.rhs z.val.state (z.val.rotor 0)).2.2 ⨯₃ P.axis)) := by
  let r := AttitudeObs.plantRotation P j
  let w := AttitudeObs.plantAngular P j
  let b := axisSignal r P.axis
  have hb := axisSignal_dt_dt r w P.axis (source_kinematics P j)
  filter_upwards [offset_dt_dt β (sourcePosition P j) b,sourcePosition_dt_dt P j,hb,
    AttitudeObs.plant_derivatives P j] with z hs hp he hd
  change (offset β _ b).dt.dt.val z = _
  rw [hs]
  change (sourcePosition P j).dt.dt.val z + β • (axisSignal r P.axis).dt.dt.val z = _
  rw [hp,he,show w.dt.val z = _ from hd.2]
  rfl

/-- Free position evaluated on the true prolonged forward map is the physical shifted point. -/
theorem output_shift (P : Plant) (j : MotionJet) (β : ℝ) (n ζ : V3) :
    let O := output P j β P.axis n ζ
    (outputSignalContact O).SignalRel (freeQ (outputSignalJet O j)) (shiftedSource P j β) := by
  exact .of_forall fun x => pack_init _ _

/-- The fourth scalar output reads the fixed gauge against the physical mass normal. -/
theorem output_normal (P : Plant) (j : MotionJet) (β : ℝ) (n ζ : V3) (x : MotionJet) :
    let O := output P j β P.axis n ζ
    (freePsi (outputSignalJet O j)).val (outputSignalJet O x) = ζ ⬝ᵥ (x.val.state.2.1 *ᵥ n) :=
  pack_last (x.val.state.1.1 + β • (x.val.state.2.1 *ᵥ P.axis)) (ζ ⬝ᵥ (x.val.state.2.1 *ᵥ n))

end RigidBodyFlatness.M4.Chart
