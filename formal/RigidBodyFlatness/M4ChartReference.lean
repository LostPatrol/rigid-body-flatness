/- Choose both inverse branches at the actual original jet and recover its neighboring physical normal. -/
module
public import RigidBodyFlatness.M4ChartProjection
public import RigidBodyFlatness.M4ChartSource
import all RigidBodyFlatness.AttitudePatch
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace RigidBodyFlatness.M4.Chart
open Matrix Filter M3
open scoped Topology ContDiff Matrix.Norms.Elementwise

/-- The physical planar data and the two reference regularity tests. -/
structure Reference (P : Plant) (j : MotionJet) (β : ℝ) where
  frame : PlanarFrame P
  skew : P.mass⁻¹ • (P.coupling * P.inertia) = β • hat P.axis
  force_ne : physicalForce frame β j.val ≠ 0
  jac_ne : angularJac frame β (P.thrust (j.val.rotor 0)) (frame.Eᵀ *ᵥ j.val.state.2.2) ≠ 0

namespace Reference
variable {P : Plant} {j : MotionJet} {β : ℝ} (K : Reference P j β)

/-- The physical orientation in adapted coordinates and the fixed body normal. -/
abbrev frameAt (x : MotionJet) := x.val.state.2.1*K.frame.E
/-- Fixed body vector normal to the physical mass plane. -/
abbrev nBody : V3 := K.frame.E *ᵥ e2
/-- Physical shifted force at the reference jet. -/
abbrev F₀ := physicalForce K.frame β j.val
/-- Center of the adapted attitude patch. -/
abbrev S₀ := K.frameAt j
/-- Initial inertial mass normal. -/
abbrev n₀ := col K.S₀ 1
/-- Actual reference normal velocity used by the angle equation. -/
abbrev dn₀ := normalRate K.frame j.val.state
/-- Fixed inertial projection selected from the actual reference force and normal. -/
abbrev ζ := gauge K.F₀ K.n₀
/-- Four output representatives on the original plant. -/
abbrev O := output P j β P.axis K.nBody K.ζ
/-- The forward jet prolongation retaining physical time. -/
abbrev out := outputSignalJet K.O
/-- Reference of the free output cylinder. -/
abbrev Y := K.out j
/-- Gravity-corrected shifted force on free outputs. -/
abbrev A := force P.gravity (freeQ K.Y)
/-- The first implicit equation uses only force and the scalar gauge output. -/
abbrev N := normalParams P K.Y
/-- The actual body normal expressed as an inertial physical source signal. -/
abbrev physicalNormal := axisSignal (AttitudeObs.plantRotation P j) K.nBody

/-- Adapted orientation remains a genuine rotation on the physical source. -/
theorem frame_proper (x : MotionJet) : ProperRotation (K.frameAt x) := M2.rotation_mul x.property K.frame.proper

/-- The physical body normal rotated to inertial coordinates is the adapted second column. -/
theorem normal_col (x : MotionJet) : x.val.state.2.1 *ᵥ K.nBody = col (K.frameAt x) 1 := by
  rw [nBody,mulVec_mulVec]; exact col_single _ _

/-- The physical thrust axis rotated to inertial coordinates is the adapted third column. -/
theorem axis_col (x : MotionJet) : x.val.state.2.1 *ᵥ P.axis = col (K.frameAt x) 2 := by
  rw [← K.frame.axis,mulVec_mulVec]; exact col_single _ _

/-- Source and reconstructed normal directions have unit length throughout the physical state manifold. -/
theorem normal_unit (x : MotionJet) : col (K.frameAt x) 1 ⬝ᵥ col (K.frameAt x) 1 = 1 := by
  rw [← col_single (K.frameAt x) 1,M2.rotation_dot (K.frame_proper x)]
  exact unit_massNormal

/-- The genuine shifted output reproduces the physical force on every nearby source jet. -/
theorem force_source : (fun x => K.A.val (K.out x)) =ᶠ[𝓝 j] fun x => physicalForce K.frame β x.val := by
  let c := outputSignalContact K.O
  have hq : c.SignalRel (freeQ K.Y) (shiftedSource P j β) := output_shift P j β K.nBody K.ζ
  filter_upwards [hq.dt.dt,shiftedSource_accel P j β] with x hp ha
  change (freeQ K.Y).dt.dt.val (K.out x) - P.gravity = _
  rw [hp,ha]
  exact (by abel : _ = (P.rhs x.val.state (x.val.rotor 0)).1.2 - P.gravity +
      β • (x.val.state.2.1 *ᵥ (x.val.state.2.2 ⨯₃ (x.val.state.2.2 ⨯₃ P.axis) +
         (P.rhs x.val.state (x.val.rotor 0)).2.2 ⨯₃ P.axis))).trans
    (K.frame.shifted_force β K.skew x.val.state (x.val.rotor 0))

/-- The explicit fourth output gives the projection used by the first implicit solve. -/
theorem psi_source (x : MotionJet) : (freePsi K.Y).val (K.out x) = K.ζ ⬝ᵥ col (K.frameAt x) 1 :=
  (output_normal P j β K.nBody K.ζ x).trans (congrArg (K.ζ ⬝ᵥ ·) (K.normal_col x))

/-- Position acceleration and observed normal projection have the correct center for the first IFT. -/
theorem normal_inputs : K.N.val K.Y = (K.F₀,K.ζ ⬝ᵥ K.n₀) :=
  Prod.ext K.force_source.self_of_nhds (K.psi_source j)

/-- Select the first branch by the actual nonzero reference force and physical perpendicularity. -/
def first := normalBranch K.F₀ K.n₀ (K.normal_unit j) K.force_ne (physical_equations K.frame β j).1

/-- The recovered normal is an order-two free signal. -/
def n := K.first.signal K.N K.normal_inputs

/-- The normal reconstruction obeys its three defining equations on a free neighborhood. -/
theorem normal_free : ∀ᶠ y in 𝓝 K.Y,
    K.n.val y ⬝ᵥ K.n.val y = 1 ∧ K.A.val y ⬝ᵥ K.n.val y = 0 ∧ K.ζ ⬝ᵥ K.n.val y = (freePsi K.Y).val y := by
  filter_upwards [K.first.signal_root K.N K.normal_inputs] with y h
  exact ⟨sub_eq_zero.mp (congrFun h 0),congrFun h 1,sub_eq_zero.mp (congrFun h 2)⟩

/-- On the actual prolonged motion the same normal branch recovers the true rotated mass normal. -/
theorem normal_source : (outputSignalContact K.O).SignalRel K.n K.physicalNormal := by
  let c := outputSignalContact K.O
  have hN : Tendsto (fun x => K.N.val (K.out x)) (𝓝 j) (𝓝 (K.F₀,K.ζ ⬝ᵥ K.n₀)) :=
    (K.normal_inputs ▸ K.N.continuousAt.tendsto).comp c.tends
  have hn : Tendsto K.physicalNormal.val (𝓝 j) (𝓝 K.n₀) := by
    rw [show K.n₀ = K.physicalNormal.val j from (K.normal_col j).symm]
    exact K.physicalNormal.continuousAt.tendsto
  apply K.first.solution hN hn
  filter_upwards [K.force_source] with x hx
  change normalResidual K.ζ ((K.A.val (K.out x),(freePsi K.Y).val (K.out x)),x.val.state.2.1 *ᵥ K.nBody) = 0
  rw [hx,K.psi_source,K.normal_col]
  exact normal_solved (K.normal_unit x) (physical_equations K.frame β x).1 _

/-- Differentiating the recovered normal along the actual forward jet gives its physical velocity. -/
theorem normal_rate_source : (fun x => K.n.dt.val (K.out x)) =ᶠ[𝓝 j] fun x => normalRate K.frame x.val.state :=
  K.normal_source.dt.trans (axisSignal_dt (AttitudeObs.plantRotation P j) (AttitudeObs.plantAngular P j)
    K.nBody (source_kinematics P j))

/-- All three vector arguments for the second solve have their true physical center values. -/
theorem angle_inputs : (angleParams P K.Y K.n).val K.Y = (K.F₀,K.n₀,K.dn₀) :=
  Prod.ext K.force_source.self_of_nhds (Prod.ext (K.normal_source.self_of_nhds.trans (K.normal_col j))
    K.normal_rate_source.self_of_nhds)

/-- The physical angle equation and the actual signed Jacobian choose the second local branch. -/
def second := angleBranch β K.frame.δ K.frame.ε K.S₀ K.F₀ K.dn₀ (K.frame_proper j)
  (physical_equations K.frame β j).2.1 (by rw [(physical_equations K.frame β j).2.2.1]; exact K.jac_ne)

/-- Order-three spin recovered from the retained force, reconstructed normal and its first derivative. -/
def s := K.second.signal (angleParams P K.Y K.n) K.angle_inputs

/-- Both branch values lie at precisely the center of the rotation patch. -/
theorem rotation_inputs : (K.n.val K.Y,K.s.val K.Y) = (K.n₀,0) := by
  change (K.first.solve (K.N.val K.Y),K.second.solve ((angleParams P K.Y K.n).val K.Y)) = _
  rw [K.normal_inputs,K.first.center,K.angle_inputs,K.second.center]

/-- Reconstructed orientation expressed in the adapted mass basis. -/
def S := adaptedRotation K.S₀ K.n K.s (K.rotation_inputs ▸ spinTarget_center K.S₀ (K.frame_proper j))
/-- Return the proper orientation to original body coordinates. -/
def r := bodyRotation K.frame.E K.S
/-- Undo the physical point shift after restoring attitude. -/
def p := offset (-β) (freeQ K.Y) (axisSignal K.r P.axis)
/-- Signed thrust is the axial projection plus the transverse centrifugal correction. -/
def m := thrust β K.frame.E P.axis K.A K.r

/-- The full finite inverse signal returns the physical state and all four unmodified rotors. -/
def X := stateRaw P K.p K.r K.m

/-- Both implicit branches preserve order; two final time derivatives give a genuine fifth-order inverse. -/
theorem inverse_order : K.X.level = 5 := rfl

end Reference
end RigidBodyFlatness.M4.Chart
