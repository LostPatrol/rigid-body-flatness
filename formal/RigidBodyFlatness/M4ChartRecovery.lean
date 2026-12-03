/- Recover the exact attitude, angular velocity, signed thrust, and state/input along the real source. -/
module
public import RigidBodyFlatness.M4ChartReference
import all RigidBodyFlatness.AttitudePatch
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace RigidBodyFlatness.M4.Chart.Reference
open Matrix Filter M3
open scoped Topology ContDiff Matrix.Norms.Elementwise
variable {P : Plant} {j : MotionJet} {β : ℝ} (K : Reference P j β)

/-- The actual adapted orientation is continuous in the physical jet, including at the patch center. -/
theorem continuous_frame : ContinuousAt K.frameAt j := by
  let r := AttitudeObs.plantRotation P j
  have h : ContinuousAt (fun S : Mat3 => S*K.frame.E) (r.val j) := by
    apply continuousAt_pi.mpr; intro i; apply continuousAt_pi.mpr; intro l
    simp [Matrix.mul_apply,Fin.sum_univ_three]; fun_prop
  exact h.comp r.continuousAt

/-- The source attitude chart and spin are defined on one neighborhood of the prescribed jet. -/
theorem source_near : ∀ᶠ x in 𝓝 j, K.frameAt x ∈ M2.spinSource massNormal K.S₀ :=
  K.continuous_frame.tendsto.eventually ((M2.spinSource_open massNormal K.S₀).mem_nhds
    (M2.reference_in_source unit_massNormal (K.frame_proper j)))

/-- Local uniqueness in the second implicit solve recovers exactly the Cayley spin of the physical orientation. -/
theorem spin_source : (fun x => K.s.val (K.out x)) =ᶠ[𝓝 j] fun x => M2.encodeSpin massNormal K.S₀ (K.frameAt x) := by
  let a := angleParams P K.Y K.n
  let c := outputSignalContact K.O
  have hinput : Tendsto (fun x => a.val (K.out x)) (𝓝 j) (𝓝 (K.F₀,K.n₀,K.dn₀)) :=
    (K.angle_inputs ▸ a.continuousAt.tendsto).comp c.tends
  have hs : Tendsto (fun x => M2.encodeSpin massNormal K.S₀ (K.frameAt x)) (𝓝 j) (𝓝 0) :=
    center_spin K.S₀ (K.frame_proper j) ▸
      ((M2.encode_smooth massNormal K.S₀ K.source_near.self_of_nhds).continuousAt.comp K.continuous_frame).tendsto
  apply K.second.solution hinput hs
  filter_upwards [K.force_source,K.normal_source,K.normal_rate_source,K.source_near] with x hF hn hd hx
  change spinEquation β K.frame.δ K.frame.ε (K.A.val (K.out x)) (K.n.dt.val (K.out x))
    (M2.decodeAttitude massNormal K.S₀ (K.n.val (K.out x),M2.encodeSpin massNormal K.S₀ (K.frameAt x))) = 0
  have he : K.n.val (K.out x) = K.frameAt x *ᵥ massNormal := hn.trans ((K.normal_col x).trans (mulVec_massNormal _).symm)
  rw [hF,hd,he,M2.decode_after_encode unit_massNormal (K.frame_proper j) hx (K.frame_proper x)]
  exact (physical_equations K.frame β x).2.1

/-- The chosen adapted rotation reconstructs the original body attitude. -/
theorem rotation_source : (fun x => K.r.val (K.out x)) =ᶠ[𝓝 j] fun x => x.val.state.2.1 := by
  filter_upwards [K.normal_source,K.spin_source,K.source_near] with x hn hs hx
  change M2.decodeAttitude massNormal K.S₀ (K.n.val (K.out x),K.s.val (K.out x)) * K.frame.Eᵀ = _
  have he : K.n.val (K.out x) = K.frameAt x *ᵥ massNormal := hn.trans ((K.normal_col x).trans (mulVec_massNormal _).symm)
  rw [he,hs,M2.decode_after_encode unit_massNormal (K.frame_proper j) hx (K.frame_proper x)]
  change (x.val.state.2.1*K.frame.E)*K.frame.Eᵀ = _
  rw [Matrix.mul_assoc,show K.frame.E*K.frame.Eᵀ=1 from (M2.rotation_transpose K.frame.proper).1,mul_one]

/-- The actual body angular velocity follows by differentiating the recovered attitude along the contact map. -/
theorem angular_source : (fun x => (AttitudeObs.angular K.r).val (K.out x)) =ᶠ[𝓝 j] fun x => x.val.state.2.2 := by
  let c := outputSignalContact K.O
  let t := AttitudeObs.plantRotation P j
  have h : c.SignalRel K.r t := K.rotation_source
  filter_upwards [K.rotation_source,h.dt,source_kinematics P j] with x he hd ht
  change M2.vee ((K.r.val (K.out x))ᵀ * K.r.dt.val (K.out x)) = _
  rw [he,hd,show t.dt.val x = _ from ht,← Matrix.mul_assoc,x.property.1,one_mul,M2.vee_hat]

/-- The axial force projection restores the signed rotor thrust before passing to the raw allocation. -/
theorem thrust_source : (fun x => K.m.val (K.out x)) =ᶠ[𝓝 j] fun x => P.thrust (x.val.rotor 0) := by
  filter_upwards [K.force_source,K.rotation_source,K.angular_source] with x hF hr hw
  change K.A.val (K.out x) ⬝ᵥ (K.r.val (K.out x) *ᵥ P.axis) +
    β * ((K.frame.Eᵀ *ᵥ (AttitudeObs.angular K.r).val (K.out x)) 0 ^ 2 +
         (K.frame.Eᵀ *ᵥ (AttitudeObs.angular K.r).val (K.out x)) 1 ^ 2) = _
  rw [hF,hr,hw,K.axis_col x]
  exact (physical_equations K.frame β x).2.2.2

/-- Removing the shift recovers the three center-of-mass position coordinates. -/
theorem position_source : (fun x => K.p.val (K.out x)) =ᶠ[𝓝 j] fun x => x.val.state.1.1 := by
  have hq := output_shift P j β K.nBody K.ζ
  filter_upwards [hq,K.rotation_source] with x hq hr
  change (freeQ K.Y).val (K.out x) + (-β) • (K.r.val (K.out x) *ᵥ P.axis) = _
  rw [hq,hr]
  change (x.val.state.1.1 + β • (x.val.state.2.1 *ᵥ P.axis)) + (-β) • (x.val.state.2.1 *ᵥ P.axis) = _
  rw [neg_smul,add_neg_cancel_right]

/-- The complete reconstructed state and all four original actuator inputs recover the source locally. -/
theorem source_recovery : ∀ᶠ x in 𝓝 j, K.X.val (K.out x) = (x.val.state,x.val.rotor 0) :=
  stateRaw_recover P (outputSignalContact K.O) K.p K.r K.m K.position_source K.rotation_source K.thrust_source

end RigidBodyFlatness.M4.Chart.Reference
