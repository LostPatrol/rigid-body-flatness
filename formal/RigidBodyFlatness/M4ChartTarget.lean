/- Free-output force inversion, Newton--Euler dynamics, and recovery of all four original outputs. -/
module
public import RigidBodyFlatness.M4ChartRecovery
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace RigidBodyFlatness.M4.Chart.Reference
open Matrix Filter M3
open scoped Topology ContDiff Matrix.Norms.Elementwise
variable {P : Plant} {j : MotionJet} {β : ℝ} (K : Reference P j β)

/-- The fixed adapted coordinates invert the frame change everywhere. -/
theorem adapted (y : OutputJet) : K.r.val y * K.frame.E = K.S.val y := by
  change (K.S.val y * K.frame.Eᵀ)*K.frame.E = _
  rw [Matrix.mul_assoc,K.frame.proper.1,mul_one]

/-- The implicit rotation is proper and maps the body normal to the recovered free signal. -/
theorem free_pose : ∀ᶠ y in 𝓝 K.Y, ProperRotation (K.r.val y) ∧ K.r.val y *ᵥ K.nBody = K.n.val y := by
  let a := M2.attitudePatch massNormal K.S₀ unit_massNormal (K.frame_proper j)
  have h : (K.n.val K.Y,K.s.val K.Y) ∈ a.target :=
    K.rotation_inputs ▸ spinTarget_center K.S₀ (K.frame_proper j)
  have near := (K.n.prod K.s).continuousAt.tendsto.eventually (a.target_open.mem_nhds h)
  filter_upwards [near,K.normal_free] with y hy hn
  have hs : ProperRotation (K.S.val y) := a.decode_proper (K.n.val y,K.s.val y) hy hn.1
  have hS : K.S.val y *ᵥ massNormal = K.n.val y :=
    congrArg Prod.fst (a.encode_decode (K.n.val y,K.s.val y) hy hn.1)
  refine ⟨M2.rotation_mul hs (M2.rotation_transpose K.frame.proper),?_⟩
  rw [nBody,mulVec_mulVec,K.adapted]; exact hS

/-- Normal velocity is the true rotational tangent in the reconstructed state. -/
theorem free_normal_rate : K.n.dt.val =ᶠ[𝓝 K.Y] fun y => normalRate K.frame (K.X.val y).1 := by
  have eq : K.n.val =ᶠ[𝓝 K.Y] (axisSignal K.r K.nBody).val := K.free_pose.mono fun _ h => h.2.symm
  have hk := AttitudeObs.kinematics K.r (K.free_pose.mono fun _ h => h.1)
  exact (Signal.dt_congr eq).trans (axisSignal_dt K.r (AttitudeObs.angular K.r) K.nBody hk)

/-- The two implicit roots enforce all three physical force components for arbitrary free output jets. -/
theorem free_force : ∀ᶠ y in 𝓝 K.Y, K.A.val y =
    (K.r.val y*K.frame.E) *ᵥ bodyForce K.frame β (K.m.val y) (K.frame.Eᵀ *ᵥ (AttitudeObs.angular K.r).val y) := by
  have he := K.second.signal_root (angleParams P K.Y K.n) K.angle_inputs
  filter_upwards [K.normal_free,K.free_pose,K.free_normal_rate,he] with y hn hp hd hs
  have hcol : col (K.r.val y*K.frame.E) 1 = K.n.val y := by
    rw [← col_single,← mulVec_mulVec]
    exact hp.2
  have hangle : spinEquation β K.frame.δ K.frame.ε (K.A.val y) (normalRate K.frame (K.X.val y).1)
      (K.r.val y*K.frame.E) = 0 := by
    rw [K.adapted,← hd]
    exact hs
  exact reconstruct_force K.frame β (K.X.val y).1 (K.A.val y) hp.1 (hcol ▸ hn.2.1) hangle

/-- The complete free reconstruction satisfies the Newton--Euler equations with its own physical rotors. -/
theorem dynamics : ∀ᶠ y in 𝓝 K.Y, (K.X.dt.val y).1 = P.rhs (K.X.val y).1 (K.X.val y).2 := by
  let w := AttitudeObs.angular K.r
  let b := axisSignal K.r P.axis
  have hR := K.free_pose.mono fun _ h => h.1
  have hk := AttitudeObs.kinematics K.r hR
  apply stateRaw_dynamics P K.p K.r K.m hR
  filter_upwards [offset_dt_dt (-β) (freeQ K.Y) b,axisSignal_dt_dt K.r w P.axis hk,K.free_force]
    with y hq hb hF
  let x := (K.X.val y).1
  let u := (K.X.val y).2
  let extra := x.2.1 *ᵥ (x.2.2 ⨯₃ (x.2.2 ⨯₃ P.axis) + (P.rhs x u).2.2 ⨯₃ P.axis)
  have hu : P.thrust u = K.m.val y :=
    congrArg Prod.fst (AttitudeObs.allocation P K.m (AttitudeObs.torque P w) y)
  have hw : w.dt.val y = (P.rhs x u).2.2 := AttitudeObs.euler P w K.m y
  have hB : b.dt.dt.val y = extra := by
    change b.dt.dt.val y = K.r.val y *ᵥ (w.val y ⨯₃ (w.val y ⨯₃ P.axis) + (P.rhs x u).2.2 ⨯₃ P.axis)
    rw [← hw]; exact hb
  have he := K.frame.shifted_force β K.skew x u
  rw [hu] at he
  have hf : (P.rhs x u).1.2 - P.gravity + β • extra = (freeQ K.Y).dt.dt.val y - P.gravity :=
    he.trans hF.symm
  have hf' : (P.rhs x u).1.2 + β • extra = (freeQ K.Y).dt.dt.val y := by
    calc
      _ = ((P.rhs x u).1.2 - P.gravity + β • extra) + P.gravity := by abel
      _ = _ := by rw [hf,sub_add_cancel]
  change (offset (-β) (freeQ K.Y) b).dt.dt.val y = (P.rhs x u).1.2
  rw [hq]
  change (freeQ K.Y).dt.dt.val y + (-β) • b.dt.dt.val y = _
  rw [hB,← hf',neg_smul,add_neg_cancel_right]

/-- The reconstructed position and normal give back the original four fully free output values. -/
theorem output_recovery : ∀ᶠ y in 𝓝 K.Y,
    K.O.val (physicalize j ((signalMaps K.O K.X).toMotion y)) = y.2 0 := by
  let ψ := fun y => physicalize j ((signalMaps K.O K.X).toMotion y)
  have rot : ∀ᶠ y in 𝓝 K.Y, ProperRotation (K.X.val y).1.2.1 := K.free_pose.mono fun _ h => h.1
  have hstate := inverseSignal_value K.O K.X rot
  filter_upwards [hstate,K.normal_free,K.free_pose] with y hx hn hp
  have hpos : (ψ y).val.state.1.1 = K.p.val y := congrArg (fun z : State × Four => z.1.1.1) hx
  have hrot : (ψ y).val.state.2.1 = K.r.val y := congrArg (fun z : State × Four => z.1.2.1) hx
  change pack ((ψ y).val.state.1.1 + β • ((ψ y).val.state.2.1 *ᵥ P.axis))
    (K.ζ ⬝ᵥ ((ψ y).val.state.2.1 *ᵥ K.nBody)) = _
  rw [hpos,hrot,hp.2,hn.2.2]
  change pack (((freeQ K.Y).val y + (-β) • (K.r.val y *ᵥ P.axis)) + β • (K.r.val y *ᵥ P.axis))
    ((freePsi K.Y).val y) = _
  rw [neg_smul,add_assoc,neg_add_cancel,add_zero]
  exact Fin.snoc_init_self _

end RigidBodyFlatness.M4.Chart.Reference
