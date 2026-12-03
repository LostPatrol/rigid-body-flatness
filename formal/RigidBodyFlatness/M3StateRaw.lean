/- Assemble finite reconstructed signals into the original full state and its four rotor inputs. -/
module
public import RigidBodyFlatness.M3AttitudePull
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace RigidBodyFlatness.M3
open Filter Matrix
open scoped Topology ContDiff Matrix.Norms.Elementwise

variable {J E U V : Type*} [TopologicalSpace J] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup V] [NormedSpace ℝ V]
  {G : Geometry J E} {j : J}

/-- Actual total differentiation of a paired finite signal agrees with componentwise differentiation. -/
private theorem dt_pair (s : Signal G j U) (t : Signal G j V) :
    (s.prod t).dt.val =ᶠ[𝓝 j] fun x => (s.dt.val x,t.dt.val x) := by
  filter_upwards [(s.prod t).probe_deriv,s.probe_deriv,t.probe_deriv] with x h hs ht
  exact h.unique (hs.prodMk ht)

/-- A physical state and its original actuator are computed from position, rotation and thrust. -/
def stateRaw (P : Plant) (p : Signal G j V3) (r : Signal G j Mat3) (m : Signal G j ℝ) :
    Signal G j (State × Four) :=
  let w := AttitudeObs.angular r
  let u := AttitudeObs.raw P m (AttitudeObs.torque P w)
  ((p.prod p.dt).prod (r.prod w)).prod u

/-- Evaluation of the complete finite signal uses the original state ordering. -/
theorem stateRaw_val (P : Plant) (p : Signal G j V3) (r : Signal G j Mat3) (m : Signal G j ℝ) (x : J) :
    (stateRaw P p r m).val x =
      (((p.val x,p.dt.val x),(r.val x,(AttitudeObs.angular r).val x)),
      (AttitudeObs.raw P m (AttitudeObs.torque P (AttitudeObs.angular r))).val x) := rfl

/-- The single outstanding differential identity is the real translational acceleration.
All state derivative components then follow the raw twelve-state, four-actuator vector field. -/
theorem stateRaw_dynamics (P : Plant) (p : Signal G j V3) (r : Signal G j Mat3) (m : Signal G j ℝ)
    (hr : ∀ᶠ x in 𝓝 j, ProperRotation (r.val x))
    (ha : ∀ᶠ x in 𝓝 j, p.dt.dt.val x =
      P.gravity + P.mass⁻¹ • (r.val x *ᵥ (P.force *ᵥ ((stateRaw P p r m).val x).2))) :
    ∀ᶠ x in 𝓝 j, ((stateRaw P p r m).dt.val x).1 =
      P.rhs ((stateRaw P p r m).val x).1 ((stateRaw P p r m).val x).2 := by
  let w := AttitudeObs.angular r
  let u := AttitudeObs.raw P m (AttitudeObs.torque P w)
  let s := (p.prod p.dt).prod (r.prod w)
  have rot := AttitudeObs.dynamics P r m hr p.val p.dt.val
  filter_upwards [dt_pair s u,dt_pair (p.prod p.dt) (r.prod w),dt_pair p p.dt,dt_pair r w,ha,rot]
    with x hp hst hl hn ha' hw
  change ((s.prod u).dt.val x).1 = P.rhs (s.val x) (u.val x)
  rw [hp]
  change s.dt.val x = _
  rw [show s.dt.val x = _ from hst,hl,hn]
  exact Prod.ext (Prod.ext rfl ha') hw

/-- The true source position and its time derivative are the raw position and velocity. -/
def sourcePosition (P : Plant) (j : MotionJet) : Signal (plantGeometry P) j V3 :=
  ⟨0,fun z => z.1.2.1.1,.of_forall fun _ => by fun_prop⟩

/-- The physical Cartan probe differentiates the source position to its actual state velocity. -/
theorem sourcePosition_dt (P : Plant) (j : MotionJet) :
    (sourcePosition P j).dt.val =ᶠ[𝓝 j] fun z => z.val.state.1.2 := by
  let L : (ℝ × State) →L[ℝ] V3 := (ContinuousLinearMap.fst ℝ V3 V3).comp
    ((ContinuousLinearMap.fst ℝ (V3 × V3) (Mat3 × V3)).comp (ContinuousLinearMap.snd ℝ ℝ State))
  filter_upwards [(sourcePosition P j).probe_deriv] with z hz
  exact hz.unique (L.hasFDerivAt.comp_hasDerivAt 0 ((plantGeometry P).base_deriv z))

/-- Pullback of the reconstructed position, rotation, and scalar thrust already determines
both the full genuine source state and its unmodified raw rotor coordinate. -/
theorem stateRaw_recover (P : Plant) {z : MotionJet} {φ : MotionJet → J}
    (C : ContactMap (plantGeometry P) G z j φ) (p : Signal G j V3) (r : Signal G j Mat3)
    (m : Signal G j ℝ) (hp : (fun x => p.val (φ x)) =ᶠ[𝓝 z] fun x => x.val.state.1.1)
    (hr : (fun x => r.val (φ x)) =ᶠ[𝓝 z] fun x => x.val.state.2.1)
    (hm : (fun x => m.val (φ x)) =ᶠ[𝓝 z] fun x => P.thrust (x.val.rotor 0)) :
    (fun x => (stateRaw P p r m).val (φ x)) =ᶠ[𝓝 z] fun x => (x.val.state,x.val.rotor 0) := by
  have hd := ContactMap.SignalRel.dt (c:=C) (t:=p) (s:=sourcePosition P z) hp
  have hv := hd.trans (sourcePosition_dt P z)
  have ha := AttitudeObs.from_rotation_pull P C r m hr hm
  filter_upwards [hp,hv,hr,ha.1,ha.2.2] with x hx hxv hxr hxw hxu
  exact Prod.ext (Prod.ext (Prod.ext hx hxv) (Prod.ext hxr hxw)) hxu

end RigidBodyFlatness.M3
