/- Recovery of physical attitude, angular velocity, moment and all four original rotor inputs. -/
module
public import RigidBodyFlatness.M3AttitudeObs
import all RigidBodyFlatness.AttitudePatch
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace RigidBodyFlatness.M3.AttitudeObs
open Matrix Filter
open scoped Topology ContDiff Matrix.Norms.Elementwise

variable (P : Plant) (j : MotionJet)

/-- Ambient coordinate projection of the physical rotation from the time-state base. -/
private def rotProjection : (ℝ × State) →L[ℝ] Mat3 :=
  (ContinuousLinearMap.fst ℝ Mat3 V3).comp ((ContinuousLinearMap.snd ℝ (V3 × V3) (Mat3 × V3)).comp
    (ContinuousLinearMap.snd ℝ ℝ State))

/-- Ambient coordinate projection of physical body angular velocity. -/
private def angProjection : (ℝ × State) →L[ℝ] V3 :=
  (ContinuousLinearMap.snd ℝ Mat3 V3).comp ((ContinuousLinearMap.snd ℝ (V3 × V3) (Mat3 × V3)).comp
    (ContinuousLinearMap.snd ℝ ℝ State))

/-- The physical state's rotation as a finite-order signal. -/
def plantRotation : Signal (plantGeometry P) j Mat3 :=
  ⟨0,fun z => z.1.2.2.1,.of_forall fun _ => by fun_prop⟩

/-- The physical state's body angular velocity as a finite-order signal. -/
def plantAngular : Signal (plantGeometry P) j V3 :=
  ⟨0,fun z => z.1.2.2.2,.of_forall fun _ => by fun_prop⟩

/-- Physical rotation and angular acceleration derivatives follow the original plant. -/
theorem plant_derivatives :
    ∀ᶠ x in 𝓝 j,
      (plantRotation P j).dt.val x = (P.rhs x.val.state (x.val.rotor 0)).2.1 ∧
      (plantAngular P j).dt.val x = (P.rhs x.val.state (x.val.rotor 0)).2.2 := by
  filter_upwards [(plantRotation P j).probe_deriv,(plantAngular P j).probe_deriv] with x hr hw
  have hd := (plantGeometry P).base_deriv x
  exact ⟨hr.unique (rotProjection.hasFDerivAt.comp_hasDerivAt 0 hd),
    hw.unique (angProjection.hasFDerivAt.comp_hasDerivAt 0 hd)⟩

/-- Reading the physical rotor moments from the true angular acceleration inverts Euler's equation. -/
theorem torque_source (x : State) (u : Four) :
    M2.eulerTorque P x.2.2 (P.rhs x u).2.2 = P.moment *ᵥ u := by
  change P.inertia *ᵥ (P.inertia⁻¹ *ᵥ (_-_)) + _ = _
  rw [mulVec_mulVec,mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp P.inertia_pos.isUnit),
    one_mulVec,sub_add_cancel]

/-- Any reconstructed rotation genuinely equal to the physical rotation on a neighborhood
also recovers angular velocity, torque and the unmodified rotor inputs. -/
theorem from_rotation (r : Signal (plantGeometry P) j Mat3) (m : Signal (plantGeometry P) j ℝ)
    (hr : r.val =ᶠ[𝓝 j] fun x => x.val.state.2.1)
    (hm : m.val =ᶠ[𝓝 j] fun x => P.thrust (x.val.rotor 0)) :
    let w := angular r
    let τ := torque P w
    w.val =ᶠ[𝓝 j] (fun x => x.val.state.2.2) ∧
      τ.val =ᶠ[𝓝 j] (fun x => P.moment *ᵥ x.val.rotor 0) ∧
      (raw P m τ).val =ᶠ[𝓝 j] (fun x => x.val.rotor 0) := by
  let w := angular r
  let τ := torque P w
  have dr := Signal.dt_congr (t:=plantRotation P j) hr
  have hw : w.val =ᶠ[𝓝 j] (fun x => x.val.state.2.2) := by
    filter_upwards [hr,dr,plant_derivatives P j] with x hx hd hplant
    change M2.vee ((r.val x).transpose * r.dt.val x) = _
    rw [hx,hd,hplant.1]
    change M2.vee (x.val.state.2.1.transpose * (x.val.state.2.1 * hat x.val.state.2.2)) = _
    rw [← Matrix.mul_assoc,x.property.1,one_mul,M2.vee_hat]
  have dw := Signal.dt_congr (t:=plantAngular P j) hw
  have hτ : τ.val =ᶠ[𝓝 j] (fun x => P.moment *ᵥ x.val.rotor 0) := by
    filter_upwards [hw,dw,plant_derivatives P j] with x hx hd hplant
    change M2.eulerTorque P (w.val x) (w.dt.val x) = _
    rw [hx,hd,hplant.2,torque_source]
  refine ⟨hw,hτ,?_⟩
  filter_upwards [hm,hτ] with x hx ht
  change (M2.controlEquiv P).symm (m.val x,τ.val x) = _
  rw [hx,ht]
  exact (M2.controlEquiv P).symm_apply_apply (x.val.rotor 0)

variable {R₀ : Mat3} (A : M2.AttitudePatch P.axis R₀) (i : Fin 3) (side : Bool)

/-- Both center inequalities persist on a single neighborhood of the original physical jet. -/
theorem source_near (hA : j.val.state.2.1 ∈ A.source)
    (hside : M2.OnSide side ((j.val.state.2.1 *ᵥ P.axis) i)) :
    ∀ᶠ x in 𝓝 j, x.val.state.2.1 ∈ A.source ∧ M2.OnSide side ((x.val.state.2.1 *ᵥ P.axis) i) := by
  have hr := (plantRotation P j).continuousAt
  have hc' : Continuous (fun r : Mat3 => (r *ᵥ P.axis) i) := by
    simp [mulVec,dotProduct]; fun_prop
  have hc := hc'.continuousAt.comp hr
  have hm : ∀ᶠ x in 𝓝 j, x.val.state.2.1 ∈ A.source := hr (A.source_open.mem_nhds hA)
  refine hm.and ?_
  cases side
  · exact hc.eventually_lt continuousAt_const hside
  · exact continuousAt_const.eventually_lt hc hside

/-- Reading two slopes and a spin from a genuine physical jet reaches the patch target;
decoding the same finite signals there recovers its rotation on a neighborhood. -/
theorem rotation_source (f : Signal (plantGeometry P) j Two) (χ : Signal (plantGeometry P) j ℝ)
    (hA : j.val.state.2.1 ∈ A.source) (hside : M2.OnSide side ((j.val.state.2.1 *ᵥ P.axis) i))
    (hf : f.val =ᶠ[𝓝 j] fun x => slopes i (x.val.state.2.1 *ᵥ P.axis))
    (hχ : χ.val =ᶠ[𝓝 j] fun x => A.spin x.val.state.2.1) :
    ∃ ht : (slopeAxis i side (f.val j),χ.val j) ∈ A.target,
      (rotation P A i side f χ ht).val =ᶠ[𝓝 j] fun x => x.val.state.2.1 := by
  have same : ∀ᶠ x in 𝓝 j,
      (slopeAxis i side (f.val x),χ.val x) = (x.val.state.2.1 *ᵥ P.axis,A.spin x.val.state.2.1) := by
    filter_upwards [hf,hχ,source_near P j A i side hA hside] with x hx hs hh
    rw [hx,hs,slopeAxis_slopes i ((M2.rotation_dot x.property _ _).trans (M2.axis_unit P)) hh.2]
  refine ⟨same.self_of_nhds ▸ A.forward_into _ hA j.property, ?_⟩
  filter_upwards [same,source_near P j A i side hA hside] with x he ht
  exact (congrArg A.decode he).trans (A.decode_encode _ ht.1 x.property)

end RigidBodyFlatness.M3.AttitudeObs
