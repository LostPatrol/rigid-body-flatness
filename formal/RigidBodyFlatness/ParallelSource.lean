/- Source-side positions, attitude, angular velocity, and raw rotor recovery for the parallel chart. -/
module
public import RigidBodyFlatness.Reconstruction
public import RigidBodyFlatness.PhysicalProbe
public import RigidBodyFlatness.AttitudePatch

@[expose] public section
noncomputable section

open Filter Matrix
open scoped Topology ContDiff Matrix.Norms.Elementwise

namespace RigidBodyFlatness.M2

/-- A physical Cartan probe through every raw motion jet, using the Cayley rotation curve. -/
theorem physical_motion_probe (P : Plant) (j : MotionJet) :
    ∃ γ : ℝ → MotionData, Prolongation.PlantCurveAt P γ j.val ∧
      ∀ᶠ s in 𝓝 0, ProperRotation (γ s).state.2.1 := by
  obtain ⟨r, hr, hphys, hvel⟩ := exists_rotation_curve j.val.state.2.1 j.property j.val.state.2.2
  exact motion_probe_of_rotation P j.val r hr (Filter.Eventually.of_forall hphys) hvel

/-- Position projection from the raw ambient state. -/
private def positionPart : State →L[ℝ] V3 :=
  (ContinuousLinearMap.fst ℝ V3 V3).comp (ContinuousLinearMap.fst ℝ _ _)

/-- Linear velocity projection from the raw ambient state. -/
private def velocityPart : State →L[ℝ] V3 :=
  (ContinuousLinearMap.snd ℝ V3 V3).comp (ContinuousLinearMap.fst ℝ _ _)

/-- Matrix attitude projection from the raw ambient state. -/
private def attitudePart : State →L[ℝ] Mat3 :=
  (ContinuousLinearMap.fst ℝ Mat3 V3).comp (ContinuousLinearMap.snd ℝ _ _)

/-- Body angular velocity projection from the raw ambient state. -/
private def angularPart : State →L[ℝ] V3 :=
  (ContinuousLinearMap.snd ℝ Mat3 V3).comp (ContinuousLinearMap.snd ℝ _ _)

/-- A finite output observable equal to a state projection on the physical source has
total derivative equal to the corresponding component of the raw vector field. -/
private theorem derivative_of_state_read {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : Plant) (M : ChartMaps) (j : MotionJet)
    (hj : M.source.onMotion j.val) (hs : ContDiffAt ℝ ∞ M.forward (motionPrefix M.forwardLevel j.val))
    (n : ℕ) (f : FreeLevel n → E) (L : State →L[ℝ] E)
    (hf : DifferentiableAt ℝ f (freePrefix n (M.toOutput P j.val)))
    (he : ∀ z : MotionJet, M.source.onMotion z.val → f (freePrefix n (M.toOutput P z.val)) = L z.val.state) :
    freeD n f (freePrefix (n + 1) (M.toOutput P j.val)) = L (P.rhs j.val.state (j.val.rotor 0)) := by
  obtain ⟨γ, hγ, hphys⟩ := physical_motion_probe P j
  have lhs := (hγ.toOutput M hs).deriv n f hf
  have rhs := L.hasFDerivAt.comp_hasDerivAt 0 hγ.state
  refine lhs.unique (rhs.congr_of_eventuallyEq ?_)
  filter_upwards [hphys, hγ.onMotion M.source hj] with s hp hsrc
  exact he ⟨γ s, hp⟩ hsrc

variable (P : Plant) {R₀ : Mat3} (A : AttitudePatch P.axis R₀) (side : Bool)

/-- The position derivative in the forward output equals the original inertial velocity. -/
private theorem forward_velocity (j : MotionJet)
    (hj : (parallelMaps P A side).source.onMotion j.val) :
    pos3 (((parallelMaps P A side).toOutput P j.val).2 1) = j.val.state.1.2 := by
  obtain ⟨γ, hγ, hphys⟩ := physical_motion_probe P j
  exact projected_output_deriv hγ (parallelMaps P A side) hphys hj (parallel_forward_smooth P A side j hj)
    pos3 0 (fun z => z.state.1.1) j.val.state.1.2
    (positionPart.hasFDerivAt.comp_hasDerivAt 0 hγ.state) (fun z _ => pos3_pack _ _)

/-- A second physical differentiation gives the unmodified translational acceleration. -/
private theorem forward_acceleration (j : MotionJet)
    (hj : (parallelMaps P A side).source.onMotion j.val) :
    pos3 (((parallelMaps P A side).toOutput P j.val).2 2) =
      (P.rhs j.val.state (j.val.rotor 0)).1.2 := by
  obtain ⟨γ, hγ, hphys⟩ := physical_motion_probe P j
  exact projected_output_deriv hγ (parallelMaps P A side) hphys hj (parallel_forward_smooth P A side j hj)
    pos3 1 (fun z => z.state.1.2) (P.rhs j.val.state (j.val.rotor 0)).1.2
    (velocityPart.hasFDerivAt.comp_hasDerivAt 0 hγ.state) (forward_velocity P A side)

/-- On the chosen open sign branch the acceleration determines thrust and the rotated unit axis. -/
private theorem source_force (hC : P.coupling = 0) (j : MotionJet)
    (hj : (parallelMaps P A side).source.onMotion j.val) :
    let f := accForce P (freePrefix 2 ((parallelMaps P A side).toOutput P j.val))
    f ≠ 0 ∧ signedLength side f = P.thrust (j.val.rotor 0) ∧
      axisOfForce side f = j.val.state.2.1.mulVec P.axis := by
  let μ := P.thrust (j.val.rotor 0)
  let b := j.val.state.2.1.mulVec P.axis
  have unit : dotProduct b b = 1 := (rotation_dot j.property _ _).trans (axis_unit P)
  have hs : OnSide side μ := hj.1
  have hμ : μ ≠ 0 := by cases side; exact hs.ne; exact hs.ne'
  have hb : b ≠ 0 := by
    intro h
    rw [h, zero_dotProduct] at unit
    exact zero_ne_one unit
  have hF : accForce P (freePrefix 2 ((parallelMaps P A side).toOutput P j.val)) = μ • b := by
    change pos3 (((parallelMaps P A side).toOutput P j.val).2 2) - P.gravity = _
    rw [forward_acceleration P A side j hj, parallel_acceleration P hC]
    exact add_sub_cancel_left _ _
  exact hF ▸ ⟨smul_ne_zero hμ hb, signed_recover unit hs⟩

/-- Every physical jet in the signed source maps into the entire acceleration-and-spin target. -/
theorem parallel_forward_into (hC : P.coupling = 0)
    (j : MotionJet) (hj : (parallelMaps P A side).source.onMotion j.val) :
    (parallelMaps P A side).target.onOutput ((parallelMaps P A side).toOutput P j.val) := by
  obtain ⟨hf, _, hb⟩ := source_force P A side hC j hj
  refine ⟨hf, ?_⟩
  change (axisOfForce side (accForce P (freePrefix 2 ((parallelMaps P A side).toOutput P j.val))),
    A.spin j.val.state.2.1) ∈ A.target
  rw [hb]
  exact A.forward_into _ hj.2 j.property

/-- At every source point the second-order reconstruction recovers the physical attitude. -/
private theorem source_attitude (hC : P.coupling = 0) (j : MotionJet)
    (hj : (parallelMaps P A side).source.onMotion j.val) :
    attitude2 P A side (freePrefix 2 ((parallelMaps P A side).toOutput P j.val)) = j.val.state.2.1 := by
  obtain ⟨_, _, hb⟩ := source_force P A side hC j hj
  change A.decode (axisOfForce side (accForce P _), A.spin j.val.state.2.1) = _
  rw [hb]
  exact A.decode_encode _ hj.2 j.property

/-- The third-order angular reconstruction follows by differentiating attitude on the physical source. -/
private theorem source_angular (hC : P.coupling = 0) (j : MotionJet)
    (hj : (parallelMaps P A side).source.onMotion j.val) :
    angular3 P A side (freePrefix 3 ((parallelMaps P A side).toOutput P j.val)) = j.val.state.2.2 := by
  have ht := parallel_forward_into P A side hC j hj
  have dR := derivative_of_state_read P (parallelMaps P A side) j hj
    (parallel_forward_smooth P A side j hj) 2 (attitude2 P A side) attitudePart
    ((parallel_attitude_smooth P A side _ ht).differentiableAt (by simp))
    (source_attitude P A side hC)
  unfold angular3
  rw [freeCut_prefix, source_attitude P A side hC j hj, dR]
  change vee (j.val.state.2.1.transpose * (j.val.state.2.1 * hat j.val.state.2.2)) = _
  rw [← Matrix.mul_assoc, j.property.1, Matrix.one_mul, vee_hat]

/-- Newton--Euler angular acceleration inverts the Euler torque formula for the original rotors. -/
private theorem torque_from_angular (x : State) (u : Four) :
    eulerTorque P x.2.2 (P.rhs x u).2.2 = P.moment.mulVec u := by
  change P.inertia.mulVec (P.inertia⁻¹.mulVec (_ - _)) + _ = _
  rw [mulVec_mulVec, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp P.inertia_pos.isUnit),
    one_mulVec, sub_add_cancel]

/-- The order-four inverse recovers the original state and its signed rotor vector on the source. -/
theorem parallel_motion_zero (hC : P.coupling = 0)
    (j : MotionJet) (hj : (parallelMaps P A side).source.onMotion j.val) :
    (parallelMaps P A side).inverse (freePrefix (parallelMaps P A side).inverseLevel
      ((parallelMaps P A side).toOutput P j.val)) = (j.val.state, j.val.rotor 0) := by
  let y := (parallelMaps P A side).toOutput P j.val
  have ht := parallel_forward_into P A side hC j hj
  have dω := derivative_of_state_read P (parallelMaps P A side) j hj
    (parallel_forward_smooth P A side j hj) 3 (angular3 P A side) angularPart
    ((parallel_angular_smooth P A side y ht).differentiableAt (by simp))
    (source_angular P A side hC)
  have hpos : pos3 (y.2 0) = j.val.state.1.1 := pos3_pack _ _
  have hv : pos3 (y.2 1) = j.val.state.1.2 := forward_velocity P A side j hj
  have hR := source_attitude P A side hC j hj
  have hω := source_angular P A side hC j hj
  have hμ := (source_force P A side hC j hj).2.1
  change (((pos3 (y.2 0), pos3 (y.2 1)), (attitude2 P A side (freePrefix 2 y),
    angular3 P A side (freePrefix 3 y))), (controlEquiv P).symm
    (signedLength side (accForce P (freePrefix 2 y)), eulerTorque P (angular3 P A side (freePrefix 3 y))
      (freeD 3 (angular3 P A side) (freePrefix 4 y)))) = _
  rw [hpos, hv, hR, hω, dω, hμ]
  change (_, (controlEquiv P).symm (P.thrust (j.val.rotor 0),
    eulerTorque P j.val.state.2.2 (P.rhs j.val.state (j.val.rotor 0)).2.2)) = _
  rw [torque_from_angular]
  exact Prod.ext rfl ((controlEquiv P).symm_apply_apply (j.val.rotor 0))

end RigidBodyFlatness.M2
