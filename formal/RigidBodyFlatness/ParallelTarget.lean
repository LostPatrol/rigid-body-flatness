/- Physical validity, target-side inverse and Newton--Euler dynamics of the four-output chart. -/
module
public import RigidBodyFlatness.Reconstruction
import Mathlib.Tactic

@[expose] public section
noncomputable section
open Matrix Filter RigidBodyFlatness.Prolongation
open scoped Matrix.Norms.Elementwise ContDiff Topology

namespace RigidBodyFlatness.M2
variable (P : Plant) {R₀ : Mat3} (A : AttitudePatch P.axis R₀) (side : Bool)

/-- The recovered raw rotors have precisely the signed thrust and Euler torque used by the inverse. -/
theorem reconstructed_control (y : OutputJet) :
    let u := ((parallelMaps P A side).toMotion y).rotor 0
    let w := angular3 P A side (freePrefix 3 y)
    (P.thrust u, P.moment.mulVec u) =
      (signedLength side (accForce P (freePrefix 2 y)), eulerTorque P w (freeD 3 (angular3 P A side) (freePrefix 4 y))) :=
  (controlEquiv P).apply_symm_apply _

/-- The attitude returned by the inverse is in SO(3) at every free output jet in its domain. -/
theorem parallel_physical (y : OutputJet) (hy : (parallelMaps P A side).target.onOutput y) :
    ProperRotation ((parallelMaps P A side).toMotion y).state.2.1 :=
  A.decode_proper _ hy.2 (axisOfForce_unit side hy.1)

/-- The inverse returns to the selected sign and rotation patch. -/
theorem parallel_inverse_into (y : OutputJet) (hy : (parallelMaps P A side).target.onOutput y) :
    (parallelMaps P A side).source.onMotion ((parallelMaps P A side).toMotion y) := by
  refine ⟨?_, A.decode_into _ hy.2 (axisOfForce_unit side hy.1)⟩
  change OnSide side (P.thrust (((parallelMaps P A side).toMotion y).rotor 0))
  have hcov : P.thrust (((parallelMaps P A side).toMotion y).rotor 0) =
      signedLength side (accForce P (freePrefix 2 y)) := congrArg Prod.fst (reconstructed_control P A side y)
  rw [hcov]
  exact signedLength_side side hy.1

/-- Position and the spin coordinate are recovered on the free side at order zero. -/
theorem parallel_output_zero (y : OutputJet) (hy : (parallelMaps P A side).target.onOutput y) :
    (parallelMaps P A side).forward (motionPrefix 0 ((parallelMaps P A side).toMotion y)) = y.2 0 := by
  have he := A.encode_decode _ hy.2 (axisOfForce_unit side hy.1)
  have hspin : A.spin (attitude2 P A side (freePrefix 2 y)) = y.2 0 3 := congrArg Prod.snd he
  change packOutput (pos3 (y.2 0)) (A.spin (attitude2 P A side (freePrefix 2 y))) = _
  rw [hspin, pack_pos3]

/-- Differentiate a genuine rotation on the open output cylinder; no skew constraint is assumed. -/
private theorem angular_kinematics (y : OutputJet) (hy : (parallelMaps P A side).target.onOutput y) :
    freeD 2 (attitude2 P A side) (freePrefix 3 y) =
      attitude2 P A side (freePrefix 2 y) * hat (angular3 P A side (freePrefix 3 y)) := by
  have probe := freeProbe_curve y
  let curve := fun t => attitude2 P A side (freePrefix 2 (freeProbe y t))
  have hd : HasDerivAt curve (freeD 2 (attitude2 P A side) (freePrefix 3 y)) 0 :=
    probe.deriv 2 _ ((parallel_attitude_smooth P A side y hy).differentiableAt (by simp))
  have near := probe.onOutput (parallelMaps P A side).target hy
  have hprop : ∀ᶠ t in 𝓝 (0 : ℝ), ProperRotation (curve t) := by
    filter_upwards [near] with t ht
    exact A.decode_proper _ ht.2 (axisOfForce_unit side ht.1)
  have hc : curve 0 = attitude2 P A side (freePrefix 2 y) :=
    congrArg (fun z => attitude2 P A side (freePrefix 2 z)) probe.center
  have h := rotation_tangent hd hprop
  rw [hc] at h
  exact h

/-- The reconstructed position, velocity, rotation and angular velocity obey the original field. -/
theorem parallel_dynamics (hC : P.coupling = 0) (y : OutputJet) (hy : (parallelMaps P A side).target.onOutput y) :
    freeD 4 (fun z => ((parallelMaps P A side).inverse z).1) (freePrefix 5 y) =
      P.rhs ((parallelMaps P A side).toMotion y).state (((parallelMaps P A side).toMotion y).rotor 0) := by
  let M := parallelMaps P A side
  let x := (M.toMotion y).state
  let u := (M.toMotion y).rotor 0
  let R := attitude2 P A side (freePrefix 2 y)
  let w := angular3 P A side (freePrefix 3 y)
  let dw := freeD 3 (angular3 P A side) (freePrefix 4 y)
  let F := accForce P (freePrefix 2 y)
  have probe := freeProbe_curve y
  have hp (k : ℕ) : HasDerivAt (fun t => pos3 ((freeProbe y t).2 k)) (pos3 (y.2 (k + 1))) 0 :=
    pos3.hasFDerivAt.comp_hasDerivAt 0 (probe.output k)
  have hR := probe.deriv 2 (attitude2 P A side) ((parallel_attitude_smooth P A side y hy).differentiableAt (by simp))
  have hw := probe.deriv 3 (angular3 P A side) ((parallel_angular_smooth P A side y hy).differentiableAt (by simp))
  have hs := probe.deriv 4 (fun z => (M.inverse z).1) ((parallel_inverse_smooth P A side y hy).fst.differentiableAt (by simp))
  have hstate := hs.unique (((hp 0).prodMk (hp 1)).prodMk (hR.prodMk hw))
  rw [hstate]
  have hμ : P.thrust u = signedLength side F := congrArg Prod.fst (reconstructed_control P A side y)
  have hτ : P.moment.mulVec u = eulerTorque P w dw := congrArg Prod.snd (reconstructed_control P A side y)
  have haxis : R.mulVec P.axis = axisOfForce side F :=
    congrArg Prod.fst (A.encode_decode _ hy.2 (axisOfForce_unit side hy.1))
  refine Prod.ext (Prod.ext rfl ?_) (Prod.ext (angular_kinematics P A side y hy) ?_)
  · change pos3 (y.2 2) = (P.rhs x u).1.2
    rw [parallel_acceleration P hC, hμ]
    change _ = P.gravity + signedLength side F • R.mulVec P.axis
    rw [haxis, signed_smul_axis side (show F ≠ 0 from hy.1)]
    change _ = P.gravity + (pos3 (y.2 2) - P.gravity)
    abel
  · change dw = (P.inertia⁻¹).mulVec (P.moment.mulVec u - crossProduct w (P.inertia.mulVec w))
    rw [hτ, eulerTorque, add_sub_cancel_right, mulVec_mulVec,
      nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp P.inertia_pos.isUnit), one_mulVec]

end RigidBodyFlatness.M2
