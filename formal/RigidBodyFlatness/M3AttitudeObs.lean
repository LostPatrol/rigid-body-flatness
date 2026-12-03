/- Two-slope and spin reconstruction with the actual rotational dynamics and signed rotors. -/
module
public import RigidBodyFlatness.M3AttitudeSignal
public import RigidBodyFlatness.M3Physical
import all RigidBodyFlatness.AttitudePatch
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace RigidBodyFlatness.M3.AttitudeObs
open Matrix Filter
open scoped Topology ContDiff Matrix.Norms.Elementwise

variable {J E : Type*} [TopologicalSpace J] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {G : Geometry J E} {j : J}
variable (P : Plant) {R₀ : Mat3} (A : M2.AttitudePatch P.axis R₀) (i : Fin 3) (side : Bool)

/-- Normalize the two freely varying slope values to a physical unit thrust axis. -/
def axis (f : Signal G j Two) : Signal G j V3 :=
  f.map (slopeAxis i side) (.of_forall fun _ => (slopeAxis_smooth i side).contDiffAt)

/-- The patch target holds at every nearby jet after checking only the center. -/
theorem target_near (f : Signal G j Two) (χ : Signal G j ℝ)
    (h : (slopeAxis i side (f.val j),χ.val j) ∈ A.target) :
    ∀ᶠ x in 𝓝 j, (slopeAxis i side (f.val x),χ.val x) ∈ A.target :=
  ((axis i side f).prod χ).continuousAt (A.target_open.mem_nhds h)

/-- Reconstruct an ambiently smooth proper rotation from two slopes and the spin. -/
def rotation (f : Signal G j Two) (χ : Signal G j ℝ)
    (h : (slopeAxis i side (f.val j),χ.val j) ∈ A.target) : Signal G j Mat3 :=
  ((axis i side f).prod χ).map A.decode ((target_near P A i side f χ h).mono fun _ hx => A.decode_smooth _ hx)

/-- The reconstructed rotation is physical, belongs to the source, and recovers all three
freely chosen attitude coordinates. -/
theorem rotation_free (f : Signal G j Two) (χ : Signal G j ℝ)
    (h : (slopeAxis i side (f.val j),χ.val j) ∈ A.target) :
    let r := rotation P A i side f χ h
    ∀ᶠ x in 𝓝 j, ProperRotation (r.val x) ∧ r.val x ∈ A.source ∧
      (r.val x) *ᵥ P.axis = slopeAxis i side (f.val x) ∧
      slopes i ((r.val x) *ᵥ P.axis) = f.val x ∧ A.spin (r.val x) = χ.val x := by
  filter_upwards [target_near P A i side f χ h] with x hx
  have hunit := slopeAxis_unit i side (f.val x)
  have back := A.encode_decode _ hx hunit
  change ProperRotation (A.decode _) ∧ A.decode _ ∈ _ ∧ _ ∧ _ ∧ _
  refine ⟨A.decode_proper _ hx hunit,A.decode_into _ hx hunit,congrArg Prod.fst back,?_,congrArg Prod.snd back⟩
  exact (congrArg (slopes i) (congrArg Prod.fst back)).trans (slopes_slopeAxis i side (f.val x))

/-- Read the body angular velocity from the reconstructed orientation and its total derivative. -/
def angular (r : Signal G j Mat3) : Signal G j V3 :=
  (r.prod r.dt).map (fun z => M2.vee (z.1.transpose*z.2)) (.of_forall fun _ => by
    apply contDiffAt_pi.mpr; intro i; fin_cases i <;> simp [M2.vee,Matrix.mul_apply] <;> fun_prop)

/-- The Euler torque is computed by one more actual total differentiation. -/
def torque (w : Signal G j V3) : Signal G j V3 :=
  (w.prod w.dt).map (fun z => M2.eulerTorque P z.1 z.2) (.of_forall fun _ => by
    apply contDiffAt_pi.mpr; intro i; fin_cases i <;> simp [M2.eulerTorque, cross_apply, mulVec, dotProduct] <;> fun_prop)

/-- The inverse allocation returns the original four signed rotor coordinates. -/
def raw (m : Signal G j ℝ) (τ : Signal G j V3) : Signal G j Four :=
  (m.prod τ).map (M2.controlEquiv P).symm (.of_forall fun _ => (M2.controlEquiv P).symm.contDiff.contDiffAt)

/-- The inverse allocation realizes both the prescribed scalar thrust and full body torque. -/
theorem allocation (m : Signal G j ℝ) (τ : Signal G j V3) (x : J) :
    (P.thrust ((raw P m τ).val x),P.moment *ᵥ (raw P m τ).val x) = (m.val x,τ.val x) :=
  (M2.controlEquiv P).apply_symm_apply _

/-- The body kinematic equation follows by differentiating proper rotations on a neighborhood. -/
theorem kinematics (r : Signal G j Mat3) (h : ∀ᶠ x in 𝓝 j, ProperRotation (r.val x)) :
    ∀ᶠ x in 𝓝 j, r.dt.val x = r.val x * hat ((angular r).val x) := by
  filter_upwards [h.eventually_nhds,r.probe_deriv] with x hx hd
  have ht := M2.rotation_tangent hd ((G.tends x).eventually hx)
  simpa only [G.center,angular,Signal.map_val,Signal.prod_val] using ht

/-- Euler's equation for a freely reconstructed angular velocity uses the raw plant inertia. -/
theorem euler (w : Signal G j V3) (m : Signal G j ℝ) (x : J) :
    w.dt.val x = P.inertia⁻¹ *ᵥ (P.moment *ᵥ (raw P m (torque P w)).val x -
      crossProduct (w.val x) (P.inertia *ᵥ w.val x)) := by
  rw [show P.moment *ᵥ _ = _ from congrArg Prod.snd (allocation P m (torque P w) x)]
  simp only [torque,Signal.map_val,Signal.prod_val,M2.eulerTorque]
  rw [add_sub_cancel_right,mulVec_mulVec,nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp P.inertia_pos.isUnit),
    one_mulVec]

/-- Combine kinematics and Euler acceleration on the same neighborhood for any coupling. -/
theorem dynamics (r : Signal G j Mat3) (m : Signal G j ℝ)
    (h : ∀ᶠ x in 𝓝 j, ProperRotation (r.val x)) (p v : J → V3) :
    let w := angular r
    let u := raw P m (torque P w)
    ∀ᶠ x in 𝓝 j, ((r.dt.val x),w.dt.val x) =
      (P.rhs ((p x,v x),(r.val x,w.val x)) (u.val x)).2 := by
  filter_upwards [kinematics r h] with x hx
  exact Prod.ext hx (euler P (angular r) m x)

/-- Apply the slope/spin reconstruction directly to arbitrary finite germs. -/
def ofObservables (f : Fin 2 → G.observables j) (χ : G.observables j)
    (h : (slopeAxis i side (fun k => G.eval j (f k)),G.eval j χ) ∈ A.target) : Signal G j Mat3 :=
  rotation P A i side (Signal.ofTuple f) (Signal.ofObs χ) (by
    rwa [Signal.ofTuple_center,Signal.ofObs_center])

end RigidBodyFlatness.M3.AttitudeObs
