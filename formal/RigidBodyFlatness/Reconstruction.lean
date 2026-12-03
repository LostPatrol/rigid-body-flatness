/- Position and a single spin output reconstruct the state and raw rotors through order four. -/
module
public import RigidBodyFlatness.AttitudeInterface
public import RigidBodyFlatness.M2Kinematics
public import RigidBodyFlatness.Prolongation
import Mathlib.Tactic

@[expose] public section
noncomputable section
open Matrix Filter
open scoped Matrix.Norms.Elementwise ContDiff Topology

namespace RigidBodyFlatness.M2

/-- First three physical outputs, regarded as a continuous linear projection. -/
def pos3 : Four →L[ℝ] V3 := LinearMap.toContinuousLinearMap
  { toFun := fun u i => u i.castSucc, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }

/-- Outputs in the order position followed by scalar spin. -/
def packOutput (v : V3) (φ : ℝ) : Four := ![v 0, v 1, v 2, φ]

/-- Position survives the output packing. -/
@[simp] theorem pos3_pack (v : V3) (φ : ℝ) : pos3 (packOutput v φ) = v := by
  funext i; fin_cases i <;> rfl

/-- Packing the four original components is the identity. -/
theorem pack_pos3 (u : Four) : packOutput (pos3 u) (u 3) = u := by
  funext i; fin_cases i <;> rfl

/-- Truncate a finite output jet without changing physical time. -/
def freeCut (m : ℕ) {n : ℕ} (h : m ≤ n) (z : FreeLevel n) : FreeLevel m :=
  (z.1, fun i => z.2 ⟨i.val, lt_of_lt_of_le i.isLt (Nat.succ_le_succ h)⟩)

/-- Finite truncation agrees with the infinite-jet prefix. -/
@[simp] theorem freeCut_prefix (m : ℕ) {n : ℕ} (h : m ≤ n) (y : OutputJet) :
    freeCut m h (freePrefix n y) = freePrefix m y := rfl

/-- Every finite jet projection is smooth. -/
theorem smooth_freeCut (m : ℕ) {n : ℕ} (h : m ≤ n) : ContDiff ℝ ∞ (freeCut m h) := by
  unfold freeCut; fun_prop

/-- Specific acceleration measured by the second derivative of the position output. -/
def accForce (P : Plant) (z : FreeLevel 2) : V3 := pos3 (z.2 2) - P.gravity

/-- Axis and spin supplied to the local attitude chart. -/
def forceSpin (P : Plant) (side : Bool) (z : FreeLevel 2) : V3 × ℝ :=
  (axisOfForce side (accForce P z), z.2 0 3)

/-- Reconstructed rotation on the second output jet. -/
def attitude2 (P : Plant) {R₀ : Mat3} (A : AttitudePatch P.axis R₀) (side : Bool) (z : FreeLevel 2) : Mat3 :=
  A.decode (forceSpin P side z)

/-- Angular velocity in body coordinates obtained by differentiating the reconstructed attitude. -/
def angular3 (P : Plant) {R₀ : Mat3} (A : AttitudePatch P.axis R₀) (side : Bool) (z : FreeLevel 3) : V3 :=
  vee ((attitude2 P A side (freeCut 2 (by decide) z)).transpose * freeD 2 (attitude2 P A side) z)

/-- Euler torque from the reconstructed body angular velocity and acceleration. -/
def eulerTorque (P : Plant) (w dw : V3) : V3 :=
  P.inertia.mulVec dw + crossProduct w (P.inertia.mulVec w)

/-- Complete inverse, with explicit order four and the original rotor vector. -/
def parallelInverse (P : Plant) {R₀ : Mat3} (A : AttitudePatch P.axis R₀) (side : Bool)
    (z : FreeLevel 4) : State × Four :=
  let q := freeCut 2 (by decide) z
  let R := attitude2 P A side q
  let w := angular3 P A side (freeCut 3 (by decide) z)
  let τ := eulerTorque P w (freeD 3 (angular3 P A side) z)
  (((pos3 (z.2 0), pos3 (z.2 1)), (R, w)), (controlEquiv P).symm (signedLength side (accForce P q), τ))

/-- The branch of admissible accelerations and spins is an open finite output cylinder. -/
def reconstructionTarget (P : Plant) {R₀ : Mat3} (A : AttitudePatch P.axis R₀) (side : Bool) :
    Cylinder FreeLevel where
  depth := 2
  base := {z | accForce P z ≠ 0 ∧ forceSpin P side z ∈ A.target}
  isOpen_base := by
    apply isOpen_iff_mem_nhds.mpr
    intro z hz
    have hf : ContDiff ℝ ∞ (accForce P) := by unfold accForce; fun_prop
    have hp := ((smooth_signed side hz.1).2.comp z hf.contDiffAt).prodMk
      (show ContDiffAt ℝ ∞ (fun q : FreeLevel 2 => q.2 0 3) z by fun_prop)
    exact (hf.continuous.continuousAt.eventually_ne hz.1).and
      (hp.continuousAt (A.target_open.mem_nhds hz.2))

/-- The plant source requires the specified thrust sign and local physical attitude patch. -/
def reconstructionSource (P : Plant) {R₀ : Mat3} (A : AttitudePatch P.axis R₀) (side : Bool) :
    Cylinder MotionLevel where
  depth := 0
  base := {z | OnSide side (P.thrust (z.2 0)) ∧ z.1.2.2.1 ∈ A.source}
  isOpen_base := by
    have hμ : Continuous (fun z : MotionLevel 0 => P.thrust (z.2 0)) :=
      (continuous_fst.comp (controlEquiv P).continuous).comp (by fun_prop)
    have hside : IsOpen {z : MotionLevel 0 | OnSide side (P.thrust (z.2 0))} := by
      cases side
      · exact isOpen_lt hμ continuous_const
      · exact isOpen_lt continuous_const hμ
    exact hside.inter (A.source_open.preimage (show Continuous (fun z : MotionLevel 0 => z.1.2.2.1) by fun_prop))

/-- Position/spin forward map and the finite fourth-order raw-rotor inverse. -/
def parallelMaps (P : Plant) {R₀ : Mat3} (A : AttitudePatch P.axis R₀) (side : Bool) : ChartMaps where
  source := reconstructionSource P A side
  target := reconstructionTarget P A side
  forwardLevel := 0
  inverseLevel := 4
  forward z := packOutput z.1.2.1.1 (A.spin z.1.2.2.1)
  inverse := parallelInverse P A side

variable (P : Plant) {R₀ : Mat3} (A : AttitudePatch P.axis R₀) (side : Bool)

/-- The position and spin outputs are smooth in the ambient state near each physical source point. -/
theorem parallel_forward_smooth (j : MotionJet) (hj : (parallelMaps P A side).source.onMotion j.val) :
    ContDiffAt ℝ ∞ (parallelMaps P A side).forward (motionPrefix 0 j.val) := by
  have hspin := (A.spin_smooth _ hj.2).comp (motionPrefix 0 j.val)
    (show ContDiffAt ℝ ∞ (fun z : MotionLevel 0 => z.1.2.2.1) _ by fun_prop)
  apply contDiffAt_pi.mpr; intro i
  fin_cases i <;> first | exact hspin | change ContDiffAt ℝ ∞ (fun z : MotionLevel 0 => z.1.2.1.1 _) _; fun_prop

/-- Smoothness of the normalized force and spin yields smooth attitude reconstruction. -/
theorem parallel_attitude_smooth (y : OutputJet) (hy : (parallelMaps P A side).target.onOutput y) :
    ContDiffAt ℝ ∞ (attitude2 P A side) (freePrefix 2 y) := by
  change accForce P (freePrefix 2 y) ≠ 0 ∧ forceSpin P side (freePrefix 2 y) ∈ A.target at hy
  have hf : ContDiff ℝ ∞ (accForce P) := by unfold accForce; fun_prop
  apply (A.decode_smooth _ hy.2).comp (freePrefix 2 y)
  exact ((smooth_signed side hy.1).2.comp (freePrefix 2 y) hf.contDiffAt).prodMk (by fun_prop)

/-- The angular coordinate extraction is polynomial in a matrix and its derivative. -/
private theorem smooth_body : ContDiff ℝ ∞ (fun z : Mat3 × Mat3 => vee (z.1.transpose * z.2)) := by
  apply contDiff_pi.mpr; intro i
  fin_cases i <;> simp [vee, Matrix.mul_apply] <;> fun_prop

/-- One total differentiation preserves the smoothness of the angular velocity on the inverse domain. -/
theorem parallel_angular_smooth (y : OutputJet) (hy : (parallelMaps P A side).target.onOutput y) :
    ContDiffAt ℝ ∞ (angular3 P A side) (freePrefix 3 y) := by
  have hR := parallel_attitude_smooth P A side y hy
  have hd := Prolongation.smooth_freeIter 2 _ y hR 1
  exact smooth_body.contDiffAt.comp (freePrefix 3 y)
    ((hR.comp (freePrefix 3 y) (smooth_freeCut 2 (n := 3) (by decide)).contDiffAt).prodMk hd)

/-- Euler torque is polynomial in the two angular variables. -/
private theorem smooth_torque : ContDiff ℝ ∞ (fun z : V3 × V3 => eulerTorque P z.1 z.2) := by
  apply contDiff_pi.mpr; intro i
  fin_cases i <;> simp [eulerTorque, cross_apply, Matrix.mulVec, dotProduct] <;> fun_prop

/-- The whole inverse is smooth, including the physical rotor inputs. -/
theorem parallel_inverse_smooth (y : OutputJet) (hy : (parallelMaps P A side).target.onOutput y) :
    ContDiffAt ℝ ∞ (parallelMaps P A side).inverse (freePrefix 4 y) := by
  have hR := (parallel_attitude_smooth P A side y hy).comp (freePrefix 4 y)
    (smooth_freeCut 2 (n := 4) (by decide)).contDiffAt
  have hw := parallel_angular_smooth P A side y hy
  have hwl := hw.comp (freePrefix 4 y) (smooth_freeCut 3 (n := 4) (by decide)).contDiffAt
  have hd := Prolongation.smooth_freeIter 3 _ y hw 1
  have hτ := (smooth_torque P).contDiffAt.comp _ (hwl.prodMk hd)
  have hf : ContDiff ℝ ∞ (accForce P) := by unfold accForce; fun_prop
  change accForce P (freePrefix 2 y) ≠ 0 ∧ forceSpin P side (freePrefix 2 y) ∈ A.target at hy
  have hμ := (((smooth_signed side hy.1).1.comp (freePrefix 2 y) hf.contDiffAt).comp (freePrefix 4 y)
    (smooth_freeCut 2 (n := 4) (by decide)).contDiffAt)
  have hp (i : Fin 5) : ContDiffAt ℝ ∞ (fun z : FreeLevel 4 => pos3 (z.2 i)) (freePrefix 4 y) := by fun_prop
  exact (((hp 0).prodMk (hp 1)).prodMk (hR.prodMk hwl)).prodMk
    ((controlEquiv P).symm.contDiff.contDiffAt.comp _ (hμ.prodMk hτ))

end RigidBodyFlatness.M2
