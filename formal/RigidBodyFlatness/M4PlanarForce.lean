/- The shifted Newton equation in original coordinates, with the physical rotor allocation. -/
module
public import RigidBodyFlatness.M4PlanarFrame
import RigidBodyFlatness.M3Linearization
import Mathlib.Tactic

@[expose] public section
noncomputable section
open Matrix
open scoped Matrix.Norms.Elementwise
namespace RigidBodyFlatness.M4

/-- The body-coordinate quadratic force generated when the angular acceleration is eliminated. -/
def Q (P : Plant) (w : V3) : V3 :=
  let Mc := P.mass⁻¹ • (P.coupling * P.inertia)
  Mc *ᵥ (P.inertia⁻¹ *ᵥ (w ⨯₃ (P.inertia *ᵥ w))) - w ⨯₃ (Mc *ᵥ w)

/-- The original hat convention acts by left cross product. -/
theorem hat_action (a v : V3) : hat a *ᵥ v = a ⨯₃ v := M3.hat_action a v

/-- Under the original skew coupling the body force uses only Euler's drift and angular velocity. -/
theorem Q_skew (P : Plant) (β : ℝ)
    (hMc : P.mass⁻¹ • (P.coupling * P.inertia) = β • hat P.axis) (w : V3) :
    Q P w = β • (P.axis ⨯₃ (P.inertia⁻¹ *ᵥ (w ⨯₃ (P.inertia *ᵥ w))) +
      w ⨯₃ (w ⨯₃ P.axis)) := by
  change (_ *ᵥ _) - w ⨯₃ (_ *ᵥ w) = _
  rw [hMc,smul_mulVec,smul_mulVec,hat_action,hat_action,map_smul,
    ← cross_anticomm w P.axis, map_neg,smul_neg,sub_neg_eq_add,smul_add]

/-- The shifted acceleration equals thrust along the actual axis plus the quadratic body force. -/
theorem shifted_force_Q (P : Plant) (β : ℝ)
    (hMc : P.mass⁻¹ • (P.coupling * P.inertia) = β • hat P.axis)
    (x : State) (u : Four) :
    (P.rhs x u).1.2 - P.gravity + β • (x.2.1 *ᵥ
      (x.2.2 ⨯₃ (x.2.2 ⨯₃ P.axis) + (P.rhs x u).2.2 ⨯₃ P.axis)) =
    P.thrust u • (x.2.1 *ᵥ P.axis) + x.2.1 *ᵥ Q P x.2.2 := by
  let w := x.2.2
  let f := P.inertia⁻¹ *ᵥ (w ⨯₃ (P.inertia *ᵥ w))
  let a := (P.rhs x u).2.2
  have ea : a + f = P.inertia⁻¹ *ᵥ (P.moment *ᵥ u) := by
    change P.inertia⁻¹ *ᵥ (_ - _) + _ = _
    rw [mulVec_sub,sub_add_cancel]
  have inv := mul_nonsing_inv P.inertia ((isUnit_iff_isUnit_det _).mp P.inertia_pos.isUnit)
  have torque : P.mass⁻¹ • (P.coupling *ᵥ (P.moment *ᵥ u)) =
      β • (P.axis ⨯₃ (a+f)) := by
    calc
      _ = (P.mass⁻¹ • (P.coupling * P.inertia)) *ᵥ (a+f) := by
        rw [ea,smul_mulVec,← mulVec_mulVec,mulVec_mulVec _ P.inertia P.inertia⁻¹,inv,one_mulVec]
      _ = _ := by rw [hMc,smul_mulVec,hat_action]
  rw [M3.acceleration_split,Q_skew P β hMc]
  change P.gravity + P.thrust u • (x.2.1 *ᵥ P.axis) +
    P.mass⁻¹ • (x.2.1 *ᵥ (P.coupling *ᵥ (P.moment *ᵥ u))) - P.gravity +
    β • (x.2.1 *ᵥ (w ⨯₃ (w ⨯₃ P.axis) + a ⨯₃ P.axis)) =
    P.thrust u • (x.2.1 *ᵥ P.axis) + x.2.1 *ᵥ (β • (P.axis ⨯₃ f + w ⨯₃ (w ⨯₃ P.axis)))
  rw [← mulVec_smul _ P.mass⁻¹,torque,map_add,← cross_anticomm P.axis a]
  simp only [mulVec_smul,smul_add,mulVec_add,mulVec_neg,smul_neg]
  abel

/-- Proper rotations carry a body cross product to the spatial cross product. -/
theorem rotation_cross {R : Mat3} (h : ProperRotation R) (v w : V3) :
    R *ᵥ (v ⨯₃ w) = (R *ᵥ v) ⨯₃ (R *ᵥ w) := by
  have triple (u : V3) : (R *ᵥ u) ⬝ᵥ ((R *ᵥ v) ⨯₃ (R *ᵥ w)) = u ⬝ᵥ (v ⨯₃ w) := by
    let U : Mat3 := ![u,v,w]
    have rows : (![R *ᵥ u,R *ᵥ v,R *ᵥ w] : Mat3) = U * Rᵀ := by
      ext i j
      rw [Matrix.mul_apply]
      fin_cases i <;> simp [U,mulVec,dotProduct,mul_comm]
    rw [triple_product_eq_det,rows,det_mul,det_transpose,h.2,mul_one]
    exact (triple_product_eq_det u v w).symm
  funext i
  let k : V3 := Pi.single i 1
  have rt : R *ᵥ (Rᵀ *ᵥ k) = k := by
    rw [mulVec_mulVec,show R*Rᵀ=1 from (M2.rotation_transpose h).1,one_mulVec]
  have hk := (M2.rotation_dot h (Rᵀ *ᵥ k) (v ⨯₃ w)).trans (triple (Rᵀ *ᵥ k)).symm
  rw [rt] at hk
  simpa [k] using hk

end RigidBodyFlatness.M4
