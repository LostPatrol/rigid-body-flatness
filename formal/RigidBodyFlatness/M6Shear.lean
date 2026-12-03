/- The original force-variation shear and the affine virtual-momentum row in the same physical coordinates. -/
module
public import RigidBodyFlatness.M5AdjointMotion
import all RigidBodyFlatness.AttitudePatch
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace RigidBodyFlatness.M6
open Matrix M5
open scoped Matrix.Norms.Elementwise

/-- Coefficient of the angular rate variation in the original Euler torque. -/
def torqueN (P : Plant) (w : V3) : Mat3 :=
  -(P.inertia * hat w) - hat (P.inertia *ᵥ w) + hat w * P.inertia

/-- The translational shear tensor T=R Mc Rᵀ. -/
def shearT (P : Plant) (R : Mat3) : Mat3 := R * Mc P * Rᵀ

/-- The tensor E multiplying the first derivative of the spatial angular variation. -/
def shearE (P : Plant) (R : Mat3) (w : V3) : Mat3 :=
  R * ((P.mass⁻¹ • P.coupling) * torqueN P w) * Rᵀ

/-- Physical first derivative of the shear tensor in the frame rotating with w. -/
def shearDT (P : Plant) (R : Mat3) (w : V3) : Mat3 :=
  R * (hat w * Mc P - Mc P * hat w) * Rᵀ

/-- The shear coefficient L=E−2DT of the manuscript. -/
def shearL (P : Plant) (R : Mat3) (w : V3) : Mat3 := shearE P R w - (shearDT P R w + shearDT P R w)

/-- The derivative in shearDT is the actual time derivative prescribed by the rotation equation. -/
theorem shearT_deriv (P : Plant) {R : ℝ → Mat3} {t : ℝ} {w : V3}
    (hd : HasDerivAt R (R t * hat w) t) :
    HasDerivAt (fun s => shearT P (R s)) (shearDT P (R t) w) t := by
  have d := M2.derivAt_matMul (M2.derivAt_matMul hd (hasDerivAt_const t (Mc P))) (M2.derivAt_transpose hd)
  apply d.congr_deriv
  simp only [shearDT,transpose_mul,M2.hat_skew,mul_zero,add_zero,neg_mul,mul_neg,
    mul_sub,sub_mul,Matrix.mul_assoc]
  abel

/-- Inertia inversion in E accounts for both mixed terms of the Euler gyroscopic force. -/
private theorem body_E (P : Plant) (w ξ : V3) :
    ((P.mass⁻¹ • P.coupling) * torqueN P w) *ᵥ ξ = Mc P *ᵥ (dgyro P w ξ - w ⨯₃ ξ) := by
  rw [← mulVec_mulVec,smul_mulVec,←mc_inv,torqueN]
  apply congrArg (Mc P *ᵥ ·)
  simp only [add_mulVec,sub_mulVec,neg_mulVec,←mulVec_mulVec,M3.hat_action,mulVec_add,mulVec_sub,mulVec_neg]
  have inv := P.inertia_pos.isUnit
  have ji : P.inertia⁻¹ *ᵥ (P.inertia *ᵥ (w ⨯₃ ξ)) = w ⨯₃ ξ := by
    rw [mulVec_mulVec,nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp inv),one_mulVec]
  rw [ji,←cross_anticomm ξ (P.inertia *ᵥ w)]
  simp only [dgyro,mulVec_add,mulVec_neg]
  abel

/-- Acting on a spatial angular variation cancels one pair of physical attitude matrices. -/
private theorem conjugate_act (R A : Mat3) (hR : ProperRotation R) (ξ : V3) :
    (R*A*Rᵀ) *ᵥ (R *ᵥ ξ) = R *ᵥ (A *ᵥ ξ) := by
  rw [mulVec_mulVec,Matrix.mul_assoc (R*A),hR.1,mul_one,←mulVec_mulVec]

/-- Both position and velocity shear terms are evaluated on the original twelve-state variation. -/
def shearRow (P : Plant) (R : Mat3) (w center slope : V3) (v : Variation) : ℝ :=
  let η := R *ᵥ v.2.1
  let dη := R *ᵥ v.2.2
  let z := v.1.1 - shearT P R *ᵥ η
  let vz := v.1.2 - shearT P R *ᵥ dη - (shearDT P R w + shearL P R w) *ᵥ η
  center ⬝ᵥ vz - slope ⬝ᵥ z

/-- The virtual-momentum invariant is exactly λ·v_z−λ₁·z_v from the spatial force variation. -/
theorem shearRow_eq_adjoint (P : Plant) (R : Mat3) (hR : ProperRotation R) (w n r : V3) (v : Variation) :
    shearRow P R w (R *ᵥ n) (R *ᵥ r) v = adjoint P R n r w v := by
  have sumL : shearDT P R w + shearL P R w = shearE P R w - shearDT P R w := by unfold shearL; abel
  have momentum_eq (ξ : V3) : momentum P n r w ⬝ᵥ ξ =
      n ⬝ᵥ (Mc P *ᵥ dgyro P w ξ - (w ⨯₃ (Mc P *ᵥ ξ) + ξ ⨯₃ (Mc P *ᵥ w))) - r ⬝ᵥ (Mc P *ᵥ ξ) := by
    rw [dotProduct_comm (momentum P n r w),momentum,dotProduct_sub,hess_pair,polar_swap P ξ w,
      dotProduct_transpose_mulVec,polar_formula]
    rfl
  dsimp only [shearRow]
  rw [sumL]
  simp only [shearE,shearDT,shearT,conjugate_act R _ hR,body_E,sub_mulVec]
  simp only [←mulVec_mulVec,M3.hat_action,mulVec_sub,dotProduct_sub,M2.rotation_dot hR,
    adjoint,LinearMap.coe_mk,AddHom.coe_mk,momentum_eq,dotProduct_add]
  ring

end RigidBodyFlatness.M6
