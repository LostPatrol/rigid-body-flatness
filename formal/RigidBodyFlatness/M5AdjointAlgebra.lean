/- Algebra of the constrained affine adjoint against the original drift and four physical input columns. -/
module
public import RigidBodyFlatness.M5Hessian
public import RigidBodyFlatness.M4ChartNormal
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace RigidBodyFlatness.M5
open Matrix
open scoped Matrix.Norms.Elementwise

/-- The original virtual momentum variation paired with an affine spatial adjoint. -/
def adjoint (P : Plant) (R : Mat3) (n r w : V3) : Variation →ₗ[ℝ] ℝ where
  toFun v := (R *ᵥ n) ⬝ᵥ v.1.2 - (R *ᵥ r) ⬝ᵥ v.1.1 -
    n ⬝ᵥ (v.2.1 ⨯₃ (Mc P *ᵥ w) + Mc P *ᵥ v.2.2) - momentum P n r w ⬝ᵥ v.2.1
  map_add' v z := by
    simp [dotProduct_add,mulVec_add]; ring
  map_smul' s v := by
    simp [mulVec_smul,dotProduct_smul,dotProduct_add,smul_eq_mul]; ring

/-- The second mixed Euler term is taken with the original inertia. -/
def dgyro (P : Plant) (w k : V3) : V3 :=
  P.inertia⁻¹ *ᵥ (w ⨯₃ (P.inertia *ᵥ k) + k ⨯₃ (P.inertia *ᵥ w))

/-- Raw moment elimination is valid on every torque, by positive definiteness of J. -/
theorem mc_inv (P : Plant) (z : V3) : Mc P *ᵥ (P.inertia⁻¹ *ᵥ z) = P.mass⁻¹ • (P.coupling *ᵥ z) := by
  rw [Mc,smul_mulVec,←mulVec_mulVec,mulVec_mulVec _ P.inertia P.inertia⁻¹,
    mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp P.inertia_pos.isUnit),one_mulVec]

/-- Splitting the original acceleration before applying the virtual angular displacement. -/
theorem force_per_mass (P : Plant) (u : Four) :
    P.mass⁻¹ • (P.force *ᵥ u) = P.thrust u • P.axis + Mc P *ᵥ (P.inertia⁻¹ *ᵥ (P.moment *ᵥ u)) := by
  rw [mc_inv,M2.force_split,smul_add,smul_smul,←mul_assoc,inv_mul_cancel₀ P.mass_pos.ne',one_mul]

/-- Real angular acceleration plus the free Euler term recovers the applied angular acceleration. -/
theorem torque_gyro (P : Plant) (x : State) (u : Four) :
    (P.rhs x u).2.2 + gyro P x.2.2 = P.inertia⁻¹ *ᵥ (P.moment *ᵥ u) := by
  change P.inertia⁻¹ *ᵥ (_ - _) + P.inertia⁻¹ *ᵥ _ = _
  rw [mulVec_sub,sub_add_cancel]

/-- A horizontal adjoint annihilates each independent raw input, even when transverse coupling is nonzero. -/
theorem adjoint_input (P : Plant) (x : State) (u : Four) (n r : V3)
    (hR : ProperRotation x.2.1) (hn : n ⬝ᵥ P.axis=0) :
    adjoint P x.2.1 n r x.2.2 (P.varInput x u) = 0 := by
  change (x.2.1 *ᵥ n) ⬝ᵥ (P.mass⁻¹ • (x.2.1 *ᵥ (P.force *ᵥ u))) - _ - _ - _ = _
  rw [←mulVec_smul,M2.rotation_dot hR,force_per_mass,dotProduct_add,dotProduct_smul,hn,smul_zero,zero_add]
  simp [Plant.varInput]

/-- The terms forced by the moving body frame and the variation of body angular momentum. -/
private theorem body_work (n r w ξ k mw mk mdw mg mdg π dπ a : V3) (μ : ℝ) :
    -(r-w ⨯₃ n) ⬝ᵥ (ξ ⨯₃ mw + mk) - n ⬝ᵥ (ξ ⨯₃ mdw) - dπ ⬝ᵥ ξ +
      n ⬝ᵥ (ξ ⨯₃ (μ • a + (mdw + mg))) -
      n ⬝ᵥ ((k-w ⨯₃ ξ) ⨯₃ mw + -mdg) - π ⬝ᵥ (k-w ⨯₃ ξ) =
    ((mg-w ⨯₃ mw) ⨯₃ n - mw ⨯₃ r + π ⨯₃ w - dπ + μ • (a ⨯₃ n)) ⬝ᵥ ξ +
      n ⬝ᵥ (mdg - (w ⨯₃ mk + k ⨯₃ mw)) - r ⬝ᵥ mk - π ⬝ᵥ k := by
  simp [dotProduct,Fin.sum_univ_three,cross_apply,vecHead,vecTail]
  ring

/-- The first variation contributed by the time derivative of the adjoint itself. -/
def adjointRate (P : Plant) (R : Mat3) (n r w dw : V3) (v : Variation) :=
  (R *ᵥ r) ⬝ᵥ v.1.2 - (r-w ⨯₃ n) ⬝ᵥ (v.2.1 ⨯₃ (Mc P *ᵥ w) + Mc P *ᵥ v.2.2) -
    n ⬝ᵥ (v.2.1 ⨯₃ (Mc P *ᵥ dw)) -
    (hess P (r-w ⨯₃ n) *ᵥ w + hess P n *ᵥ dw + (Mc P)ᵀ *ᵥ (w ⨯₃ r)) ⬝ᵥ v.2.1

/-- Direct differentiation leaves precisely the Euler--Lagrange and signed thrust terms. -/
theorem adjoint_drift (P : Plant) (x : State) (u : Four) (n r : V3) (v : Variation)
    (hR : ProperRotation x.2.1) :
    adjointRate P x.2.1 n r x.2.2 (P.rhs x u).2.2 v +
      adjoint P x.2.1 n r x.2.2 (P.varDrift x u v) =
    (EL P n r x.2.2 (P.rhs x u).2.2 + P.thrust u • (P.axis ⨯₃ n)) ⬝ᵥ v.2.1 := by
  let w := x.2.2
  let ξ := v.2.1
  let k := v.2.2
  let dw := (P.rhs x u).2.2
  let M := Mc P
  let π := momentum P n r w
  let dπ := hess P (r-w ⨯₃ n) *ᵥ w + hess P n *ᵥ dw + Mᵀ *ᵥ (w ⨯₃ r)
  have ha : (P.varDrift x u v).2.2 = -dgyro P w k := by
    change P.inertia⁻¹ *ᵥ (-_ - _) = -(P.inertia⁻¹ *ᵥ (_ + _))
    rw [←mulVec_neg,neg_add_rev,sub_eq_add_neg]
  have hf : (x.2.1 *ᵥ n) ⬝ᵥ (P.varDrift x u v).1.2 =
      n ⬝ᵥ (ξ ⨯₃ (P.thrust u • P.axis + (M *ᵥ dw + M *ᵥ gyro P w))) := by
    change (_ *ᵥ n) ⬝ᵥ (P.mass⁻¹ • (_ *ᵥ (ξ ⨯₃ _))) = _
    rw [←mulVec_smul,M2.rotation_dot hR,←map_smul,force_per_mass,←torque_gyro,mulVec_add]
  have hπ : π ⬝ᵥ k = n ⬝ᵥ polar P w k - r ⬝ᵥ (M *ᵥ k) := by
    rw [dotProduct_comm π k]
    change k ⬝ᵥ (_ - _) = _
    rw [dotProduct_sub,hess_pair,polar_swap P k w,dotProduct_transpose_mulVec]
  have hh := body_work n r w ξ k (M *ᵥ w) (M *ᵥ k) (M *ᵥ dw) (M *ᵥ gyro P w) (M *ᵥ dgyro P w k)
    π dπ P.axis (P.thrust u)
  change adjointRate P _ n r w dw v + ((x.2.1 *ᵥ n) ⬝ᵥ (P.varDrift x u v).1.2 -
    (x.2.1 *ᵥ r) ⬝ᵥ v.1.2 - n ⬝ᵥ ((k-w ⨯₃ ξ) ⨯₃ (M *ᵥ w) + M *ᵥ (P.varDrift x u v).2.2) - π ⬝ᵥ (k-w ⨯₃ ξ)) = _
  rw [ha,mulVec_neg,hf]
  change ((x.2.1 *ᵥ r) ⬝ᵥ v.1.2 - _ - _ - _) + _ = _
  have pq : polar P w k = M *ᵥ dgyro P w k - (w ⨯₃ (M *ᵥ k) + k ⨯₃ (M *ᵥ w)) := polar_formula P w k
  rw [←pq,hπ] at hh
  change _ = ((M *ᵥ gyro P w - w ⨯₃ (M *ᵥ w)) ⨯₃ n - (M *ᵥ w) ⨯₃ r + π ⨯₃ w - dπ +
      P.thrust u • (P.axis ⨯₃ n)) ⬝ᵥ ξ
  rw [neg_dotProduct] at hh
  dsimp only [dπ,M,k,ξ] at hh ⊢
  linarith only [hh]

end RigidBodyFlatness.M5
