/- Signed-side and two-sided rest regularity for the two planar reconstruction equations. -/
module
public import RigidBodyFlatness.M4PlanarCoordinates
import Mathlib.Tactic

@[expose] public section
noncomputable section
open Matrix
open scoped Matrix.Norms.Elementwise
namespace RigidBodyFlatness.M4
variable {P : Plant}

/-- The angular Jacobian with respect to the ordinary oriented spin angle. -/
def angularJac (F : PlanarFrame P) (β μ : ℝ) (v : V3) : ℝ :=
  -μ + β*((v 1)^2+(1-F.δ)*(v 0)^2+4*F.ε*v 0*v 2+F.δ*(v 2)^2)

/-- The physical determinant inequality gives a positive semidefinite angular quadratic form. -/
theorem PlanarFrame.angular_quad_nonneg (F : PlanarFrame P)
    (hi : 2*F.jxz^2 ≤ F.jz*(F.jx-F.jz)) (x z : ℝ) :
    0 ≤ (1-F.δ)*x^2 + 4*F.ε*x*z + F.δ*z^2 := by
  have hd : 0 ≤ (1-F.δ)*F.δ-4*F.ε^2 := by
    have e : (1-F.δ)*F.δ-4*F.ε^2 =
        (2*(F.jz*(F.jx-F.jz)-2*F.jxz^2))/(F.jx+F.jz)^2 := by
      unfold PlanarFrame.δ PlanarFrame.ε
      field_simp [F.sum_pos.ne']; ring
    rw [e]; positivity
  apply nonneg_of_mul_nonneg_right (a := F.δ) _ F.δ_pos
  nlinarith only [sq_nonneg (F.δ*z+2*F.ε*x),mul_nonneg hd (sq_nonneg x)]

/-- On the guaranteed thrust side, the force and the spin derivative are both nonzero at every rate. -/
theorem PlanarFrame.side_regular (F : PlanarFrame P)
    (hi : 2*F.jxz^2 ≤ F.jz*(F.jx-F.jz)) {β μ : ℝ} (hside : β*μ<0) (v : V3) :
    bodyForce F β μ v 2 ≠ 0 ∧ angularJac F β μ v ≠ 0 := by
  have sw : 0 ≤ (v 0)^2+(v 1)^2 := by positivity
  have aw : 0 ≤ (v 1)^2+(1-F.δ)*(v 0)^2+4*F.ε*v 0*v 2+F.δ*(v 2)^2 := by
    linarith only [sq_nonneg (v 1),F.angular_quad_nonneg hi (v 0) (v 2)]
  change μ-β*((v 0)^2+(v 1)^2) ≠ 0 ∧ -μ+β*_ ≠ 0
  rcases mul_neg_iff.mp hside with ⟨bp,mn⟩|⟨bn,mp⟩
  · exact ⟨(sub_neg_of_lt (lt_of_lt_of_le mn (mul_nonneg bp.le sw))).ne,
      (add_pos_of_pos_of_nonneg (neg_pos.mpr mn) (mul_nonneg bp.le aw)).ne'⟩
  · exact ⟨(sub_pos.mpr (lt_of_le_of_lt (mul_nonpos_of_nonpos_of_nonneg bn.le sw) mp)).ne',
      (add_neg_of_neg_of_nonpos (neg_neg_of_pos mp) (mul_nonpos_of_nonpos_of_nonneg bn.le aw)).ne⟩

/-- At rest the regularity tests equal the thrust and its negative, with either thrust sign. -/
theorem PlanarFrame.rest_regular (F : PlanarFrame P) (β : ℝ) {μ : ℝ} (hμ : μ ≠ 0) :
    bodyForce F β μ 0 2 ≠ 0 ∧ angularJac F β μ 0 ≠ 0 := by
  simpa [bodyForce,angularJac] using hμ

/-- With the adapted normal, the first implicit constraint has an explicit independent constant row. -/
theorem first_regular (S : Mat3) (hS : ProperRotation S) (f : V3)
    (h1 : f 1 = 0) (hne : f ≠ 0) :
    let n := S *ᵥ e2
    let Fq := S *ᵥ f
    n ⬝ᵥ n = 1 ∧ n ⬝ᵥ Fq = 0 ∧
      (Fq ⨯₃ n) ⬝ᵥ (Fq ⨯₃ n) ≠ 0 := by
  dsimp only
  have hn : (S *ᵥ e2) ⬝ᵥ (S *ᵥ e2)=1 := by rw [M2.rotation_dot hS]; simp [e2]
  have hp : (S *ᵥ e2) ⬝ᵥ (S *ᵥ f)=0 := by rw [M2.rotation_dot hS]; simp [e2,h1]
  refine ⟨hn,hp,?_⟩
  rw [cross_dot_cross,hn,hp,mul_one,mul_zero,sub_zero,M2.rotation_dot hS]
  exact (dotProduct_self_eq_zero.mp · |> hne)

end RigidBodyFlatness.M4
