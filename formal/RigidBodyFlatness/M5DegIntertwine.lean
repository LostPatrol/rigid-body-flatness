/- The genuine zero-mixed case intertwines the principal Euler derivative with the physical quarter-turn. -/
module
public import RigidBodyFlatness.M5DegInertia
public import RigidBodyFlatness.M5DegCircle
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace RigidBodyFlatness.M5.Degenerate
open Matrix
open scoped Matrix.Norms.Elementwise

/-- The angular Euler quadratic and its matrix-constrained velocity derivative. -/
theorem axial_action (k a v : V3) : axialMatrix k a *ᵥ v = eulerValue k (a+v)-eulerValue k a-
    eulerValue k v-(a ⬝ᵥ v) • eulerValue k a := by
  rw [axialMatrix,sub_mulVec,vecMulVec_mulVec]
  funext i; fin_cases i <;>
    simp [eulerMatrix,eulerValue,dotProduct,Fin.sum_univ_three] <;> ring

/-- Principal coordinates of the actual Euler vector and the body thrust axis. -/
theorem principal_gyro {P : Plant} (F : PrincipalFrame P) (v : V3) :
    gyro P (F.E *ᵥ v)=F.E *ᵥ eulerValue F.k v := by
  rw [gyro,F.euler]
  apply congrArg F.E.mulVec; funext i; fin_cases i <;> simp [eulerValue]

/-- The projection of `w×z` to the thrust-orthogonal plane when `z` already lies in that plane. -/
theorem projected_cross {a w z : V3} (hu : a ⬝ᵥ a=1) (hz : a ⬝ᵥ z=0) :
    w ⨯₃ z - (a ⬝ᵥ (w ⨯₃ z)) • a = (a ⬝ᵥ w) • (a ⨯₃ z) := by
  have e := cross_cross_eq_smul_sub_smul' a a (w ⨯₃ z)
  rw [cross_cross_eq_smul_sub_smul' a w z,hz,zero_smul,zero_sub,map_neg,map_smul,hu,one_smul] at e
  rw [dotProduct_comm w a] at e
  linear_combination (norm := abel) e

/-- Horizontal vector equality is detected by arbitrary horizontal covectors. -/
theorem eq_of_horizontal {a u v : V3} (hu : a ⬝ᵥ u=0) (hv : a ⬝ᵥ v=0)
    (h : ∀ n : V3, n ⬝ᵥ a=0 → n ⬝ᵥ u=n ⬝ᵥ v) : u=v := by
  have hh := h (u-v) (by rw [dotProduct_comm,dotProduct_sub,hu,hv,sub_self])
  exact sub_eq_zero.mp (dotProduct_self_eq_zero.mp (by rw [dotProduct_sub,hh,sub_self]))

/-- The polarized physical action in a horizontal normal gives the projected gyro derivative. -/
theorem gyro_intertwines (P : Plant) (d0 : M4.Q P P.axis=0)
    (hm : ∀ n : V3, n ⬝ᵥ P.axis=0 → hess P n *ᵥ P.axis=0) (w : V3) :
    Mc P *ᵥ (gyro P (P.axis+w)-gyro P P.axis-gyro P w-(P.axis ⬝ᵥ w) • gyro P P.axis) =
      P.axis ⨯₃ (Mc P *ᵥ w) := by
  have eQ : Mc P *ᵥ gyro P P.axis = P.axis ⨯₃ (Mc P *ᵥ P.axis) := sub_eq_zero.mp d0
  apply eq_of_horizontal (axis_Mc _ _) (dot_self_cross P.axis (Mc P *ᵥ w))
  intro n hn
  have hA : n ⬝ᵥ polar P P.axis w = 0 := by rw [polar_swap P P.axis w,← hess_pair P n w P.axis,hm n hn,dotProduct_zero]
  have hQ : polar P P.axis w = Mc P *ᵥ (gyro P (P.axis+w)-gyro P P.axis-gyro P w) -
      (P.axis ⨯₃ (Mc P *ᵥ w) + w ⨯₃ (Mc P *ᵥ P.axis)) := by
    simp only [polar,M4.Q,Mc,gyro,mulVec_sub,mulVec_add,map_add,LinearMap.add_apply]; abel
  have hc := congrArg (n ⬝ᵥ ·) (projected_cross (w:=w) (M2.axis_unit P) (axis_Mc P P.axis))
  simp only [dotProduct_sub,dotProduct_smul,smul_eq_mul,hn,mul_zero,sub_zero] at hc
  rw [hQ,dotProduct_sub,dotProduct_add,hc] at hA
  rw [mulVec_sub,mulVec_smul,eQ,dotProduct_sub,dotProduct_smul,smul_eq_mul]; linarith

/-- The actual zero-mixed intertwining identity forces the axial Euler matrix in principal
coordinates to attain the physical upper bound, even on the semidefinite boundary. -/
theorem axial_equality {P : Plant} (F : PrincipalFrame P) (hnM : Mc P≠0) (d0 : M4.Q P P.axis=0)
    (hm : ∀ n : V3, n ⬝ᵥ P.axis=0 → hess P n *ᵥ P.axis=0) :
    secondMinor (axialMatrix F.k (F.Eᵀ *ᵥ P.axis))=1 := by
  let a := F.Eᵀ *ᵥ P.axis
  let M := Mc P * F.E
  have rot := (show F.E*F.Eᵀ=1 from (M2.rotation_transpose F.proper).1)
  have liftA : F.E *ᵥ a=P.axis := by rw [show a=F.Eᵀ *ᵥ P.axis from rfl,mulVec_mulVec,rot,one_mulVec]
  have nz : M≠0 := by
    intro z; have e := congrArg (· * F.Eᵀ) z
    exact hnM (by simpa [M,Matrix.mul_assoc,rot] using e)
  apply second_of_intertwine _ M P.axis (M2.axis_unit P) nz
  · intro v; rw [show M *ᵥ v=Mc P *ᵥ (F.E *ᵥ v) from (mulVec_mulVec ..).symm,axis_Mc]
  · intro v
    have e := gyro_intertwines P d0 hm (F.E *ᵥ v)
    have inn : P.axis ⬝ᵥ (F.E *ᵥ v)=a ⬝ᵥ v := by rw [←liftA,M2.rotation_dot F.proper]
    rw [←liftA,← mulVec_add,principal_gyro,principal_gyro,principal_gyro] at e
    rw [liftA,inn] at e
    change _ *ᵥ _=P.axis ⨯₃ ((Mc P * F.E) *ᵥ v)
    rw [←mulVec_mulVec,←mulVec_mulVec,axial_action]
    simp only [mulVec_sub,mulVec_smul] at e ⊢
    exact e

/-- Equality of the two complementary cyclic Euler coefficients identifies the largest inertia,
including repeated smaller principal moments. -/
theorem boundary_inertias {P : Plant} (F : PrincipalFrame P) (i : Fin 3)
    (h : F.k (i+1)*F.k (i+2) = -1) : F.J i=F.J (i+1)+F.J (i+2) ∧
    F.k (i+1)=1 ∧ F.k (i+2) = -1 := by
  dsimp only [PrincipalFrame.k] at h ⊢
  have h0 := F.pos 0; have h1 := F.pos 1; have h2 := F.pos 2
  fin_cases i <;> norm_num at h ⊢
  all_goals field_simp [ne_of_gt (F.pos _)] at h ⊢
  all_goals constructor
  all_goals first | nlinarith [mul_pos h0 h1,mul_pos h1 h2,mul_pos h2 h0] | constructor <;> nlinarith

end RigidBodyFlatness.M5.Degenerate
