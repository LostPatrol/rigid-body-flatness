/- Euler's harmonicity and the original projected force in an oriented horizontal body frame. -/
module
public import RigidBodyFlatness.M5DegC
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace RigidBodyFlatness.M5.Degenerate
open Matrix
open scoped Matrix.Norms.Elementwise

namespace Plane
variable {P : Plant} (F : Plane P)

/-- The physical oriented frame resolves vectors without any assumption on their third coordinate. -/
theorem resolve (v : V3) : v = (F.i ⬝ᵥ v) • F.i + (F.j ⬝ᵥ v) • F.j +
    (P.axis ⬝ᵥ v) • P.axis := plane_components _ _ _ (M2.axis_unit P) F.unit F.horizontal

/-- Orthogonality of the two horizontal coordinates. -/
theorem ij_zero : F.i ⬝ᵥ F.j=0 := dot_cross_self _ _

/-- The second horizontal coordinate is perpendicular to the original axis. -/
theorem ja_zero : F.j ⬝ᵥ P.axis=0 := (dotProduct_comm _ _).trans (dot_self_cross _ _)

/-- Orientation identifies the cross product of the two horizontal axes with the thrust axis. -/
theorem ij_cross : F.i ⨯₃ F.j = P.axis := by
  simp [Plane.j,cross_cross_eq_smul_sub_smul',F.unit,(dotProduct_comm P.axis F.i).trans F.horizontal]

/-- The next cyclic pair recovers the first axis. -/
theorem ja_cross : F.j ⨯₃ P.axis = F.i := by
  simp [Plane.j,cross_cross_eq_smul_sub_smul,F.horizontal,M2.axis_unit]

/-- All real symmetric inertia pairings are symmetric in these physical coordinates. -/
theorem inertia_pair (P : Plant) (u v : V3) : u ⬝ᵥ (P.inertia *ᵥ v) = v ⬝ᵥ (P.inertia *ᵥ u) := by
  rw [← P.inertia_pos.isHermitian.isSymm.eq, dotProduct_transpose_mulVec]
  rw [P.inertia_pos.isHermitian.isSymm.eq]

/-- In any oriented orthonormal basis the three diagonal values of Euler's drift sum to zero. -/
theorem gyro_harmonic : gyro P F.i + gyro P F.j + gyro P P.axis = 0 := by
  have qi := congrArg (F.i ⨯₃ ·) (F.resolve (P.inertia *ᵥ F.i))
  have qj := congrArg (F.j ⨯₃ ·) (F.resolve (P.inertia *ᵥ F.j))
  have qa := congrArg (P.axis ⨯₃ ·) (F.resolve (P.inertia *ᵥ P.axis))
  have ij := F.ij_cross
  have ja := F.ja_cross
  have ia : F.i ⨯₃ P.axis = -F.j := (cross_anticomm _ _).symm
  have ji : F.j ⨯₃ F.i = -P.axis := (cross_anticomm _ _).symm.trans (congrArg Neg.neg ij)
  have aj : P.axis ⨯₃ F.j = -F.i := (cross_anticomm _ _).symm.trans (congrArg Neg.neg ja)
  simp only [map_add,map_smul,cross_self,smul_zero,zero_add,add_zero,ij,ja,ia,ji,aj,
    show P.axis ⨯₃ F.i = F.j from rfl,smul_neg] at qi qj qa
  have eqn' : F.i ⨯₃ (P.inertia *ᵥ F.i) + F.j ⨯₃ (P.inertia *ᵥ F.j) +
      P.axis ⨯₃ (P.inertia *ᵥ P.axis) = 0 := by
    rw [qi,qj,qa,inertia_pair P F.j F.i,inertia_pair P P.axis F.i,inertia_pair P P.axis F.j]
    abel
  rw [gyro,gyro,gyro,←mulVec_add,←mulVec_add,eqn',mulVec_zero]

/-- Cross products of horizontal body vectors have no horizontal projection. -/
theorem horizontal_cross {u v : V3} (hu : u ⬝ᵥ P.axis=0) (hv : v ⬝ᵥ P.axis=0) :
    F.i ⬝ᵥ (u ⨯₃ v)=0 ∧ F.j ⬝ᵥ (u ⨯₃ v)=0 := by
  have eqn : u ⨯₃ v = ((F.i ⬝ᵥ u)*(F.j ⬝ᵥ v)-(F.j ⬝ᵥ u)*(F.i ⬝ᵥ v)) • P.axis := by
    conv_lhs => rw [F.expand u hu,F.expand v hv]
    simp only [dir,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,cross_self,
      F.ij_cross,(cross_anticomm F.i F.j).symm.trans (congrArg Neg.neg F.ij_cross),smul_neg,smul_zero,
      zero_add,add_zero,smul_smul,sub_smul]
    module
  rw [eqn,dotProduct_smul,dotProduct_smul,F.horizontal,F.ja_zero]; simp

/-- On horizontal inputs the projected force equals the allocated physical Euler drift. -/
theorem projected_gyro (v : V3) (hv : v ⬝ᵥ P.axis=0) :
    F.i ⬝ᵥ M4.Q P v = F.i ⬝ᵥ (Mc P *ᵥ gyro P v) ∧
    F.j ⬝ᵥ M4.Q P v = F.j ⬝ᵥ (Mc P *ᵥ gyro P v) := by
  have g := F.horizontal_cross hv ((dotProduct_comm _ _).trans (axis_Mc P v))
  rw [show M4.Q P v= Mc P *ᵥ gyro P v - v ⨯₃ (Mc P *ᵥ v) from rfl]
  simp [dotProduct_sub,g.1,g.2]

end Plane
end RigidBodyFlatness.M5.Degenerate
