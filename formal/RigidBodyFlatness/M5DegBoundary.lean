/- Physical Euler drift at the principal-inertia boundary of the zero-mixed degenerate case. -/
module
public import RigidBodyFlatness.M5DegIntertwine
public import RigidBodyFlatness.M5DegC
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace RigidBodyFlatness.M5.Degenerate
open Matrix
open scoped Matrix.Norms.Elementwise

/-- Euler's quadratic in each of the three possible physical maximum-inertia principal axes. -/
private theorem axial_forms (k a v : V3) (i : Fin 3) (hi : (a i)^2=1)
    (h1 : a (i+1)=0) (h2 : a (i+2)=0) (k1 : k (i+1)=1) (k2 : k (i+2) = -1) :
    eulerValue k a = 0 ∧ eulerValue k (a+v)-eulerValue k a-eulerValue k v = -(a ⨯₃ v) ∧
    ∃ z : ℝ, eulerValue k v = -(a ⬝ᵥ v) • (a ⨯₃ v) + z • a := by
  have sg := mul_self_eq_one_iff.mp (show a i*a i=1 by nlinarith)
  rcases sg with e|e <;> refine ⟨?_,?_,a i*k i*v (i+1)*v (i+2),?_⟩
  all_goals funext j; fin_cases i <;> fin_cases j <;> norm_num at h1 h2 k1 k2 e ⊢ <;>
    simp [eulerValue,h1,h2,k1,k2,e,cross_apply,dotProduct,Fin.sum_univ_three] <;> ring

/-- The physical principal-moment equality gives the actual axial-zero Euler value, its
quarter-turn derivative, and the Euler quadratic modulo the original thrust axis. -/
theorem boundary_gyro (P : Plant) (hp : P.massMoment.PosSemidef) (hM : Mc P≠0)
    (hz : M4.Q P P.axis=0) (hm : ∀ n : V3, n ⬝ᵥ P.axis=0 → hess P n *ᵥ P.axis=0) :
    gyro P P.axis=0 ∧ ∀ w : V3, gyro P (P.axis+w)-gyro P P.axis-gyro P w = -(P.axis ⨯₃ w) ∧
       ∃ r : ℝ, gyro P w = -(P.axis ⬝ᵥ w) • (P.axis ⨯₃ w) + r • P.axis := by
  obtain ⟨F⟩ := principal_frame P
  let a := F.Eᵀ *ᵥ P.axis
  have back (w : V3) : F.E *ᵥ (F.Eᵀ *ᵥ w)=w := by
    rw [mulVec_mulVec,show F.E*F.Eᵀ=1 from (M2.rotation_transpose F.proper).1,one_mulVec]
  have la : F.E *ᵥ a=P.axis := back _
  have au : a ⬝ᵥ a=1 := by rw [←M2.rotation_dot F.proper,la,M2.axis_unit]
  obtain ⟨i,ui,a1,a2,b⟩ := equality_axis F.k a (F.abs_k_le hp) au (axial_equality F hM hz hm)
  obtain ⟨_,k1,k2⟩ := boundary_inertias F i b
  have forms (v : V3) := axial_forms F.k a v i ui a1 a2 k1 k2
  refine ⟨?_,fun w => ?_⟩
  · rw [←la,principal_gyro,(forms 0).1,mulVec_zero]
  · let v := F.Eᵀ *ᵥ w
    have lv : F.E *ᵥ v=w := back _
    obtain ⟨_,du,r,qu⟩ := forms v
    have ed := congrArg F.E.mulVec du
    have eq := congrArg F.E.mulVec qu
    simp only [mulVec_sub,mulVec_add,mulVec_neg,mulVec_smul,←principal_gyro,M4.rotation_cross F.proper,
      ←M2.rotation_dot F.proper a v,la,lv] at ed eq
    exact ⟨ed,⟨r,eq⟩⟩

/-- At a zero-mixed physical boundary the transverse coupling anticommutes with the quarter-turn
and annihilates the thrust axis. The restricted action has zero square on every horizontal normal. -/
theorem boundary_action (P : Plant) (hp : P.massMoment.PosSemidef) (hM : Mc P≠0) (hz : M4.Q P P.axis=0)
    (hm : ∀ n : V3, n ⬝ᵥ P.axis=0 → hess P n *ᵥ P.axis=0) :
    Mc P *ᵥ P.axis=0 ∧ (∀ v : V3, Mc P *ᵥ (P.axis ⨯₃ v) = -(P.axis ⨯₃ (Mc P *ᵥ v))) ∧ SquareAt P 0 := by
  obtain ⟨g₀,gu⟩ := boundary_gyro P hp hM hz hm
  have eQ : Mc P *ᵥ gyro P P.axis = P.axis ⨯₃ (Mc P *ᵥ P.axis) := sub_eq_zero.mp hz
  rw [g₀,mulVec_zero] at eQ
  have ma : Mc P *ᵥ P.axis=0 := by
    have ee := congrArg (crossProduct P.axis) eQ.symm
    simpa [cross_cross_eq_smul_sub_smul',axis_Mc,M2.axis_unit] using ee
  refine ⟨ma,fun v => ?_,fun n hn x z => ?_⟩
  · have e := gyro_intertwines P hz hm v
    rw [(gu v).1,g₀,smul_zero,sub_zero,mulVec_neg] at e
    rw [←e,neg_neg]
  · obtain ⟨r,eg⟩ := (gu n).2
    rw [dotProduct_comm P.axis n,hn,neg_zero,zero_smul,zero_add] at eg
    have qn : n ⬝ᵥ M4.Q P n=0 := by
      change n ⬝ᵥ (Mc P *ᵥ gyro P n - n ⨯₃ (Mc P *ᵥ n))=0
      rw [eg,mulVec_smul,ma,smul_zero,dotProduct_sub,dotProduct_zero,dot_self_cross,sub_self]
    have b : n ⬝ᵥ polar P n P.axis=0 := by rw [←hess_pair,hm n hn,dotProduct_zero]
    simp only [Q_add_smul,dotProduct_add,dotProduct_smul,hz,dotProduct_zero,qn,b,smul_zero,zero_add,zero_mul]

/-- A nonzero transverse map anticommuting with the quarter-turn has a positive signed
transverse force in some physical horizontal direction. -/
theorem positive_turn (P : Plant) (F : Plane P) (hM : Mc P≠0) (ma : Mc P *ᵥ P.axis=0)
    (anti : ∀ v : V3, Mc P *ᵥ (P.axis ⨯₃ v) = -(P.axis ⨯₃ (Mc P *ᵥ v))) :
    ∃ n : V3, n ⬝ᵥ P.axis=0 ∧ 0 < (P.axis ⨯₃ n) ⬝ᵥ (Mc P *ᵥ n) := by
  let α := F.i ⬝ᵥ (Mc P *ᵥ F.i)
  let β := F.j ⬝ᵥ (Mc P *ᵥ F.i)
  have mi : Mc P *ᵥ F.i=F.dir α β := F.expand _ ((dotProduct_comm _ _).trans (axis_Mc P _))
  have mj : Mc P *ᵥ F.j= -F.dir (-β) α := by rw [Plane.j,anti,mi,F.turn_dir]
  have ij : F.i ⬝ᵥ F.j=0 := dot_cross_self _ _
  have ji : F.j ⬝ᵥ F.i=0 := (dotProduct_comm _ _).trans ij
  have val (x y : ℝ) : (P.axis ⨯₃ F.dir x y) ⬝ᵥ (Mc P *ᵥ F.dir x y) =
      β*(x^2-y^2)-2*α*x*y := by
    rw [F.turn_dir]; change F.dir (-y) x ⬝ᵥ (Mc P *ᵥ (x • F.i+y • F.j))=_
    rw [mulVec_add,mulVec_smul,mulVec_smul,mi,mj]
    simp only [Plane.dir,add_dotProduct,dotProduct_add,smul_dotProduct,dotProduct_smul,dotProduct_neg,
      smul_eq_mul,F.unit,F.j_unit,ij,ji]; ring
  by_contra! non
  have no (x y : ℝ) : β*(x^2-y^2)-2*α*x*y ≤ 0 := val x y ▸ non _ (F.dir_horizontal x y)
  have b0 := no 1 0; have b1 := no 0 1; have a0 := no 1 1; have a1 := no 1 (-1)
  norm_num at b0 b1 a0 a1
  have hb : β=0 := by linarith
  have ha : α=0 := by linarith
  simp [ha,hb,Plane.dir] at mi mj
  have mv (v : V3) : Mc P *ᵥ v=0 := by
    conv_lhs => arg 2; rw [plane_components P.axis F.i v (M2.axis_unit P) F.unit F.horizontal]
    change Mc P *ᵥ ((_ • F.i+_ • F.j)+_ • P.axis)=0; simp [mulVec_add,mulVec_smul,mi,mj,ma]
  exact hM (by ext i j; simpa using congrFun (mv (Pi.single j 1)) i)

end RigidBodyFlatness.M5.Degenerate
