/- The Case I(a) coefficient bounds and Case I(b) column exclusion in an actual thrust-axis frame. -/
module
public import RigidBodyFlatness.M5NondegExtend
public import RigidBodyFlatness.M5NondegBlock
public import RigidBodyFlatness.M5NondegPlanar
import Mathlib.Tactic

@[expose] public section
noncomputable section
open Matrix
open scoped Matrix.Norms.Elementwise
namespace RigidBodyFlatness.M5

/-- The actual coupling in an oriented body frame whose third column is the original axis. -/
structure AxisFrame (P : Plant) where
  /-- Matrix carrying frame coordinates to the original body. -/
  E : Mat3
  /-- This substitution preserves scalar and oriented vector products. -/
  proper : ProperRotation E
  /-- The chosen third direction agrees with the original oriented thrust axis. -/
  axis : E *ᵥ M4.e3 = P.axis

/-- Any original horizontal unit vector supplies such an oriented frame. -/
def AxisFrame.of_normal (P : Plant) (n : V3) (hu : n ⬝ᵥ n=1) (hp : n ⬝ᵥ P.axis=0) : AxisFrame P where
  E := M4.fromNormal P.axis n
  proper := M4.fromNormal_proper _ _ (M2.axis_unit P) hu hp
  axis := by simp [M4.e3,(M4.fromNormal_col P.axis n).2.2]

namespace AxisFrame
variable {P : Plant} (F : AxisFrame P)

/-- Matrix representation of any physical linear tensor in the selected frame. -/
def mat (B : Mat3) : Mat3 := F.Eᵀ*B*F.E

/-- Moving between the actual body and an axis frame commutes with all matrix actions. -/
theorem act (A : Mat3) (w : V3) : A *ᵥ (F.E *ᵥ w) = F.E *ᵥ (F.mat A *ᵥ w) := by
  rw [mat,←mulVec_mulVec,←mulVec_mulVec,mulVec_mulVec _ F.E F.Eᵀ,
    show F.E*F.Eᵀ=1 from (M2.rotation_transpose F.proper).1,one_mulVec]

/-- Transposes of the physical tensors have their ordinary transposed coordinate matrices. -/
theorem mat_transpose (A : Mat3) : F.mat Aᵀ = (F.mat A)ᵀ := by simp [mat,transpose_mul,Matrix.mul_assoc]

/-- Actual Hessian matrix of the quadratic scalar in a given axis-frame direction. -/
def H (n : V3) : Mat3 := F.mat (hess P (F.E *ᵥ n))

/-- Scalar symmetry of the force Hessian is independent of the selected frame. -/
theorem H_sym (n : V3) : (F.H n)ᵀ=F.H n := by rw [H,←mat_transpose,hess_symm]

/-- Duplicating the velocity direction gives twice the actual scalar quadratic term. -/
theorem H_quad (n w : V3) : w ⬝ᵥ (F.H n *ᵥ w) = 2*((F.E *ᵥ n) ⬝ᵥ M4.Q P (F.E *ᵥ w)) := by
  have p : polar P (F.E *ᵥ w) (F.E *ᵥ w) = (2:ℝ) • M4.Q P (F.E *ᵥ w) := by
    rw [polar,←two_smul ℝ _,Q_smul];module
  rw [←M2.rotation_dot F.proper w,H,←F.act,hess_pair,p,dotProduct_smul,smul_eq_mul]

/-- The trace-adjusted tensor in the actual frame. -/
theorem L_action (w : V3) : L P (F.E *ᵥ w)=F.E *ᵥ
    (F.mat (Mc P) *ᵥ w+(F.mat (Mc P))ᵀ *ᵥ w-(F.mat (Mc P)).trace • w) := by
  rw [L,F.act,F.act,mat_transpose,show (F.mat (Mc P)).trace = (Mc P).trace from
    (congr_invariants F.E (Mc P) F.proper).1,mulVec_sub,mulVec_add,mulVec_smul]

/-- A change of body axes is injective on vectors. -/
theorem injective : Function.Injective F.E.mulVec := by
  intro u v e
  have h := congrArg (F.Eᵀ *ᵥ ·) e
  rwa [mulVec_mulVec,mulVec_mulVec,F.proper.1,one_mulVec,one_mulVec] at h

/-- All third-row entries vanish by the physical transverse allocation definition. -/
theorem bottom_zero (i : Fin 3) : F.mat (Mc P) 2 i=0 := by
  have eb : (F.mat (Mc P))ᵀ *ᵥ M4.e3=0 := by
    apply F.injective
    rw [←mat_transpose,←F.act,F.axis,Mc_transpose_axis,mulVec_zero]
  simpa [M4.e3,mulVec_single_one] using congrFun eb i

/-- A coordinate gyro readout with the original physical matrix and no prescribed coefficient bound. -/
theorem gyro_bound (hp : P.massMoment.PosSemidef) (v : V3) (G : Mat3) (s : Gᵀ=G)
    (hg : ∀ w : V3, w ⬝ᵥ (G *ᵥ w) = (F.E *ᵥ v) ⬝ᵥ (Mc P *ᵥ gyro P (F.E *ᵥ w))) :
    G.trace=0 ∧ 2*froSq G ≤ ((F.mat (Mc P))ᵀ *ᵥ v) ⬝ᵥ ((F.mat (Mc P))ᵀ *ᵥ v) := by
  let b := (Mc P)ᵀ *ᵥ (F.E *ᵥ v)
  have h := physical_quadratic_norm P hp b F.E G F.proper s (fun w => by
    rw [hg]; symm; rw [show b=(Mc P)ᵀ *ᵥ (F.E *ᵥ v) from rfl,dotProduct_comm (_ *ᵥ _),dotProduct_transpose_mulVec];rfl)
  simpa only [b,F.act (Mc P)ᵀ,mat_transpose,M2.rotation_dot F.proper] using h

/-- The rigid-body quadratic gives the original `Mf_E = Q+w×Mw` exactly in the chosen axis frame. -/
theorem gyro_read (v w : V3) : (F.E *ᵥ v) ⬝ᵥ (Mc P *ᵥ gyro P (F.E *ᵥ w)) =
    (F.E *ᵥ v) ⬝ᵥ M4.Q P (F.E *ᵥ w) + v ⬝ᵥ (w ⨯₃ (F.mat (Mc P) *ᵥ w)) := by
  have e : Mc P *ᵥ gyro P (F.E *ᵥ w) = M4.Q P (F.E *ᵥ w)+(F.E *ᵥ w) ⨯₃ (Mc P *ᵥ (F.E *ᵥ w)) := by
    exact (sub_add_cancel (Mc P *ᵥ gyro P (F.E *ᵥ w)) ((F.E *ᵥ w) ⨯₃ (Mc P *ᵥ (F.E *ᵥ w)))).symm
  rw [e,dotProduct_add,F.act (Mc P),←M4.rotation_cross F.proper,M2.rotation_dot F.proper]

include F
/-- The physical norm and the missed-multiplier identities force scalar symmetric horizontal part and zero axial column. -/
theorem isotropic_of_missed (hp : P.massMoment.PosSemidef) (μ : ℝ) (miss : ¬RegularInitial P μ)
    {n₀ : V3} (reg : detK P n₀≠0) (hor : n₀ ⬝ᵥ P.axis=0) : ∃ α β, Mc P=isotropic P.axis α β := by
  let M := F.mat (Mc P)
  let a := M 0 0; let b := M 0 1; let c := M 0 2
  let d := M 1 0; let e := M 1 1; let f := M 1 2
  have matE : F.mat (Mc P)=!![a,b,c;d,e,f;0,0,0] := by
    ext i j;fin_cases i <;> fin_cases j <;> first | rfl | exact F.bottom_zero _
  let p := a-e; let q := b+d
  let x : V3 := ![p,q,c]; let y : V3 := ![q,-p,f]
  have L₁ : L P (F.E *ᵥ M4.e1)=F.E *ᵥ x := by
    rw [F.L_action,matE];apply congrArg (F.E *ᵥ ·);ext i;fin_cases i <;>
      simp [M4.e1,Matrix.trace,Matrix.diag,Fin.sum_univ_three,x,p,q];ring
  have L₂ : L P (F.E *ᵥ M4.e2)=F.E *ᵥ y := by
    rw [F.L_action,matE];apply congrArg (F.E *ᵥ ·);ext i;fin_cases i <;>
      simp [M4.e2,Matrix.trace,Matrix.diag,Fin.sum_univ_three,y,p,q]
  have h1 : (F.E *ᵥ M4.e1) ⬝ᵥ P.axis=0 := by rw [←F.axis,M2.rotation_dot F.proper];simp [M4.e1,M4.e3]
  have h2 : (F.E *ᵥ M4.e2) ⬝ᵥ P.axis=0 := by rw [←F.axis,M2.rotation_dot F.proper];simp [M4.e2,M4.e3]
  have h3 : P.axis ⨯₃ (F.E *ᵥ M4.e1)=F.E *ᵥ M4.e2 := by
    rw [←F.axis,←M4.rotation_cross F.proper];apply congrArg (F.E *ᵥ ·);ext i;fin_cases i <;> simp [M4.e1,M4.e2,M4.e3,cross_apply]
  have h4 : P.axis ⨯₃ (F.E *ᵥ M4.e2)= -(F.E *ᵥ M4.e1) := by
    rw [←F.axis,←M4.rotation_cross F.proper,←mulVec_neg];apply congrArg (F.E *ᵥ ·);ext i;fin_cases i <;> simp [M4.e1,M4.e2,M4.e3,cross_apply]
  have U := horizontal_identities P μ miss reg hor h1
  have V := horizontal_identities P μ miss reg hor h2
  rw [h3,L₁,L₂,F.act (hess P _),F.act (hess P _),←M4.rotation_cross F.proper,←mulVec_neg,
    ←mulVec_zero F.E] at U
  have Ln (n : V3) : L P (-n) = -L P n := by simp [L,mulVec_neg,smul_neg];abel
  have hneg (n : V3) : hess P (-n)= -hess P n := (hessMap P).map_neg n
  rw [h4,Ln,L₁,L₂,hneg,neg_mulVec,F.act (hess P _),F.act (hess P _),
    map_neg,neg_neg,←M4.rotation_cross F.proper,←cross_anticomm x y,mulVec_neg,←mulVec_zero F.E] at V
  have ident : F.H M4.e1 *ᵥ x=0 ∧ F.H M4.e2 *ᵥ y=0 ∧ F.H M4.e1 *ᵥ y=x ⨯₃ y ∧ F.H M4.e2 *ᵥ x=-(x ⨯₃ y) :=
    ⟨F.injective U.1,F.injective V.1,F.injective (neg_injective V.2),F.injective U.2⟩
  let G := (1/2:ℝ) • (F.H M4.e2+Block.axisTerm a b c)
  let T := (1/2:ℝ) • (-F.H M4.e1+Block.axisTerm d e f)
  have asy (r s z : ℝ) : (Block.axisTerm r s z)ᵀ=Block.axisTerm r s z := by ext i j;fin_cases i <;> fin_cases j <;> rfl
  have gs : Gᵀ=G := by simp [G,transpose_smul,transpose_add,F.H_sym,asy]
  have ts : Tᵀ=T := by simp [T,transpose_smul,transpose_add,transpose_neg,F.H_sym,asy]
  have gbound := F.gyro_bound hp M4.e2 G gs (fun w => by
    rw [F.gyro_read,matE];have hh := F.H_quad M4.e2 w
    simp only [G,smul_mulVec,add_mulVec,dotProduct_smul,dotProduct_add,smul_eq_mul]
    simp [M4.e2,Block.axisTerm,cross_apply,mulVec,dotProduct,Fin.sum_univ_three] at hh ⊢
    linear_combination hh/2)
  have tbound := F.gyro_bound hp (-M4.e1) T ts (fun w => by
    rw [F.gyro_read,matE,mulVec_neg,neg_dotProduct,neg_dotProduct];have hh := F.H_quad M4.e1 w
    simp only [T,smul_mulVec,add_mulVec,neg_mulVec,dotProduct_smul,dotProduct_add,dotProduct_neg,smul_eq_mul]
    simp [M4.e1,Block.axisTerm,cross_apply,mulVec,dotProduct,Fin.sum_univ_three] at hh ⊢
    linear_combination -hh/2)
  simp [matE,M4.e1,M4.e2,mulVec,dotProduct,Fin.sum_univ_three] at gbound tbound
  obtain ⟨ae,bd⟩ := Block.traceless_zero a b c d e f _ _ (F.H_sym _) (F.H_sym _) ident
    (by simpa only [pow_two] using gbound) (by simpa only [pow_two] using tbound)
  have hperp (n : V3) (hn : n ⬝ᵥ P.axis=0) : (P.axis ⨯₃ n) ⬝ᵥ L P n = 0 := by
    let w := F.Eᵀ *ᵥ n
    have nw : n=F.E *ᵥ w := by rw [show w=F.Eᵀ *ᵥ n from rfl,mulVec_mulVec,show F.E*F.Eᵀ=1 from (M2.rotation_transpose F.proper).1,one_mulVec]
    have wz : w 2=0 := by rw [nw,←F.axis,M2.rotation_dot F.proper] at hn;simpa [M4.e3] using hn
    rw [nw,←F.axis,←M4.rotation_cross F.proper,F.L_action,M2.rotation_dot F.proper,matE,ae,bd]
    simp [M4.e3,wz,cross_apply,vecHead,vecTail,mulVec,dotProduct,Matrix.trace,Matrix.diag,Fin.sum_univ_three];ring
  have mx := L_zero_of_perp P μ miss reg hor hperp h1
  have my := L_zero_of_perp P μ miss reg hor hperp h2
  rw [L₁,←mulVec_zero F.E] at mx
  rw [L₂,←mulVec_zero F.E] at my
  have cz : c=0 := congrFun (F.injective mx) 2
  have fz : f=0 := congrFun (F.injective my) 2
  refine ⟨a,d,?_⟩
  apply Matrix.ext_of_mulVec_single
  intro i
  let w := F.Eᵀ *ᵥ (Pi.single i 1 : V3)
  have nw : Pi.single i 1 = F.E *ᵥ w := by rw [show w=F.Eᵀ *ᵥ (Pi.single i 1) from rfl,mulVec_mulVec,show F.E*F.Eᵀ=1 from (M2.rotation_transpose F.proper).1,one_mulVec]
  rw [nw,F.act (Mc P),isotropic,projection,add_mulVec,smul_mulVec,smul_mulVec,sub_mulVec,one_mulVec,vecMulVec_mulVec,
    M4.hat_action,←F.axis,M2.rotation_dot F.proper,←M4.rotation_cross F.proper]
  simp only [op_smul_eq_smul,←mulVec_smul,←mulVec_sub,←mulVec_add]
  apply congrArg (F.E *ᵥ ·)
  rw [matE,←ae,bd,cz,fz]
  ext k;fin_cases k <;> simp [M4.e3,cross_apply,mulVec,dotProduct,Fin.sum_univ_three];ring

end AxisFrame
end RigidBodyFlatness.M5
