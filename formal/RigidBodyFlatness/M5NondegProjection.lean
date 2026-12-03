/- Reduction of the regular isotropic Case I(b) to the physical inertia kernel equation. -/
module
public import RigidBodyFlatness.M5NondegPlanar
public import RigidBodyFlatness.M5NondegMultiplier
import Mathlib.Tactic

@[expose] public section
noncomputable section
open Matrix
open scoped Matrix.Norms.Elementwise
namespace RigidBodyFlatness.M5

/-- Vector form of the physical orthogonal projection onto the thrust-axis complement. -/
theorem proj_apply (a v : V3) : projection a *ᵥ v = v-(a ⬝ᵥ v) • a := by
  simp [projection,sub_mulVec,vecMulVec_mulVec,op_smul_eq_smul]

/-- A cross with the thrust axis is already horizontal and depends only on the horizontal argument. -/
theorem proj_cross (a v : V3) : projection a *ᵥ (a ⨯₃ v) = a ⨯₃ v ∧ a ⨯₃ (projection a *ᵥ v)=a ⨯₃ v := by
  constructor <;> simp [proj_apply,map_sub,map_smul]

/-- Tangential projection of a general velocity cross product. -/
theorem proj_mixed (a u v : V3) (ha : a ⬝ᵥ a=1) : projection a *ᵥ (u ⨯₃ v) =
    (a ⬝ᵥ u) • (a ⨯₃ v)-(a ⬝ᵥ v) • (a ⨯₃ u) := by
  have d (x : V3) : -(a ⨯₃ (a ⨯₃ x)) = projection a *ᵥ x := by
    rw [cross_cross_eq_smul_sub_smul',ha,one_smul,proj_apply];abel
  rw [←d,cross_cross_eq_smul_sub_smul' a u v,map_sub,map_smul,map_smul,dotProduct_comm u a];abel

/-- The original scalar-plus-skew block maps into the horizontal plane and commutes with its quarter turn. -/
theorem iso_apply (a v : V3) (α β : ℝ) : isotropic a α β *ᵥ v = α • (projection a *ᵥ v)+β • (a ⨯₃ v) := by
  rw [isotropic,add_mulVec,smul_mulVec,smul_mulVec,M4.hat_action]

/-- A nonzero scalar-plus-skew block has exactly the axis as its kernel. -/
theorem iso_kernel {a v : V3} {α β : ℝ} (ha : a ⬝ᵥ a=1) (hab : α≠0 ∨ β≠0)
    (hv : isotropic a α β *ᵥ v=0) : projection a *ᵥ v=0 := by
  rw [iso_apply] at hv
  have perp : a ⬝ᵥ (projection a *ᵥ v)=0 := by rw [proj_apply,dotProduct_sub,dotProduct_smul,ha,smul_eq_mul,mul_one,sub_self]
  have vc : a ⨯₃ (a ⨯₃ v)= -(projection a *ᵥ v) := by rw [cross_cross_eq_smul_sub_smul',ha,one_smul,proj_apply];abel
  have e := congrArg (a ⨯₃ ·) hv
  simp only [map_add,map_smul,(proj_cross a v).2,vc,map_zero,smul_neg] at e
  have eq : (α^2+β^2) • (projection a *ᵥ v)=0 := by linear_combination (norm := module) (α • hv) - (β • e)
  have hn : α^2+β^2≠0 := by rcases hab with h|h <;> positivity
  exact (smul_eq_zero.mp eq).resolve_left hn

/-- The trace-adjusted tensor vanishes on horizontal directions for an isotropic transverse block. -/
theorem L_iso {P : Plant} {α β : ℝ} (h : Mc P=isotropic P.axis α β) {v : V3} (hv : P.axis ⬝ᵥ v=0) : L P v=0 := by
  have hatT : (hat P.axis)ᵀ= -hat P.axis := by ext i j;fin_cases i <;> fin_cases j <;> simp [hat]
  have hatTr : (hat P.axis).trace=0 := by simp [Matrix.trace,Matrix.diag,hat,Fin.sum_univ_three]
  have pT : (projection P.axis)ᵀ=projection P.axis := by simp [projection,transpose_sub,transpose_vecMulVec]
  have pt : (projection P.axis).trace=2 := by simp [projection,trace_sub,trace_vecMulVec,M2.axis_unit];norm_num
  rw [L,h,isotropic,transpose_add,transpose_smul,transpose_smul,pT,hatT,trace_add,trace_smul,trace_smul,pt,hatTr]
  simp only [add_mulVec,smul_mulVec,neg_mulVec,proj_apply,hv,zero_smul,sub_zero,smul_neg,smul_eq_mul,mul_zero,add_zero];module

/-- Polarized Euler acceleration in terms of the physical mass second moment, without a spectral assumption. -/
theorem gyro_linear (P : Plant) (ν x : V3) :
    P.inertia⁻¹ *ᵥ (ν ⨯₃ (P.inertia *ᵥ x)+x ⨯₃ (P.inertia *ᵥ ν)) =
      ν ⨯₃ x-(2:ℝ) • (P.inertia⁻¹ *ᵥ (ν ⨯₃ (P.massMoment *ᵥ x))) := by
  let J := P.inertia
  have js : Jᵀ=J := P.inertia_pos.isHermitian.isSymm.eq
  have mx := matrix_cross_identity J ν x
  rw [js] at mx
  have relation : ν ⨯₃ (J *ᵥ x)+x ⨯₃ (J *ᵥ ν)= J *ᵥ (ν ⨯₃ x)-(2:ℝ) • (ν ⨯₃ (P.massMoment *ᵥ x)) := by
    rw [Plant.massMoment,sub_mulVec,smul_mulVec,one_mulVec,map_sub,map_smul]
    rw [←cross_anticomm x (J *ᵥ ν),←cross_anticomm ν (J *ᵥ x),map_sub,map_add,map_smul] at mx
    change _ = _-(2:ℝ) • ((J.trace/2) • (ν ⨯₃ x)-ν ⨯₃ (J *ᵥ x))
    linear_combination (norm := module) mx
  rw [show P.inertia = J from rfl,relation,mulVec_sub,mulVec_smul,mulVec_mulVec,
    nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp P.inertia_pos.isUnit),one_mulVec]

/-- The two missing multiplier coefficients imply the physical common-kernel identity of §5.2 in the original axes. -/
theorem isotropic_kernel_equation {P : Plant} {α β μ : ℝ} (h : Mc P=isotropic P.axis α β)
    (hab : α≠0 ∨ β≠0) (miss : ¬RegularInitial P μ) {n : V3} (hn : n ⬝ᵥ n=1)
    (ho : n ⬝ᵥ P.axis=0) (hd : detK P n≠0) : ∃ ν : V3, projection P.axis *ᵥ ν ≠ 0 ∧
      ∀ x, projection P.axis *ᵥ (P.inertia⁻¹ *ᵥ (ν ⨯₃ (P.massMoment *ᵥ x))) = -(P.axis ⬝ᵥ x) • (P.axis ⨯₃ ν) := by
  let a := P.axis
  let t := a ⨯₃ n
  let pr := projection a
  have au := M2.axis_unit P
  obtain ⟨ν,ht,Hn,_,Ht⟩ := multiplier_alternative P μ hn ho hd miss
  rw [L_iso h (dot_self_cross _ _),LinearMap.map_zero,LinearMap.zero_apply] at Ht
  have z (x : V3) : pr *ᵥ polar P ν x=0 := by
    have rn := hess_pair P n x ν
    have rt := hess_pair P t x ν
    rw [Hn,dotProduct_zero,polar_swap] at rn
    rw [Ht,dotProduct_zero,polar_swap] at rt
    have eq := tangent_resolve au hn ho rt.symm
    rw [rn.symm,zero_smul,add_zero] at eq
    rw [proj_apply];exact sub_eq_zero.mpr eq
  have tr (v : V3) : a ⬝ᵥ (Mc P *ᵥ v)=0 := by
    rw [←transpose_transpose (Mc P),dotProduct_transpose_mulVec,Mc_transpose_axis,dotProduct_zero]
  have mc (v : V3) : pr *ᵥ (Mc P *ᵥ v)=Mc P *ᵥ v := by rw [proj_apply,tr,zero_smul,sub_zero]
  have cm (v : V3) : a ⨯₃ (Mc P *ᵥ v)= Mc P *ᵥ (a ⨯₃ v) := by
    rw [h,iso_apply,iso_apply,map_add,map_smul,map_smul,(proj_cross a v).1,(proj_cross a v).2]
  refine ⟨ν,?_,fun x => ?_⟩
  · intro hz
    have ne := sub_eq_zero.mp ((proj_apply a ν).symm.trans hz)
    rw [ne,smul_dotProduct,dot_self_cross,smul_zero] at ht;norm_num at ht
  · let g := P.inertia⁻¹ *ᵥ (ν ⨯₃ (P.inertia *ᵥ x)+x ⨯₃ (P.inertia *ᵥ ν))
    have ze := z x
    rw [polar_formula,mulVec_sub,mc,mulVec_add pr,proj_mixed a _ _ au,proj_mixed a _ _ au,tr,tr] at ze
    simp only [zero_smul,sub_zero,cm] at ze
    have ker : isotropic a α β *ᵥ (g-((a ⬝ᵥ ν) • (a ⨯₃ x)+(a ⬝ᵥ x) • (a ⨯₃ ν)))=0 := by
      rw [←h,mulVec_sub,mulVec_add,mulVec_smul,mulVec_smul];exact ze
    have he := iso_kernel au hab ker
    rw [mulVec_sub,mulVec_add,mulVec_smul,mulVec_smul,(proj_cross a x).1,(proj_cross a ν).1] at he
    dsimp only [g] at he
    rw [gyro_linear,mulVec_sub,mulVec_smul,proj_mixed a ν x au] at he
    linear_combination (norm := module) (-1/2:ℝ) • he

end RigidBodyFlatness.M5
