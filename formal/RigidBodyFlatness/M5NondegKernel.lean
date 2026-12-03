/- Positive mass second moment excludes the physical common-kernel equation of Case I(b). -/
module
public import RigidBodyFlatness.M5NondegProjection
import Mathlib.Tactic

@[expose] public section
noncomputable section
open Matrix
open scoped Matrix.Norms.Elementwise
namespace RigidBodyFlatness.M5

/-- Moving a symmetric real body tensor between the two scalar-product arguments. -/
theorem symmetric_read {A : Mat3} (h : Aᵀ=A) (u v : V3) : u ⬝ᵥ (A *ᵥ v)=(A *ᵥ u) ⬝ᵥ v := by
  rw [dotProduct_mulVec,←mulVec_transpose,h]

namespace PrincipalFrame
variable {P : Plant} (F : PrincipalFrame P)

/-- The determinant of the principal inertia diagonal in physical units. -/
def product : ℝ := F.J 0*F.J 1*F.J 2

/-- Complementary coordinate index for an ordered pair of distinct principal axes. -/
private def remaining (i j : Fin 3) : Fin 3 := (!![0,2,1;2,1,0;1,0,2] : Matrix (Fin 3) (Fin 3) (Fin 3)) i j

/-- Inertia cofactor acting on the cross product of any two original body vectors. -/
theorem inertia_cross (u v : V3) : F.product • (P.inertia⁻¹ *ᵥ (u ⨯₃ v)) =
    (P.inertia *ᵥ u) ⨯₃ (P.inertia *ᵥ v) := by
  let x := F.Eᵀ *ᵥ u;let y := F.Eᵀ *ᵥ v
  have expand (u : V3) : F.E *ᵥ (F.Eᵀ *ᵥ u)=u := by rw [mulVec_mulVec,show F.E*F.Eᵀ=1 from (M2.rotation_transpose F.proper).1,one_mulVec]
  have e : P.inertia *ᵥ ((P.inertia *ᵥ u) ⨯₃ (P.inertia *ᵥ v))=F.product • (u ⨯₃ v) := by
    rw [show u=F.E *ᵥ x from (expand u).symm,show v=F.E *ᵥ y from (expand v).symm,F.inertia_action,F.inertia_action,
      ←M4.rotation_cross F.proper,←M4.rotation_cross F.proper,F.inertia_action,←mulVec_smul]
    apply congrArg (F.E *ᵥ ·);ext i;fin_cases i <;> simp [mulVec_diagonal,cross_apply,product] <;> ring
  have ei := congrArg (P.inertia⁻¹ *ᵥ ·) e
  rw [mulVec_mulVec,nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp P.inertia_pos.isUnit),one_mulVec,mulVec_smul] at ei
  exact ei.symm

/-- When the mass second moment is positive, its product with inertia separates distinct principal inertias. -/
theorem separates (hp : P.massMoment.PosDef) (i j : Fin 3)
    (he : F.J i*F.second i=F.J j*F.second j) : F.J i=F.J j := by
  have z : (F.J i-F.J j)*F.second (remaining i j)=0 := by
    fin_cases i <;> fin_cases j <;> dsimp [remaining,second] at he ⊢ <;> linear_combination -he
  exact sub_eq_zero.mp ((mul_eq_zero.mp z).resolve_right (F.second_pos hp _).ne')

/-- Two orthogonal principal directions would force a third triangle equality, forbidden by positive second moments. -/
theorem no_equality (hp : P.massMoment.PosDef) (i j : Fin 3) (hne : i≠j)
    (h : F.J i * F.second i * F.J j=F.product) : False := by
  let k := remaining i j
  have d : F.product=F.J i*F.J j*F.J k := by
    fin_cases i <;> fin_cases j <;> try exact False.elim (hne rfl)
    all_goals simp [product,k,remaining]
    all_goals ring_nf
    simp
  rw [d] at h
  have eq : F.second i = F.J k := by
    apply (mul_left_cancel₀ (F.pos i).ne');apply (mul_right_cancel₀ (F.pos j).ne')
    linear_combination h
  have s : F.second i + F.second j = F.J k := by
    fin_cases i <;> fin_cases j <;> try exact False.elim (hne rfl)
    all_goals simp [second,k,remaining]
    all_goals ring
  exact (F.second_pos hp j).ne' (by linarith)

end PrincipalFrame

/-- The full-rank physical mass case is incompatible with the nonzero transverse adjoint extracted from an arbitrary regular direction. -/
theorem kernel_not_posDef (P : Plant) {ν : V3} (hne : projection P.axis *ᵥ ν≠0)
    (eq : ∀ x, projection P.axis *ᵥ (P.inertia⁻¹ *ᵥ (ν ⨯₃ (P.massMoment *ᵥ x))) =
      -(P.axis ⬝ᵥ x) • (P.axis ⨯₃ ν)) : ¬P.massMoment.PosDef := by
  intro hp
  obtain ⟨F⟩ := principal_frame P
  let a := P.axis;let J := P.inertia;let S := P.massMoment
  let u := projection a *ᵥ ν
  let b := a ⨯₃ ν
  have au : a ⬝ᵥ a=1 := M2.axis_unit P
  have au0 : a ⬝ᵥ u=0 := by rw [show u=projection a *ᵥ ν from rfl,proj_apply,dotProduct_sub,dotProduct_smul,au,smul_eq_mul,mul_one,sub_self]
  have ub0 : u ⬝ᵥ b=0 := by simp [u,b,proj_apply,sub_dotProduct,smul_dotProduct]
  have bn : b≠0 := by
    intro hz
    have d := cross_cross_eq_smul_sub_smul' a a ν
    rw [show a ⨯₃ ν=b from rfl,hz,map_zero,au,one_smul] at d
    rw [proj_apply] at hne
    exact hne (sub_eq_zero.mpr (sub_eq_zero.mp d.symm).symm)
  have js : Jᵀ=J := P.inertia_pos.isHermitian.isSymm.eq
  have ss : Sᵀ=S := hp.isHermitian.isSymm.eq
  have jis : J⁻¹ᵀ=J⁻¹ := by rw [transpose_nonsing_inv,js]
  have ji : J*J⁻¹=1 := mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp P.inertia_pos.isUnit)
  have orth (x : V3) : ((J⁻¹ *ᵥ u) ⨯₃ ν) ⬝ᵥ (S *ᵥ x)=0 := by
    have h := congrArg (u ⬝ᵥ ·) (eq x)
    rw [proj_apply,dotProduct_sub,dotProduct_smul,dotProduct_comm u P.axis,au0,smul_zero,sub_zero,dotProduct_smul,
      ub0,smul_zero,symmetric_read jis] at h
    calc
      _ = (S *ᵥ x) ⬝ᵥ ((J⁻¹ *ᵥ u) ⨯₃ ν) := dotProduct_comm _ _
      _ = (J⁻¹ *ᵥ u) ⬝ᵥ (ν ⨯₃ (S *ᵥ x)) := triple_product_permutation _ _ _
      _ = 0 := h
  have sc : S *ᵥ ((J⁻¹ *ᵥ u) ⨯₃ ν)=0 := by
    funext i;have h := orth (Pi.single i 1);rw [symmetric_read ss] at h;simpa using h
  have cr : ν ⨯₃ (J⁻¹ *ᵥ u)=0 := by
    have ce := hp.mulVec_injective (sc.trans (mulVec_zero S).symm)
    rw [←cross_anticomm,ce,neg_zero]
  have νne : ν≠0 := by intro he;apply hne;rw [he,mulVec_zero]
  have dep : ¬LinearIndependent ℝ ![ν,J⁻¹ *ᵥ u] := fun hi => crossProduct_ne_zero_iff_linearIndependent.mpr hi cr
  rw [LinearIndependent.pair_iff' νne,not_forall_not] at dep
  obtain ⟨c,hc⟩ := dep
  have jc := congrArg (J *ᵥ ·) hc
  rw [mulVec_smul,mulVec_mulVec,ji,one_mulVec] at jc
  have cn : c≠0 := by intro he; rw [he,zero_smul] at jc;exact hne jc.symm
  let γ := c⁻¹
  have gv : J *ᵥ ν=γ • u := by rw [←jc,smul_smul,show γ*c=1 from inv_mul_cancel₀ cn,one_smul]
  have spectrum (i : Fin 3) (ai : a ⬝ᵥ F.E.col i≠0) : γ*(F.J i*F.second i)=F.product := by
    let v := F.E.col i
    have jsv : J *ᵥ (S *ᵥ v) = (F.J i*F.second i) • v := by
      rw [show S *ᵥ v=F.second i • v from F.second_eigen i,mulVec_smul,show J *ᵥ v=F.J i • v from F.eigen i,smul_smul,mul_comm]
    have h := congrArg (F.product • ·) (eq v)
    rw [←mulVec_smul,F.inertia_cross,gv,jsv] at h
    simp only [map_smul,LinearMap.smul_apply,mulVec_smul] at h
    rw [proj_mixed a u v au,au0,zero_smul,zero_sub,(proj_cross a ν).2] at h
    have ee : (-(γ*(F.J i*F.second i))*(a ⬝ᵥ v)) • b = (-(F.product)*(a ⬝ᵥ v)) • b := by
      simpa [smul_smul,smul_neg,←neg_smul,b,mul_comm,mul_left_comm,mul_assoc] using h
    have e := (smul_left_injective ℝ bn) ee
    apply neg_injective;apply mul_right_cancel₀ ai;exact e
  let ar := F.Eᵀ *ᵥ a
  let ur := F.Eᵀ *ᵥ u
  have coords (i : Fin 3) (v : V3) : (F.Eᵀ *ᵥ v) i = v ⬝ᵥ F.E.col i := dotProduct_comm _ _
  have an : ar≠0 := by
    intro he;have ueq := M2.rotation_dot (M2.rotation_transpose F.proper) a a
    change ar ⬝ᵥ ar=_ at ueq;rw [he,zero_dotProduct,au] at ueq;norm_num at ueq
  have un : ur≠0 := by
    intro he;apply hne;apply dotProduct_self_eq_zero.mp
    have ueq := M2.rotation_dot (M2.rotation_transpose F.proper) u u
    change ur ⬝ᵥ ur=_ at ueq;rwa [he,zero_dotProduct,eq_comm] at ueq
  obtain ⟨i,hi⟩ : ∃ i, ar i≠0 := by by_contra! z;exact an (funext z)
  have val (k : Fin 3) (ak : ar k≠0) : γ*(F.J k*F.second k)=F.product := spectrum k ((coords k a) ▸ ak)
  have γn : γ≠0 := inv_ne_zero cn
  have eqj (k : Fin 3) (ak : ar k≠0) : F.J k=F.J i :=
    F.separates hp k i (mul_left_cancel₀ γn ((val k ak).trans (val i hi).symm))
  have Ja : J *ᵥ a=F.J i • a := by
    have ea : a= F.E *ᵥ ar := by rw [show ar=F.Eᵀ *ᵥ a from rfl,mulVec_mulVec,show F.E*F.Eᵀ=1 from (M2.rotation_transpose F.proper).1,one_mulVec]
    rw [ea,F.inertia_action,←mulVec_smul];apply congrArg (F.E *ᵥ ·);funext k
    rw [mulVec_diagonal];by_cases h : ar k=0 <;> simp [h,eqj k]
  have aν : a ⬝ᵥ ν=0 := by
    have hh := congrArg (a ⬝ᵥ ·) gv
    rw [symmetric_read js,Ja,smul_dotProduct,dotProduct_smul,au0,smul_zero,smul_eq_mul] at hh
    exact (mul_eq_zero.mp hh).resolve_left (F.pos i).ne'
  have vv : u=ν := by simp [u,proj_apply,aν]
  obtain ⟨j,hji,hj⟩ : ∃ j, j≠i ∧ ur j≠0 := by
    by_contra! he
    have ux : ar ⬝ᵥ ur = 0 := (M2.rotation_dot (M2.rotation_transpose F.proper) a u).trans au0
    rw [dotProduct,Finset.sum_eq_single i (fun j _ hji => by simp [he j hji]) (by simp)] at ux
    apply un;funext j;by_cases e : j=i
    · subst j;exact (mul_eq_zero.mp ux).resolve_left hi
    · exact he j e
  have eu : F.J j=γ := by
    have h := congrArg ((F.E.col j) ⬝ᵥ ·) gv
    rw [←vv,symmetric_read js,F.eigen,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul] at h
    apply mul_right_cancel₀ (b := F.E.col j ⬝ᵥ u) _ h
    exact hj
  apply F.no_equality hp i j hji.symm
  rw [eu,mul_comm _ γ];exact val i hi

end RigidBodyFlatness.M5
