/- The actual Euler samples determine the physical inertia eigenaxis and the transverse allocation columns. -/
module
public import RigidBodyFlatness.M5AnalyticCircleCoef
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace RigidBodyFlatness.M5.Degenerate.Plane
open Matrix
open scoped Matrix.Norms.Elementwise
variable {P : Plant} (F : Plane P)

/-- The original allocation with zero axial column depends only on the two horizontal components. -/
theorem map_horizontal (hc : Mc P *ᵥ P.axis=0) (w : V3) : Mc P *ᵥ w =
    (F.i ⬝ᵥ w) • (Mc P *ᵥ F.i) + (F.j ⬝ᵥ w) • (Mc P *ᵥ F.j) := by
  simpa only [mulVec_add,mulVec_smul,hc,smul_zero,add_zero] using congrArg (Mc P *ᵥ ·) (F.resolve w)

/-- Two physically attained independent images imply that the entire kernel is the physical axis. -/
theorem kernel_from_samples (hc : Mc P *ᵥ P.axis=0) {u v : V3} {p q : ℝ} (hp : p≠0) (hq : q≠0)
    (hu : Mc P *ᵥ u=p • F.j) (hv : Mc P *ᵥ v=q • F.i) {w : V3} (hw : Mc P *ᵥ w=0) :
    w=(P.axis ⬝ᵥ w) • P.axis := by
  let A := F.i ⬝ᵥ (Mc P *ᵥ F.i)
  let B := F.i ⬝ᵥ (Mc P *ᵥ F.j)
  let C := F.j ⬝ᵥ (Mc P *ᵥ F.i)
  let D := F.j ⬝ᵥ (Mc P *ᵥ F.j)
  have ix (w : V3) : (F.i ⬝ᵥ w)*A+(F.j ⬝ᵥ w)*B = F.i ⬝ᵥ (Mc P *ᵥ w) := by
    simpa only [dotProduct_add,dotProduct_smul,smul_eq_mul,A,B] using congrArg (F.i ⬝ᵥ ·) (F.map_horizontal hc w).symm
  have jy (w : V3) : (F.i ⬝ᵥ w)*C+(F.j ⬝ᵥ w)*D = F.j ⬝ᵥ (Mc P *ᵥ w) := by
    simpa only [dotProduct_add,dotProduct_smul,smul_eq_mul,C,D] using congrArg (F.j ⬝ᵥ ·) (F.map_horizontal hc w).symm
  have ui := ix u; have uj := jy u; have vi := ix v; have vj := jy v
  simp only [hu,hv,dotProduct_smul,F.ij_zero,(dotProduct_comm F.j F.i).trans F.ij_zero,
    F.unit,F.j_unit,smul_eq_mul,mul_zero,mul_one] at ui uj vi vj
  have determinant : A*D-B*C≠0 := by
    intro eqn
    apply mul_ne_zero hp hq
    calc
      p*q = ((F.i ⬝ᵥ u)*C+(F.j ⬝ᵥ u)*D)*((F.i ⬝ᵥ v)*A+(F.j ⬝ᵥ v)*B) -
          ((F.i ⬝ᵥ u)*A+(F.j ⬝ᵥ u)*B)*((F.i ⬝ᵥ v)*C+(F.j ⬝ᵥ v)*D) := by rw [uj,vi,ui,vj]; ring
      _ = ((F.j ⬝ᵥ u)*(F.i ⬝ᵥ v)-(F.i ⬝ᵥ u)*(F.j ⬝ᵥ v))*(A*D-B*C) := by ring
      _ = 0 := by rw [eqn,mul_zero]
  have wi := ix w; have wj := jy w
  rw [hw,dotProduct_zero] at wi wj
  have z1 : F.i ⬝ᵥ w=0 := (mul_eq_zero.mp (show (F.i ⬝ᵥ w)*(A*D-B*C)=0 by
    linear_combination D*wi-B*wj)).resolve_right determinant
  have z2 : F.j ⬝ᵥ w=0 := (mul_eq_zero.mp (show (F.j ⬝ᵥ w)*(A*D-B*C)=0 by
    linear_combination A*wj-C*wi)).resolve_right determinant
  simpa only [z1,z2,zero_smul,zero_add] using F.resolve w

/-- Multiplying by the actual inertia recovers the original angular momentum cross term. -/
theorem inertia_gyro (P : Plant) (w : V3) : P.inertia *ᵥ gyro P w=w ⨯₃ (P.inertia *ᵥ w) := by
  rw [gyro,mulVec_mulVec,mul_nonsing_inv P.inertia ((isUnit_iff_isUnit_det _).mp P.inertia_pos.isUnit),one_mulVec]

/-- If Euler's drift at the second direction is axial, that direction is in fact principal. -/
theorem exceptional_principal (hd : M4.Q P P.axis≠0) (hc : Mc P *ᵥ P.axis=0)
    (hh : gyro P F.j=(P.axis ⬝ᵥ gyro P F.j) • P.axis) :
    P.inertia *ᵥ F.j=(F.j ⬝ᵥ (P.inertia *ᵥ F.j)) • F.j := by
  let r := P.axis ⬝ᵥ gyro P F.j
  have h := inertia_gyro P F.j
  rw [hh,mulVec_smul] at h
  change r • (P.inertia *ᵥ P.axis)=_ at h
  have r0 : r=0 := by
    by_contra hr
    have je := congrArg (F.j ⬝ᵥ ·) h
    simp only [dotProduct_smul,smul_eq_mul,dot_self_cross] at je
    have j0 := (mul_eq_zero.mp je).resolve_left hr
    have ie := congrArg (F.i ⬝ᵥ ·) h
    rw [dotProduct_smul,←triple_product_permutation (P.inertia *ᵥ F.j),F.ij_cross,
      dotProduct_comm (P.inertia *ᵥ F.j),inertia_pair P P.axis F.j,j0,smul_eq_mul] at ie
    have i0 := (mul_eq_zero.mp ie).resolve_left hr
    have principal := F.resolve (P.inertia *ᵥ P.axis)
    simp only [i0,j0,zero_smul,zero_add] at principal
    apply hd
    change Mc P *ᵥ (P.inertia⁻¹ *ᵥ (P.axis ⨯₃ (P.inertia *ᵥ P.axis)))-P.axis ⨯₃ (Mc P *ᵥ P.axis)=0
    rw [principal,hc,map_smul,cross_self,smul_zero,mulVec_zero,mulVec_zero,map_zero,sub_zero]
  have cross := cross_cross_eq_smul_sub_smul' F.j F.j (P.inertia *ᵥ F.j)
  rw [←h,r0,zero_smul,map_zero,F.j_unit,one_smul] at cross
  exact (sub_eq_zero.mp cross.symm).symm

/-- The mixed and diagonal force values, together with the true inertia, rule out both off-diagonal columns. -/
theorem exceptional_columns {d l : ℝ} (dn : d≠0) (hd : M4.Q P P.axis≠0) (hc : Mc P *ᵥ P.axis=0)
    (hi : Mc P *ᵥ gyro P F.i=(-d) • F.j) (hj : Mc P *ᵥ gyro P F.j=0)
    (hm : Mc P *ᵥ F.gyroMix=(d*(1+l^2)) • F.i) :
    F.i ⬝ᵥ (Mc P *ᵥ F.j)=0 ∧ F.j ⬝ᵥ (Mc P *ᵥ F.i)=0 := by
  have hn : d*(1+l^2)≠0 := mul_ne_zero dn (by positivity)
  have e := F.exceptional_principal hd hc (F.kernel_from_samples hc (neg_ne_zero.mpr dn) hn hi hm hj)
  let J := F.j ⬝ᵥ (P.inertia *ᵥ F.j)
  have jp : 0<J := by
    have ne : F.j≠0 := by intro z; have q := F.j_unit; simp [z] at q
    simpa only [star_trivial,J] using P.inertia_pos.dotProduct_mulVec_pos ne
  have inverse : P.inertia⁻¹ *ᵥ F.j=J⁻¹ • F.j := by
    have q := congrArg (P.inertia⁻¹ *ᵥ ·) e
    rw [mulVec_mulVec,nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp P.inertia_pos.isUnit),one_mulVec,mulVec_smul] at q
    change F.j=J • (P.inertia⁻¹ *ᵥ F.j) at q
    simpa only [smul_smul,inv_mul_cancel₀ jp.ne',one_smul] using (congrArg (J⁻¹ • ·) q).symm
  have jJi : F.j ⬝ᵥ (P.inertia *ᵥ F.i)=0 := by rw [inertia_pair P F.j F.i,e,dotProduct_smul,F.ij_zero,smul_zero]
  have ei : ∃ t : ℝ, gyro P F.i=t • F.j := by
    refine ⟨-(P.axis ⬝ᵥ (P.inertia *ᵥ F.i))*J⁻¹,?_⟩
    have z := congrArg (F.i ⨯₃ ·) (F.resolve (P.inertia *ᵥ F.i))
    simp only [jJi,zero_smul,add_zero,map_add,map_smul,cross_self,smul_zero,zero_add,
      show F.i ⨯₃ P.axis = -F.j from (cross_anticomm _ _).symm,smul_neg] at z
    rw [gyro,z,mulVec_neg,mulVec_smul,inverse,smul_smul,neg_mul,neg_smul]
  obtain ⟨t,et⟩ := ei
  have gi := hi; rw [et,mulVec_smul] at gi
  have vi := congrArg (F.i ⬝ᵥ ·) gi; have vj := congrArg (F.j ⬝ᵥ ·) gi
  simp only [dotProduct_smul,smul_eq_mul,F.ij_zero,F.j_unit,mul_zero,mul_one] at vi vj
  have tn : t≠0 := by intro zero; apply dn; simpa [zero] using vj.symm
  have em : P.inertia *ᵥ F.gyroMix= F.i ⨯₃ (P.inertia *ᵥ F.j)+F.j ⨯₃ (P.inertia *ᵥ F.i) := by
    simp only [gyroMix,mulVec_sub,inertia_gyro,mulVec_add,map_add,LinearMap.add_apply]; abel
  have gm : F.j ⬝ᵥ F.gyroMix=0 := by
    have eqn := congrArg (F.j ⬝ᵥ ·) em
    rw [inertia_pair P F.j F.gyroMix,e,dotProduct_smul,dotProduct_add,map_smul,dotProduct_smul,
      dot_cross_self,dot_self_cross,smul_zero,add_zero,smul_eq_mul,dotProduct_comm F.gyroMix] at eqn
    exact (mul_eq_zero.mp eqn).resolve_left jp.ne'
  have wg := F.map_horizontal hc F.gyroMix
  rw [gm,zero_smul,add_zero] at wg
  have gi := congrArg (F.i ⬝ᵥ ·) (wg.symm.trans hm)
  have gj := congrArg (F.j ⬝ᵥ ·) (wg.symm.trans hm)
  simp only [dotProduct_smul,smul_eq_mul,F.unit,(dotProduct_comm F.j F.i).trans F.ij_zero,mul_one,mul_zero] at gi gj
  have n : F.i ⬝ᵥ F.gyroMix≠0 := by intro zero; apply hn; simpa [zero] using gi.symm
  exact ⟨(mul_eq_zero.mp vi).resolve_left tn,(mul_eq_zero.mp gj).resolve_left n⟩

end RigidBodyFlatness.M5.Degenerate.Plane
