/- Four physical horizontal tests and Euler's zero trace determine the exceptional force coefficients. -/
module
public import RigidBodyFlatness.M5AnalyticCircleFrame
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace RigidBodyFlatness.M5.Degenerate
open Matrix
open scoped Matrix.Norms.Elementwise

/-- The physical mixed Euler value on the selected pair of horizontal axes. -/
def Plane.gyroMix {P : Plant} (F : Plane P) : V3 := gyro P (F.i+F.j)-gyro P F.i-gyro P F.j

/-- Direct finite tests in the body frame recover all the force coefficients needed in the final branch. -/
theorem Plane.exceptional_samples {P : Plant} (F : Plane P) (l : ℝ) (S : SquareAt P (l • F.i))
    (hd : M4.Q P P.axis ≠ 0) (hc : Mc P *ᵥ P.axis=0)
    (hn : ∀ n : V3, n ⬝ᵥ n=1 → n ⬝ᵥ P.axis=0 → hess P n *ᵥ (n-((l • F.i) ⬝ᵥ n) • P.axis)=0) :
    ∃ d : ℝ, d≠0 ∧ l≠0 ∧ M4.Q P P.axis=d • F.j ∧ Mc P *ᵥ gyro P F.i=(-d) • F.j ∧
      Mc P *ᵥ gyro P F.j=0 ∧ Mc P *ᵥ F.gyroMix=(d*(1+l^2)) • F.i := by
  let D := M4.Q P P.axis
  let di := F.i ⬝ᵥ D
  let dj := F.j ⬝ᵥ D
  have ax : D=Mc P *ᵥ gyro P P.axis := by
    change Mc P *ᵥ gyro P P.axis-P.axis ⨯₃ (Mc P *ᵥ P.axis)=_
    rw [hc,map_zero,sub_zero]
  have hcub (x y : ℝ) :
      x*(x^2*(F.i ⬝ᵥ M4.Q P F.i)+(x*y)*(F.i ⬝ᵥ polar P F.i F.j)+y^2*(F.i ⬝ᵥ M4.Q P F.j))+
      y*(x^2*(F.j ⬝ᵥ M4.Q P F.i)+(x*y)*(F.j ⬝ᵥ polar P F.i F.j)+y^2*(F.j ⬝ᵥ M4.Q P F.j))=
      (x*di+y*dj)*(l*x)^2 := by
    have e := S (F.dir x y) (F.dir_horizontal _ _) 1 0
    simp only [one_smul,zero_smul,add_zero,zero_add,one_mul] at e
    rw [Plane.dir,Q_add_smul] at e
    simp only [add_dotProduct,smul_dotProduct,dotProduct_add,dotProduct_smul,
      smul_eq_mul,F.unit,F.ij_zero,mul_one,mul_zero,add_zero] at e
    dsimp only [di,dj,D]
    linear_combination e
  have hi := hcub 1 0
  have hj := hcub 0 1
  have hp := hcub 1 1
  have hm := hcub 1 (-1)
  norm_num at hi hj hp hm
  have jmix : F.j ⬝ᵥ polar P F.i F.j=0 := by
    have h := congrArg (F.i ⬝ᵥ ·) (hn F.j F.j_unit F.ja_zero)
    simpa only [smul_dotProduct,F.ij_zero,smul_zero,zero_smul,sub_zero,hess_pair,dotProduct_zero] using h
  have ijj : F.i ⬝ᵥ M4.Q P F.j=0 := by linear_combination hp/2+hm/2-hi-jmix
  have imix : F.i ⬝ᵥ polar P F.i F.j + F.j ⬝ᵥ M4.Q P F.i = dj*l^2 := by
    linear_combination hp/2-hm/2-hj
  have qi := F.projected_gyro F.i F.horizontal
  have qj := F.projected_gyro F.j F.ja_zero
  have trace (v : V3) : v ⬝ᵥ (Mc P *ᵥ gyro P F.i) + v ⬝ᵥ (Mc P *ᵥ gyro P F.j) + v ⬝ᵥ D=0 := by
    rw [ax,←dotProduct_add,←dotProduct_add,←mulVec_add,←mulVec_add,F.gyro_harmonic,mulVec_zero,dotProduct_zero]
  have ti := trace F.i
  have tj := trace F.j
  rw [←qi.1,←qj.1] at ti
  rw [←qi.2,←qj.2] at tj
  change _ + _ + di=0 at ti
  change _ + _ + dj=0 at tj
  have di0 : di=0 := by
    apply (mul_eq_zero.mp (show di*(l^2+1)=0 by linear_combination ti-hi-ijj)).resolve_right
    positivity
  have de : D = dj • F.j := by
    have a0 : P.axis ⬝ᵥ D=0 := by rw [ax,axis_Mc]
    simpa only [show F.i ⬝ᵥ D=0 from di0,a0,zero_smul,zero_add,add_zero] using F.resolve D
  have dn : dj≠0 := by intro h; exact hd (by change D=0; rw [de,h,zero_smul])
  have ji : F.j ⬝ᵥ M4.Q P F.i= -dj := by linarith
  have mi : F.i ⬝ᵥ polar P F.i F.j=dj*(1+l^2) := by linear_combination imix-ji
  have ln : l≠0 := by
    intro h
    have e := congrArg (F.j ⬝ᵥ ·) (hn F.i F.unit F.horizontal)
    simp only [h,zero_smul,zero_dotProduct,sub_zero,hess_pair,polar_swap P F.j F.i,dotProduct_zero] at e
    exact dn (by simpa [h,e] using mi.symm)
  refine ⟨dj,dn,ln,de,?_,?_,?_⟩
  · have h := F.resolve (Mc P *ᵥ gyro P F.i)
    simpa only [←qi.1,←qi.2,hi,di0,zero_mul,ji,axis_Mc,zero_smul,zero_add,add_zero] using h
  · have h := F.resolve (Mc P *ᵥ gyro P F.j)
    simpa only [←qj.1,←qj.2,ijj,hj,axis_Mc,zero_smul,zero_add] using h
  · have sumh : (F.i+F.j) ⬝ᵥ P.axis=0 := by rw [add_dotProduct,F.horizontal,F.ja_zero,add_zero]
    have qs := F.projected_gyro (F.i+F.j) sumh
    have hz := F.resolve (Mc P *ᵥ F.gyroMix)
    have mix (v : V3) (x : v ⬝ᵥ M4.Q P F.i=v ⬝ᵥ (Mc P *ᵥ gyro P F.i))
        (y : v ⬝ᵥ M4.Q P F.j=v ⬝ᵥ (Mc P *ᵥ gyro P F.j))
        (z : v ⬝ᵥ M4.Q P (F.i+F.j)=v ⬝ᵥ (Mc P *ᵥ gyro P (F.i+F.j))) :
        v ⬝ᵥ (Mc P *ᵥ F.gyroMix)=v ⬝ᵥ polar P F.i F.j := by
      simp only [Plane.gyroMix,polar,mulVec_sub,dotProduct_sub,x,y,z]
    simpa only [mix _ qi.1 qj.1 qs.1,mix _ qi.2 qj.2 qs.2,mi,jmix,axis_Mc,zero_smul,add_zero] using hz

end RigidBodyFlatness.M5.Degenerate
