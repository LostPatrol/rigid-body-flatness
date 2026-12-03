/- Passing the six original slope columns through the scalar axis normalization rules out every
affine inertial annihilator of the actual plant axis Taylor series. -/
module
public import RigidBodyFlatness.M6PerturbTaylor
public import RigidBodyFlatness.M3Certificate
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace RigidBodyFlatness.M6
open Matrix PowerSeries M3 Perturbation
open scoped Matrix.Norms.Elementwise

/-- The formal time shift normalized exactly as in the M1 coefficient matrix. -/
private theorem coeff_shift (g : M3.Series) (n : ℕ) :
    coeff n (X*g)=timesS (fun k => coeff k g) n := by
  cases n with
  | zero => simp [timesS]
  | succ n => rw [mul_comm,←pow_one (X : M3.Series),coeff_mul_X_pow]; rfl

/-- A nonzero minor of the actual slope series implies full rank of the true raw axis columns,
for every thrust and for arbitrary translational coupling. -/
theorem axis_rank_of_slope_minor (P : Plant) (j : MotionJet) (i : Fin 3) (N : ℕ) (ε : ℝ)
    (f₁ f₂ : ℕ → ℝ) (g₁ g₂ : M3.Series) (hb : axisSeries P j.val i≠0)
    (h1 : axisSeries P j.val (i.succAbove 0)=g₁*axisSeries P j.val i)
    (h2 : axisSeries P j.val (i.succAbove 1)=g₂*axisSeries P j.val i)
    (c1 : ∀ k, coeff k g₁ = addMonomial f₁ (N+2) ε k)
    (c2 : ∀ k, coeff k g₂ = addMonomial f₂ (N+5) ε k)
    (hm : (coefficientMatrix N f₁ f₂ ε).det≠0) : axisRank P j=6 := by
  have hle : axisRank P j≤6 := by
    unfold axisRank; exact (Submodule.finrank_le _).trans_eq (by simp [V3,Module.finrank_prod])
  by_contra ne
  obtain ⟨x,y,hn,ha⟩ := exists_affine_of_axisRank_lt P j (lt_of_le_of_ne hle ne)
  let z : Fin 6 → ℝ := ![x i,y i,x (i.succAbove 0),y (i.succAbove 0),x (i.succAbove 1),y (i.succAbove 1)]
  let B := axisSeries P j.val
  let H (k : Fin 3) : M3.Series := C (x k)+X*C (y k)
  have hh : (H i + H (i.succAbove 0)*g₁ + H (i.succAbove 1)*g₂)*B i=0 := by
    have a : H i*B i + H (i.succAbove 0)*B (i.succAbove 0) + H (i.succAbove 1)*B (i.succAbove 1)=0 := by
      change (∑ k, H k * B k)=0 at ha
      rw [Fin.sum_univ_succAbove _ i,Fin.sum_univ_two] at ha; simpa only [add_assoc] using ha
    change B (i.succAbove 0)=_ at h1
    change B (i.succAbove 1)=_ at h2
    rw [h1,h2] at a; linear_combination a
  have hz : C (z 0)*1+C (z 1)*X+C (z 2)*g₁+C (z 3)*(X*g₁)+C (z 4)*g₂+C (z 5)*(X*g₂)=0 := by
    have h := (mul_eq_zero.mp hh).resolve_right hb
    dsimp [H,z] at h ⊢; linear_combination h
  have hk : (coefficientMatrix N f₁ f₂ ε) *ᵥ z=0 := by
    funext l
    let n := rowDegree N l
    have h := congrArg (coeff (R:=ℝ) n) hz
    simp only [map_add,coeff_C_mul,coeff_one,coeff_X,coeff_shift,c1,c2,map_zero] at h
    change dotProduct (![if n=0 then 1 else 0,if n=1 then 1 else 0,
      addMonomial f₁ (N+2) ε n,timesS (addMonomial f₁ (N+2) ε) n,
      addMonomial f₂ (N+5) ε n,timesS (addMonomial f₂ (N+5) ε) n]) z=0
    simpa only [dotProduct,Fin.sum_univ_succ,Fin.isValue,Matrix.cons_val_zero,Matrix.cons_val_succ,
      Matrix.head_cons,Matrix.head_fin_const,Finset.univ_eq_empty,Finset.sum_empty,add_zero,mul_comm,
      add_assoc] using! h
  have ze : z=0 := Matrix.mulVec_injective_of_det_ne_zero hm (hk.trans (mulVec_zero _).symm)
  have row (k : Fin 6) := congrFun ze k
  apply hn; apply Prod.ext <;> funext l <;> refine Fin.succAboveCases i ?_ (fun p => ?_) l
  · exact row 0
  · fin_cases p; exact row 2; exact row 4
  · exact row 1
  · fin_cases p; exact row 3; exact row 5

end RigidBodyFlatness.M6
