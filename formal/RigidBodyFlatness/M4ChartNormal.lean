/- The first implicit reconstruction of the mass normal uses its physical three-by-three Jacobian. -/
module
public import RigidBodyFlatness.AttitudePatch
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace RigidBodyFlatness.M4.Chart
open Matrix Filter
open scoped Topology ContDiff Matrix.Norms.Elementwise

/-- Real scalar product differentiated along the actual one-dimensional variation. -/
theorem derivAt_dot {f g : ℝ → V3} {t : ℝ} {df dg : V3}
    (hf : HasDerivAt f df t) (hg : HasDerivAt g dg t) :
    HasDerivAt (fun s => f s ⬝ᵥ g s) (df ⬝ᵥ g t + f t ⬝ᵥ dg) t := by
  change HasDerivAt (fun s => ∑ i, f s i * g s i) _ t
  convert HasDerivAt.fun_sum (u := Finset.univ) (fun i _ =>
    (hasDerivAt_pi.mp hf i).mul (hasDerivAt_pi.mp hg i)) using 1
  simp [dotProduct,Finset.sum_add_distrib]

/-- Three scalar equations fixing a nearby unit normal from force and the scalar output. -/
def normalResidual (ζ : V3) (q : (V3 × ℝ) × V3) : V3 :=
  ![q.2 ⬝ᵥ q.2 - 1, q.1.1 ⬝ᵥ q.2, ζ ⬝ᵥ q.2 - q.1.2]

/-- The three normal equations are jointly smooth in the free parameters and unknown normal. -/
theorem normal_smooth (ζ : V3) : ContDiff ℝ ∞ (normalResidual ζ) := by
  apply contDiff_pi.mpr; intro l
  fin_cases l <;> simp [normalResidual,dotProduct] <;> fun_prop

/-- Rows of the derivative with respect to the unknown normal. -/
def normalJac (F ζ n : V3) : Mat3 := Matrix.of ![(2 : ℝ) • n,F,ζ]

/-- The displayed matrix is exactly the partial derivative of the three implicit equations. -/
theorem normal_deriv_apply (F ζ n : V3) (ψ : ℝ) (v : V3) :
    fderiv ℝ (fun x => normalResidual ζ ((F,ψ),x)) n v = normalJac F ζ n *ᵥ v := by
  let γ (s : ℝ) := n + s • v
  have hγ : HasDerivAt γ v 0 := by
    change HasDerivAt (fun s : ℝ => n + s • v) v 0
    apply (hasDerivAt_const_add_iff _).mpr
    simpa using (hasDerivAt_id (0:ℝ)).smul_const v
  have h0 : γ 0 = n := by simp [γ]
  have hF : ContDiffAt ℝ ∞ (fun x : V3 => normalResidual ζ ((F,ψ),x)) n :=
    (normal_smooth ζ).contDiffAt.comp (f := fun x : V3 => ((F,ψ),x)) n (by fun_prop)
  apply ((hF.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 0 hγ h0.symm).unique
  apply hasDerivAt_pi.mpr; intro l
  fin_cases l
  · have e := (derivAt_dot hγ hγ).sub_const 1
    change HasDerivAt (fun s => γ s ⬝ᵥ γ s - 1) (((2:ℝ) • n) ⬝ᵥ v) 0
    rw [smul_dotProduct]
    simpa only [smul_eq_mul,two_mul,h0,dotProduct_comm v n] using e
  · simpa [normalJac,normalResidual,mulVec] using derivAt_dot (hasDerivAt_const 0 F) hγ
  · simpa [normalJac,normalResidual,mulVec] using (derivAt_dot (hasDerivAt_const 0 ζ) hγ).sub_const ψ

/-- The fixed output direction at the reference is the transverse cross product. -/
def gauge (F n : V3) : V3 := F ⨯₃ n

/-- The normal Jacobian determinant equals the signed Gram determinant for the chosen gauge. -/
theorem normal_det (F n : V3) :
    (normalJac F (gauge F n) n).det = -2 * ((F ⬝ᵥ F) * (n ⬝ᵥ n) - (F ⬝ᵥ n)^2) := by
  simp [normalJac,gauge,Matrix.det_fin_three,dotProduct,Fin.sum_univ_three,cross_apply]
  ring

/-- Nonzero physical force perpendicular to a unit normal gives an invertible actual Jacobian. -/
theorem normal_bijective (F n : V3) (ψ : ℝ) (hn : n ⬝ᵥ n = 1) (hF : F ≠ 0) (hp : F ⬝ᵥ n = 0) :
    Function.Bijective (fderiv ℝ (fun x => normalResidual (gauge F n) ((F,ψ),x)) n) := by
  have hd : (normalJac F (gauge F n) n).det ≠ 0 := by
    rw [normal_det,hn,hp]; simp [dotProduct_self_eq_zero,hF]
  have h := Matrix.mulVec_injective_of_det_ne_zero hd
  have hi : Function.Injective (fderiv ℝ (fun x => normalResidual (gauge F n) ((F,ψ),x)) n) := by
    intro x y he
    rw [normal_deriv_apply,normal_deriv_apply] at he
    exact h he
  exact ⟨hi,LinearMap.injective_iff_surjective.mp hi⟩

/-- At a physically admissible configuration all three residuals vanish. -/
theorem normal_solved {F n : V3} (hn : n ⬝ᵥ n = 1) (hp : F ⬝ᵥ n = 0) (ζ : V3) :
    normalResidual ζ ((F,ζ ⬝ᵥ n),n) = 0 := by
  funext i; fin_cases i <;> simp [normalResidual,hn,hp]

end RigidBodyFlatness.M4.Chart
