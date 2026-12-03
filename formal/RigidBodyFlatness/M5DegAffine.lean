/- Explicit affine-adjoint solutions of the actual constrained rotational equations on a fixed body axis. -/
module
public import RigidBodyFlatness.M5Hessian
public import RigidBodyFlatness.M4ChartProjection
public import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace RigidBodyFlatness.M5.Degenerate
open Matrix Filter
open scoped Topology Matrix.Norms.Elementwise

/-- The orthonormal components in the orientation `(n, a×n, a)` resolve every body vector. -/
theorem plane_components (a n z : V3) (ha : a ⬝ᵥ a = 1) (hn : n ⬝ᵥ n = 1)
    (hp : n ⬝ᵥ a = 0) : z = (n ⬝ᵥ z) • n + ((a ⨯₃ n) ⬝ᵥ z) • (a ⨯₃ n) + (a ⬝ᵥ z) • a := by
  let F := M4.fromNormal a n
  have hF := M4.fromNormal_proper a n ha hn hp
  have H := congrArg (fun U : Mat3 => U *ᵥ z) (M2.rotation_transpose hF).1
  change (F*Fᵀ) *ᵥ z = _ at H
  rw [← mulVec_mulVec,one_mulVec] at H
  have r : Fᵀ *ᵥ z = ![(n ⨯₃ a) ⬝ᵥ z,n ⬝ᵥ z,a ⬝ᵥ z] := by
    funext i; fin_cases i <;> change (M4.fromNormal a n).col _ ⬝ᵥ z = _
    · exact congrArg (· ⬝ᵥ z) (M4.fromNormal_col a n).1
    · exact congrArg (· ⬝ᵥ z) (M4.fromNormal_col a n).2.1
    · exact congrArg (· ⬝ᵥ z) (M4.fromNormal_col a n).2.2
  calc
   z = F *ᵥ ![(n ⨯₃ a) ⬝ᵥ z,n ⬝ᵥ z,a ⬝ᵥ z] := by rw [← r]; exact H.symm
   _ = _ := ?_
  funext i
  change (∑ k, F i k * ![(n ⨯₃ a) ⬝ᵥ z,n ⬝ᵥ z,a ⬝ᵥ z] k) = _
  rw [Fin.sum_univ_three]
  rw [show F i 0 = (n ⨯₃ a) i from congrFun (M4.fromNormal_col _ _).1 i,
    show F i 1 = n i from congrFun (M4.fromNormal_col _ _).2.1 i,
    show F i 2 = a i from congrFun (M4.fromNormal_col _ _).2.2 i,
    ← cross_anticomm a n,neg_dotProduct]
  simp; ring

/-- The velocity-dependent part remaining after substituting the affine fixed-direction adjoint. -/
def affineVector (P : Plant) (n : V3) (x h : ℝ) : V3 :=
  x^2 • (M4.Q P n + hess P n *ᵥ n) - (h*x) • (Mc P *ᵥ n + (Mc P)ᵀ *ᵥ n)

/-- Direct substitution into the physical EL residual, including the derivative of momentum. -/
theorem affine_residual (P : Plant) (n : V3) (x h μ ρ : ℝ) (hρ : ρ ≠ 0) :
    EL P (ρ • n) (h • n) ((x/ρ) • n) ((-(h*x)/ρ^2) • n) +
      (μ/ρ^2) • (P.axis ⨯₃ (ρ • n)) = ρ⁻¹ • ((affineVector P n x h + μ • P.axis) ⨯₃ n) := by
  simp only [EL,momentum,affineVector,Q_smul,hess_smul,map_smul,LinearMap.smul_apply,cross_self,
    smul_zero,sub_zero,mulVec_smul,smul_mulVec,mulVec_zero,map_add,map_sub,
    LinearMap.sub_apply,LinearMap.add_apply,add_zero,smul_add,smul_sub,smul_smul]
  funext i
  simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  field_simp; ring

/-- A horizontal unit body axis and its two scalar balance equations produce an actual analytic
body arc; the original action and thrust retain the full affine time dependence. -/
theorem affine_axis_arc (P : Plant) (n : V3) (x h μ : ℝ) (hn : n ⬝ᵥ n=1)
    (horiz : n ⬝ᵥ P.axis=0) (ht : (P.axis ⨯₃ n) ⬝ᵥ affineVector P n x h=0)
    (ha : P.axis ⬝ᵥ affineVector P n x h = -μ) : Nonempty (BodyArc P μ) := by
  let ρ (s : ℝ) := 1+h*s
  have near : ∀ᶠ s in 𝓝 (0:ℝ), ρ s ≠ 0 :=
    (show ContinuousAt ρ 0 by dsimp [ρ]; fun_prop).eventually_ne (by simp [ρ])
  have zero : (affineVector P n x h + μ • P.axis) ⨯₃ n = 0 := by
    rw [plane_components P.axis n (affineVector P n x h) (M2.axis_unit P) hn horiz,ht,ha]
    simp only [zero_smul,add_zero,neg_smul,add_assoc,neg_add_cancel,map_smul,LinearMap.smul_apply,
      cross_self,smul_zero]
  refine ⟨⟨fun s => ρ s • n,fun _ => h • n,fun s => (x/ρ s) • n,fun s => μ/(ρ s)^2,
    ?_,by simpa [ρ] using hn,by simp [ρ],?_⟩⟩
  · filter_upwards [near] with s hs
    have hR : AnalyticAt ℝ ρ s := by dsimp [ρ]; fun_prop
    exact ⟨hR.smul analyticAt_const,analyticAt_const,(analyticAt_const.div hR hs).smul analyticAt_const,
      analyticAt_const.div (hR.pow _) (pow_ne_zero _ hs)⟩
  · filter_upwards [near] with s hs
    have hR : HasDerivAt ρ h s := by
      simpa only [ρ,id_eq,mul_one] using (((hasDerivAt_id s).const_mul h).const_add (1:ℝ))
    have hW : HasDerivAt (fun t => (x/ρ t) • n) ((-(h*x)/ρ s^2) • n) s := by
      convert (((hasDerivAt_const s x).div hR hs).smul_const n) using 1; simp [mul_comm]
    refine ⟨?_,?_,by simp [smul_dotProduct,horiz],?_⟩
    · simpa [map_smul,LinearMap.smul_apply,cross_self] using hR.smul_const n
    · simpa [map_smul,LinearMap.smul_apply,cross_self] using hasDerivAt_const s (h • n)
    · rw [hW.deriv,affine_residual P n x h μ (ρ s) hs,zero,smul_zero]

end RigidBodyFlatness.M5.Degenerate
