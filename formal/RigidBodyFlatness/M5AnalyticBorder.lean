/- A locally analytic acceleration and signed multiplier from the actual bordered constrained Hessian. -/
module
public import RigidBodyFlatness.M5AnalyticODE
public import RigidBodyFlatness.M5Bordered
import all RigidBodyFlatness.AttitudePatch
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace RigidBodyFlatness.M5
open Matrix Filter
open scoped Topology ContDiff Matrix.Norms.Elementwise
namespace RegularODE
attribute [local fun_prop] analyticAt_fst analyticAt_snd
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {x : X}

/-- Local analyticity of the cross product of two actual body-vector signals. -/
@[fun_prop] theorem analytic_cross {f g : X → V3} (hf : AnalyticAt ℝ f x) (hg : AnalyticAt ℝ g x) :
    AnalyticAt ℝ (fun z => f z ⨯₃ g z) x := by
  have hfc := hf.contDiffAt (n:=ω)
  have hgc := hg.contDiffAt (n:=ω)
  apply ContDiffAt.analyticAt
  apply contDiffAt_pi.mpr; intro i; fin_cases i <;> simp [cross_apply] <;> fun_prop

/-- Local analyticity of an inner product. -/
@[fun_prop] theorem analytic_dot {f g : X → V3} (hf : AnalyticAt ℝ f x) (hg : AnalyticAt ℝ g x) :
    AnalyticAt ℝ (fun z => f z ⬝ᵥ g z) x := by
  have hfc := hf.contDiffAt (n:=ω)
  have hgc := hg.contDiffAt (n:=ω)
  apply ContDiffAt.analyticAt; simp [dotProduct]; fun_prop

/-- A varying body tensor acting on a vector is locally analytic. -/
@[fun_prop] theorem analytic_mulVec {A : X → Mat3} {v : X → V3} (hA : AnalyticAt ℝ A x) (hv : AnalyticAt ℝ v x) :
    AnalyticAt ℝ (fun z => A z *ᵥ v z) x := by
  have hAc := hA.contDiffAt (n:=ω)
  have hvc := hv.contDiffAt (n:=ω)
  apply ContDiffAt.analyticAt; apply contDiffAt_pi.mpr; intro i; simp [mulVec,dotProduct]; fun_prop

/-- The force is a quadratic polynomial with the physical body's fixed coefficients. -/
@[fun_prop] theorem analytic_Q (P : Plant) {v : X → V3} (hv : AnalyticAt ℝ v x) :
    AnalyticAt ℝ (fun z => M4.Q P (v z)) x := by unfold M4.Q; fun_prop

/-- The actual Hessian is linear in the body adjoint. -/
@[fun_prop] theorem analytic_hess (P : Plant) {v : X → V3} (hv : AnalyticAt ℝ v x) :
    AnalyticAt ℝ (fun z => hess P (v z)) x := by
  apply AnalyticAt.pi; intro i; apply AnalyticAt.pi; intro k
  change AnalyticAt ℝ (fun z => v z ⬝ᵥ polar P (Pi.single i 1) (Pi.single k 1)) x
  fun_prop

/-- State consists of the body adjoint, its inertial slope in body coordinates, and angular velocity. -/
abbrev Data := V3 × V3 × V3

/-- Constrained Euler--Lagrange residual and the second derivative of axial orthogonality. -/
def residual (P : Plant) (z : Data × (V3 × ℝ)) : V3 × ℝ :=
  let n := z.1.1
  let r := z.1.2.1
  let w := z.1.2.2
  let v := z.2.1
  (-(EL P n r w v) - z.2.2 • (P.axis ⨯₃ n),
    P.axis ⬝ᵥ (-(w ⨯₃ r) - v ⨯₃ n - w ⨯₃ (r-w ⨯₃ n)))

/-- The residual is polynomial in state, acceleration and multiplier. -/
theorem residual_analytic (P : Plant) (z : Data × (V3 × ℝ)) : AnalyticAt ℝ (residual P) z := by
  unfold residual EL momentum
  fun_prop

/-- The derivative with respect to acceleration and multiplier, in original body coordinates. -/
def bordered (P : Plant) (n : V3) : (V3 × ℝ) →ₗ[ℝ] (V3 × ℝ) where
  toFun := fun u => (hess P n *ᵥ u.1 - u.2 • (P.axis ⨯₃ n),(P.axis ⨯₃ n) ⬝ᵥ u.1)
  map_add' := fun u v => by apply Prod.ext <;> simp [mulVec_add,add_smul,dotProduct_add]; abel
  map_smul' := fun c v => by apply Prod.ext <;> simp [mulVec_smul,smul_sub,smul_smul,dotProduct_smul]

/-- Dependence on the unknowns is exactly affine with the displayed, original bordered derivative. -/
theorem residual_affine (P : Plant) (z : Data) (v : V3 × ℝ) :
    residual P (z,v) = residual P (z,0) + bordered P z.1 v := by
  have ht : -(P.axis ⬝ᵥ (v.1 ⨯₃ z.1)) = (P.axis ⨯₃ z.1) ⬝ᵥ v.1 := by
    rw [triple_product_permutation P.axis,dotProduct_comm _ v.1,←dotProduct_neg,neg_cross]
  apply Prod.ext
  · simp [residual,EL,bordered]; abel
  · simp [residual,bordered,dotProduct_sub] at *
    linarith

/-- Nonsingularity at the reference yields a genuine local analytic acceleration and thrust law. -/
theorem solve (P : Plant) {z : Data} {v : V3 × ℝ} (hn : z.1 ⬝ᵥ z.1=1)
    (ho : z.1 ⬝ᵥ P.axis=0) (hd : detK P z.1 ≠ 0) (h0 : residual P (z,v) = 0) :
    ∃ s : Data → V3 × ℝ, s z=v ∧ AnalyticAt ℝ s z ∧ ∀ᶠ u in 𝓝 z, residual P (u,s u)=0 := by
  let A := bordered P z.1
  have hi : Function.Injective A := by
    apply LinearMap.ker_eq_bot.mp
    rw [Submodule.eq_bot_iff]
    intro u hu
    have he : A u = 0 := hu
    obtain ⟨h₁,h₂⟩ := bordered_kernel P hn ho hd (congrArg Prod.fst he) (congrArg Prod.snd he)
    exact Prod.ext h₁ h₂
  have hh : HasFDerivAt (fun b => residual P (z,b)) A.toContinuousLinearMap v := by
    have e : (fun b => residual P (z,b)) = (fun b => residual P (z,0) + A.toContinuousLinearMap b) :=
      funext (residual_affine P z)
    rw [e]
    simpa using A.toContinuousLinearMap.hasFDerivAt (x := v)
  obtain ⟨s,hs,ha,he,_⟩ := AnalyticODE.analytic_implicit (residual P) z v (residual_analytic P _) h0
    (by rw [hh.fderiv]; exact ⟨hi,LinearMap.injective_iff_surjective.mp hi⟩)
  exact ⟨s,hs,ha,he⟩

end RegularODE
end RigidBodyFlatness.M5
