/- The affine adjoint is conserved along the original linearized dynamics of the constructed analytic motion. -/
module
public import RigidBodyFlatness.M5AdjointAlgebra
public import RigidBodyFlatness.M5AnalyticLift
public import RigidBodyFlatness.M3RankColumns
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace RigidBodyFlatness.M5
open Matrix Filter M3
open scoped Topology Matrix.Norms.Elementwise

/-- Product differentiation with the two affine inertial vectors and the physical body momentum. -/
theorem adjoint_deriv {P : Plant} {R : ℝ → Mat3} {n r w : ℝ → V3} {v : ℝ → Variation}
    {t : ℝ} {dw : V3} {dv : Variation}
    (hR : HasDerivAt R (R t * hat (w t)) t)
    (hn : HasDerivAt n (r t-w t ⨯₃ n t) t) (hr : HasDerivAt r (-(w t ⨯₃ r t)) t)
    (hw : HasDerivAt w dw t) (hv : HasDerivAt v dv t) :
    HasDerivAt (fun s => adjoint P (R s) (n s) (r s) (w s) (v s))
      (adjointRate P (R t) (n t) (r t) (w t) dw (v t) + adjoint P (R t) (n t) (r t) (w t) dv) t := by
  have hspace : HasDerivAt (fun s => R s *ᵥ n s) (R t *ᵥ r t) t := by
    simpa only [←mulVec_mulVec,M3.hat_action,mulVec_sub,add_sub_cancel] using M3.deriv_mulVec hR hn
  have hslope : HasDerivAt (fun s => R s *ᵥ r s) 0 t := by
    simpa only [←mulVec_mulVec,M3.hat_action,mulVec_neg,add_neg_cancel] using M3.deriv_mulVec hR hr
  let M := (Mc P).mulVecLin.toContinuousLinearMap
  have hM (z : V3) : M z = Mc P *ᵥ z := rfl
  have hmw := M.hasFDerivAt.comp_hasDerivAt t hw
  have hmk := M.hasFDerivAt.comp_hasDerivAt t (show HasDerivAt (fun s => (v s).2.2) dv.2.2 t from hv.snd.snd)
  have hξ : HasDerivAt (fun s => (v s).2.1) dv.2.1 t := hv.snd.fst
  have hm := (deriv_cross hξ hmw).add hmk
  have hp := momentum_deriv (P:=P) hn hr hw
  have hd := (((M4.Chart.derivAt_dot hspace hv.fst.snd).sub (M4.Chart.derivAt_dot hslope hv.fst.fst)).sub
    (M4.Chart.derivAt_dot hn hm)).sub (M4.Chart.derivAt_dot hp hξ)
  convert hd using 1
  · rfl
  · simp only [adjoint,adjointRate,LinearMap.coe_mk,AddHom.coe_mk,dotProduct_add,zero_dotProduct,zero_add,
      mulVec_neg,sub_neg_eq_add,Function.comp_apply,Pi.add_apply,hM]
    ring

namespace Lift
variable {P : Plant} {μ : ℝ} {B : BodyArc P μ} (L : Lift B)

/-- The actual body angular velocity and its derivative in this lift satisfy the raw angular equation. -/
theorem angular_deriv : ∀ᶠ t in 𝓝 0, HasDerivAt B.w (P.rhs (L.x t) (L.u t)).2.2 t := by
  have agree : (fun t => (L.x t).2.2) =ᶠ[𝓝 0] B.w := L.agree.mono fun _ h => h.1
  filter_upwards [agree.eventuallyEq_nhds,L.dynamics] with t he hd
  exact (show HasDerivAt (fun s => (L.x s).2.2) _ t from hd.2.snd.snd).congr_of_eventuallyEq he.symm

/-- Time-dependent covector on the twelve actual physical variation coordinates. -/
def row (t : ℝ) := adjoint P (L.x t).2.1 (B.n t) (B.r t) (B.w t)

/-- Nonconstant variation curves pair against the true drift defect by the product rule. -/
theorem row_deriv : ∀ᶠ t in 𝓝 0, ∀ (v : ℝ → Variation) (d : Variation), HasDerivAt v d t →
    HasDerivAt (fun s => L.row s (v s)) (L.row t (d - P.varDrift (L.x t) (L.u t) (v t))) t := by
  filter_upwards [L.angular_deriv,L.dynamics,L.agree,B.equations] with t hw hx he hb
  intro v d hv
  have hR : HasDerivAt (fun s => (L.x s).2.1) ((L.x t).2.1 * hat (B.w t)) t := by
    rw [←he.1]; exact hx.2.snd.fst
  have h := adjoint_deriv hR hb.1 hb.2.1 hw hv (P:=P)
  have stat := hb.2.2.2
  rw [hw.deriv,←he.1,←he.2] at stat
  have balance := adjoint_drift P (L.x t) (L.u t) (B.n t) (B.r t) (v t) hx.1
  rw [stat,zero_dotProduct] at balance
  apply h.congr_deriv
  unfold row
  rw [←he.1,map_sub]
  linarith

/-- The raw rotor input vanishes in this row throughout the same physical solution. -/
theorem row_input : ∀ᶠ t in 𝓝 0, ∀ du : Four, L.row t (P.varInput (L.x t) du)=0 := by
  filter_upwards [L.agree,L.dynamics,B.equations] with t he hx hb
  intro du; unfold row; rw [←he.1]
  exact adjoint_input P _ du _ _ hx.1 hb.2.2.1

/-- Reading a pure initial velocity perturbation returns the normalized squared adjoint length. -/
theorem row_nonzero : L.row 0 ≠ 0 := by
  intro he
  have h := congrArg (fun A : Variation →ₗ[ℝ] ℝ => A ((0,B.n 0),(0,0))) he
  change adjoint P (L.x 0).2.1 (B.n 0) (B.r 0) (B.w 0) ((0,B.n 0),(0,0)) = 0 at h
  simp [adjoint,L.rotation_zero,B.unit] at h

end Lift
end RigidBodyFlatness.M5
