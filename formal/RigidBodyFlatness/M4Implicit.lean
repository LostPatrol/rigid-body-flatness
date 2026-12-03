/- Smooth parameter-dependent implicit branches, uniform on an open neighborhood of the reference. -/
module
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace RigidBodyFlatness.M4
open Filter
open scoped Topology ContDiff
variable {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup U] [NormedSpace ℝ U] [CompleteSpace U]

/-- A nonsingular unknown-variable derivative gives a smooth local root, both identities and uniqueness. -/
theorem implicit_branch (H : E × U → U) (a : E) (b : U)
    (hH : ∀ᶠ z in 𝓝 (a,b), ContDiffAt ℝ ∞ H z) (h0 : H (a,b) = 0)
    (hi : Function.Bijective (fderiv ℝ (fun v => H (a,v)) b)) :
    ∃ s : E → U, s a = b ∧ (∀ᶠ x in 𝓝 a, ContDiffAt ℝ ∞ s x) ∧
      (∀ᶠ x in 𝓝 a, H (x,s x) = 0) ∧ (∀ᶠ z in 𝓝 (a,b), H z = 0 ↔ s z.1 = z.2) := by
  have ha := hH.self_of_nhds
  let A (z : E × U) := (fderiv ℝ H z).comp (ContinuousLinearMap.inr ℝ E U)
  have hpartial : fderiv ℝ (fun v => H (a,v)) b = A (a,b) := by
    exact ((ha.differentiableAt (by simp)).hasFDerivAt.comp b
      ((hasFDerivAt_const a b).prodMk (hasFDerivAt_id b))).fderiv
  rw [hpartial] at hi
  have hi0 : (A (a,b)).IsInvertible :=
    ⟨ContinuousLinearEquiv.ofBijective (A (a,b)) (LinearMap.ker_eq_bot.mpr hi.1)
      (LinearMap.range_eq_top.mpr hi.2),rfl⟩
  let s := ha.implicitFunction (by simp) hi0
  have hb : s a = b := ha.implicitFunction_apply_self _ hi0
  have hEq : ∀ᶠ x in 𝓝 a, H (x,s x) = 0 := h0 ▸ ha.eventually_apply_implicitFunction (by simp) hi0
  have hU : ∀ᶠ z in 𝓝 (a,b), H z = 0 ↔ s z.1 = z.2 := by
    simpa only [h0] using ha.eventually_apply_eq_iff_implicitFunction (by simp) hi0
  refine ⟨s,hb,?_,hEq,hU⟩
  have hpair : Tendsto (fun x => (x,s x)) (𝓝 a) (𝓝 (a,b)) := by
    rw [← hb]
    exact continuousAt_id.prodMk (ha.contDiffAt_implicitFunction (by simp) hi0).continuousAt
  have hA : ContinuousAt A (a,b) := by
    have hd := (ha.fderiv_right (m := ∞) (by simp)).continuousAt
    exact hd.clm_comp continuousAt_const
  have hI := hA.tendsto.eventually (ContinuousLinearMap.isOpen_setOfPred_isInvertible.mem_nhds hi0)
  filter_upwards [hpair.eventually hH,hpair.eventually hI,hpair.eventually hU.eventually_nhds,hEq]
    with x hx hIx hu hEx
  let s' := hx.implicitFunction (by simp) hIx
  have hself : s' x = s x := hx.implicitFunction_apply_self _ hIx
  have hcont := (hx.contDiffAt_implicitFunction (by simp) hIx)
  have hc : Tendsto (fun t => (t,s' t)) (𝓝 x) (𝓝 (x,s x)) := by
    rw [← hself]
    exact continuousAt_id.prodMk hcont.continuousAt
  apply hcont.congr_of_eventuallyEq
  filter_upwards [hc.eventually hu,hx.eventually_apply_implicitFunction (by simp) hIx]
    with t hsol hroot
  exact hsol.mp (hroot.trans hEx)

end RigidBodyFlatness.M4
