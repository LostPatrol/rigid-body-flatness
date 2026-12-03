/- The two highest translational equations of the order-three weighted obstruction. -/
module

public import RigidBodyFlatness.WeightedObstruction
public import RigidBodyFlatness.Model
public import Mathlib.Analysis.Calculus.FDeriv.Mul

@[expose] public section
noncomputable section

open Filter Submodule
open scoped Topology ContDiff

namespace RigidBodyFlatness.M2

open WeightedObstruction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The two-dimensional upper bound on the position variation uses the axis and its rate. -/
def axisPlane (b db : V3) : Submodule ℝ V3 := Submodule.span ℝ (Set.range ![b, db])

/-- The two generators belong to their span even at an instant of stationary axis. -/
private theorem axisPlane_gens (b db : V3) : b ∈ axisPlane b db ∧ db ∈ axisPlane b db :=
  ⟨Submodule.subset_span ⟨0, rfl⟩, Submodule.subset_span ⟨1, rfl⟩⟩

/-- The derivative of a scalar multiple has a component along the changing axis. -/
private theorem variation_smul {k : E → ℝ} {b : E → V3} {x : E} (w : E)
    (hk : DifferentiableAt ℝ k x) (hb : DifferentiableAt ℝ b x) :
    vertical w (fun z => k z • b z) x = k x • vertical w b x + vertical w k x • b x := by
  change fderiv ℝ (k • b) x w = _
  rw [(hk.hasFDerivAt.smul hb.hasFDerivAt).fderiv]
  rfl

/-- The gravity term drops out of the Newton equation under variation. -/
private theorem variation_force {k : E → ℝ} {b : E → V3} {x : E} (g : V3) (w : E)
    (hk : DifferentiableAt ℝ k x) (hb : DifferentiableAt ℝ b x) :
    vertical w (fun z => g + k z • b z) x = k x • vertical w b x + vertical w k x • b x := by
  rw [← variation_smul w hk hb]
  change fderiv ℝ ((fun _ : E => g) + k • b) x w = fderiv ℝ (k • b) x w
  rw [((hasFDerivAt_const g x).add (hk.hasFDerivAt.smul hb.hasFDerivAt)).fderiv]
  simp [(hk.hasFDerivAt.smul hb.hasFDerivAt).fderiv]

/-- Descending twice in `D²p = g + μ b`, with order-one axis and order-three raw
inputs, puts both remaining position coefficients in `span{b, Db}`. All hypotheses
here are open-germ differential identities; the concrete chart derives them from its ODE. -/
theorem position_plane_of_coefficients {X : E → E} {X' : E →L[ℝ] E}
    (hX : ∀ z, HasFDerivAt X X' z) {p v b : E → V3} {μ : E → ℝ} (g : V3)
    (x d₀ d₁ d₂ d₃ : E) (h1 : X' d₁ = d₀) (h2 : X' d₂ = d₁) (h3 : X' d₃ = d₂)
    (sp : ∀ᶠ z in 𝓝 x, ContDiffAt ℝ ∞ p z) (sv : ∀ᶠ z in 𝓝 x, ContDiffAt ℝ ∞ v z)
    (sb : ∀ᶠ z in 𝓝 x, ContDiffAt ℝ ∞ b z) (sm : ∀ᶠ z in 𝓝 x, ContDiffAt ℝ ∞ μ z)
    (ep : along X p =ᶠ[𝓝 x] v) (ev : along X v =ᶠ[𝓝 x] fun z => g + μ z • b z)
    (p3 : vertical d₃ p =ᶠ[𝓝 x] fun _ => 0) (v3 : vertical d₃ v =ᶠ[𝓝 x] fun _ => 0)
    (b3 : vertical d₃ b =ᶠ[𝓝 x] fun _ => 0) (b2 : vertical d₂ b =ᶠ[𝓝 x] fun _ => 0) :
    vertical d₀ p x ∈ axisPlane (b x) (along X b x) ∧
    vertical d₁ p x ∈ axisPlane (b x) (along X b x) ∧ vertical d₂ p x = 0 := by
  have p2 := (drop_coefficient hX sp h3 ep p3).trans v3
  have p1 := drop_coefficient hX sp h2 ep p2
  let m := vertical d₃ μ
  have v2 : vertical d₂ v =ᶠ[𝓝 x] fun z => m z • b z := by
    filter_upwards [drop_coefficient hX sv h3 ev v3, sm, sb, b3] with z hz hm hb hzero
    simpa only [variation_force g d₃ (hm.differentiableAt (by simp)) (hb.differentiableAt (by simp)),
      hzero, smul_zero, zero_add] using hz
  let W := axisPlane (b x) (along X b x)
  obtain ⟨hbW, hdbW⟩ := axisPlane_gens (b x) (along X b x)
  have hdb := (sb.self_of_nhds.differentiableAt (by simp))
  have hdm : DifferentiableAt ℝ m x :=
    ((sm.self_of_nhds.fderiv_right (m := 1) (by simp)).clm_apply contDiffAt_const).differentiableAt
      (by simp)
  have hprod : along X (fun z => m z • b z) x ∈ W := by
    rw [show along X (fun z => m z • b z) x = _ from variation_smul (X x) hdm hdb]
    exact W.add_mem (W.smul_mem _ hdbW) (W.smul_mem _ hbW)
  have Dv2 : along X (vertical d₂ v) x ∈ W := by
    unfold along at hprod ⊢; rw [v2.fderiv_eq]; exact hprod
  have Dp1 : along X (vertical d₁ p) x ∈ W := by
    unfold along at Dv2 ⊢; rw [p1.fderiv_eq]; exact Dv2
  have e1 := coefficient_eq (hX x) sp.self_of_nhds h1 ep
  have e2 := coefficient_eq (hX x) sv.self_of_nhds h2 ev
  rw [variation_force g d₂ (sm.self_of_nhds.differentiableAt (by simp)) hdb,
    b2.self_of_nhds, smul_zero, zero_add] at e2
  have v1W : vertical d₁ v x ∈ W := by
    rw [eq_sub_of_add_eq e2]; exact W.sub_mem (W.smul_mem _ hbW) Dv2
  refine ⟨?_, ?_, p2.self_of_nhds⟩
  · rw [eq_sub_of_add_eq e1]; exact W.sub_mem v1W Dp1
  · rw [(p1.trans v2).self_of_nhds]; exact W.smul_mem _ hbW

end RigidBodyFlatness.M2
