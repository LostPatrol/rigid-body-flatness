/- Local state and configuration order reductions on free output jets. -/
module
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.ContDiff.Comp

/-! # Dropping the highest free output derivative

These local lemmas use actual Fréchet derivatives in split finite-jet coordinates.
The base may include time, whose component in the total derivative is one.
-/

@[expose] public section

open Filter Set Metric
open scoped Topology ContDiff

namespace RigidBodyFlatness.OrderBridge

variable {B H S Q I : Type*}
variable [NormedAddCommGroup B] [NormedSpace ℝ B]
variable [NormedAddCommGroup H] [NormedSpace ℝ H]
variable [NormedAddCommGroup S] [NormedSpace ℝ S]
variable [NormedAddCommGroup Q] [NormedSpace ℝ Q]

/-- Varying the freely specifiable next derivative forces the vertical block to vanish. -/
private theorem vertical_block_zero (L : (B × H) →L[ℝ] S) (a : B) (next : H) (v : S)
    (h : (fun w : H => L (a, w)) =ᶠ[𝓝 next] (fun _ => v)) :
    L.comp (ContinuousLinearMap.inr ℝ B H) = 0 := by
  have hlin := L.hasFDerivAt.comp next (hasFDerivAt_prodMk_right a next)
  exact hlin.unique ((hasFDerivAt_const v next).congr_of_eventuallyEq h)

/-- If a total derivative is independent of the next free jet on a neighborhood, freeze the
current highest coordinate there. The conclusion is an equality on a neighborhood of the
chosen point, so different connected components of a fiber cause no ambiguity. -/
theorem drop_highest (f : B × H → S) (drift : B × H → B) (rhs : B × H → S)
    (base : B) (top next : H)
    (hs : ∀ᶠ z in 𝓝 (base, top), DifferentiableAt ℝ f z)
    (he : ∀ᶠ z : (B × H) × H in 𝓝 ((base, top), next),
      fderiv ℝ f z.1 (drift z.1, z.2) = rhs z.1) :
    f =ᶠ[𝓝 (base, top)] fun z => f (z.1, top) := by
  have hall := ((continuous_fst.tendsto ((base, top), next)).eventually hs).and he
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hall
  have hbox (b : B) (hb : b ∈ ball base r) (u : H) (hu : u ∈ ball top r)
      (w : H) (hw : w ∈ ball next r) :
      DifferentiableAt ℝ f (b, u) ∧ fderiv ℝ f (b, u) (drift (b, u), w) = rhs (b, u) := by
    apply hball (a := ((b, u), w))
    rw [← ball_prod_same, ← ball_prod_same]
    exact ⟨⟨hb, hu⟩, hw⟩
  filter_upwards [Metric.ball_mem_nhds (base, top) hr] with z hz
  rw [← ball_prod_same] at hz
  -- A convex ball in the top coordinate lies inside the original open domain.
  have hslice (u : H) (hu : u ∈ ball top r) :
      HasFDerivAt (𝕜 := ℝ) (fun w => f (z.1, w)) 0 u := by
    have hdiff := (hbox z.1 hz.1 u hu next (mem_ball_self hr)).1
    have hv := vertical_block_zero (fderiv ℝ f (z.1, u)) (drift (z.1, u)) next
      (rhs (z.1, u)) (by
        filter_upwards [Metric.ball_mem_nhds next hr] with w hw
        exact (hbox z.1 hz.1 u hu w hw).2)
    exact hv ▸ hdiff.hasFDerivAt.comp u (hasFDerivAt_prodMk_right z.1 u)
  apply (convex_ball top r).is_const_of_fderivWithin_eq_zero
    (f := fun w => f (z.1, w)) (𝕜 := ℝ) _ _ hz.2 (mem_ball_self hr)
  · exact fun u hu => (hslice u hu).differentiableAt.differentiableWithinAt
  · intro u hu
    rw [fderivWithin_of_isOpen Metric.isOpen_ball hu, (hslice u hu).fderiv]

/-- Two applications of the highest-coordinate test. Here `B` consists of time and the
output jet through order two. The next three copies of `H` are derivatives three, four and
five. The plant gives the entire state derivative from state and original input; its
configuration component is the kinematic velocity, a function of state alone. -/
theorem configuration_lowers_twice
    (state : (B × H) × H → S) (input : (B × H) × H → I)
    (plant : S → I → S) (project : S →L[ℝ] Q) (kinematics : S → Q)
    (plant_kinematics : ∀ x u, project (plant x u) = kinematics x)
    (lowerDrift : B × H → B) (base : B) (third fourth fifth : H)
    (hs : ∀ᶠ z in 𝓝 ((base, third), fourth), ContDiffAt ℝ ∞ state z)
    (he : ∀ᶠ z : ((B × H) × H) × H in 𝓝 (((base, third), fourth), fifth),
      fderiv ℝ state z.1 ((lowerDrift z.1.1, z.1.2), z.2) = plant (state z.1) (input z.1)) :
    ∃ config : B → Q, (∀ᶠ b in 𝓝 base, ContDiffAt ℝ ∞ config b) ∧
      ∀ᶠ z in 𝓝 ((base, third), fourth), project (state z) = config z.1.1 := by
  -- Freezing the fourth derivative after comparison with the fifth gives a state on J³.
  let s3 : B × H → S := fun a => state (a, fourth)
  have hsd := hs.mono fun _ hx => hx.differentiableAt (by simp)
  have h4 : state =ᶠ[𝓝 ((base, third), fourth)] (fun z => s3 z.1) :=
    drop_highest state (fun z => (lowerDrift z.1, z.2))
      (fun z => plant (state z) (input z)) (base, third) fourth fifth hsd he
  have h3smooth : ∀ᶠ z in 𝓝 (base, third), ContDiffAt ℝ ∞ s3 z := by
    have hsec : Continuous (fun a : B × H => (a, fourth)) :=
      continuous_id.prodMk continuous_const
    filter_upwards [(hsec.tendsto (base, third)).eventually hs] with z hz
    exact hz.comp z (contDiffAt_id.prodMk contDiffAt_const)
  -- Project the original equation after replacing the state by its equal local germ.
  have hproj : ∀ᶠ z : (B × H) × H in 𝓝 ((base, third), fourth),
      fderiv ℝ (fun a => project (s3 a)) z.1 (lowerDrift z.1, z.2) =
        kinematics (s3 z.1) := by
    have hsec : Continuous (fun z : (B × H) × H => (z, fifth)) :=
      continuous_id.prodMk continuous_const
    filter_upwards [h4, h4.fderiv (𝕜 := ℝ),
      (hsec.tendsto ((base, third), fourth)).eventually he,
      (continuous_fst.tendsto ((base, third), fourth)).eventually h3smooth]
        with z hz hDz hdyn hs3
    have ds := (hs3.differentiableAt (by simp)).hasFDerivAt
    have hDstate := hDz.trans (ds.comp z hasFDerivAt_fst).fderiv
    rw [hDstate] at hdyn
    change fderiv ℝ (project ∘ s3) z.1 (lowerDrift z.1, z.2) = _
    rw [(project.hasFDerivAt.comp z.1 ds).fderiv, ContinuousLinearMap.comp_apply]
    change fderiv ℝ s3 z.1 (lowerDrift z.1, z.2) = _ at hdyn
    rw [hdyn, plant_kinematics, hz]
  have h3diff : ∀ᶠ a in 𝓝 (base, third), DifferentiableAt ℝ (fun v => project (s3 v)) a :=
    h3smooth.mono fun a h => project.differentiableAt.comp a (h.differentiableAt (by simp))
  have h3 := drop_highest (fun a => project (s3 a)) lowerDrift (fun a => kinematics (s3 a))
    base third fourth h3diff hproj
  refine ⟨fun b => project (s3 (b, third)), ?_, ?_⟩
  · have hsec : Continuous (fun b : B => (b, third)) := continuous_id.prodMk continuous_const
    filter_upwards [(hsec.tendsto base).eventually h3smooth] with b hb
    have hfreeze := ContDiffAt.comp (f := fun x : B => (x, third)) (g := s3) b hb
      (contDiffAt_id.prodMk contDiffAt_const)
    exact project.contDiff.contDiffAt.comp b hfreeze
  · filter_upwards [h4, (continuous_fst.tendsto ((base, third), fourth)).eventually h3]
        with z hz hz3
    exact (congrArg project hz).trans hz3

end RigidBodyFlatness.OrderBridge
