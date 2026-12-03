/- Physical Cartan probes of the original rigid body assembled from a rotation tangent. -/
module
public import RigidBodyFlatness.Prolongation

@[expose] public section
noncomputable section

open Filter
open scoped Topology ContDiff Matrix.Norms.Elementwise

namespace RigidBodyFlatness.M2

/-- A coordinate line through a reference value has the prescribed derivative at zero. -/
private theorem line_deriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x v : E) : HasDerivAt (fun s : ℝ => x + s • v) v 0 := by
  apply (hasDerivAt_const_add_iff x).2
  simpa only [id_eq, one_smul] using! (hasDerivAt_id (0 : ℝ)).smul_const v

/-- Complete a physical one-dimensional rotation tangent by freely varying the Euclidean
coordinates and all raw input derivatives. Only its physical-time tangent at zero is prescribed. -/
theorem motion_probe_of_rotation (P : Plant) (j : MotionData) (r : ℝ → Mat3)
    (hr : r 0 = j.state.2.1) (hproper : ∀ᶠ s in 𝓝 0, ProperRotation (r s))
    (hvel : HasDerivAt r (j.state.2.1 * hat j.state.2.2) 0) :
    ∃ γ : ℝ → MotionData, Prolongation.PlantCurveAt P γ j ∧
      ∀ᶠ s in 𝓝 0, ProperRotation (γ s).state.2.1 := by
  let X := P.rhs j.state (j.rotor 0)
  let γ : ℝ → MotionData := fun s => {
    time := j.time + s
    state := ((j.state.1.1 + s • X.1.1, j.state.1.2 + s • X.1.2),
      (r s, j.state.2.2 + s • X.2.2))
    rotor := fun k => j.rotor k + s • j.rotor (k + 1) }
  refine ⟨γ, ⟨?_, ?_, ?_, fun k => line_deriv _ _⟩, hproper⟩
  · dsimp [γ]
    simp [hr]
  · apply (hasDerivAt_const_add_iff j.time).2
    exact hasDerivAt_id _
  · exact ((line_deriv _ _).prodMk (line_deriv _ _)).prodMk (hvel.prodMk (line_deriv _ _))

/-- Differentiate the projection of one forward output derivative along a physical source probe. -/
theorem projected_output_deriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : Plant} {j : MotionData} {γ : ℝ → MotionData}
    (h : Prolongation.PlantCurveAt P γ j) (M : ChartMaps)
    (hphys : ∀ᶠ s in 𝓝 0, ProperRotation (γ s).state.2.1) (hj : M.source.onMotion j)
    (hf : ContDiffAt ℝ ∞ M.forward (motionPrefix M.forwardLevel j))
    (L : Four →L[ℝ] E) (k : ℕ) (g : MotionData → E) (dg : E)
    (hd : HasDerivAt (fun s => g (γ s)) dg 0)
    (he : ∀ z : MotionJet, M.source.onMotion z.val → L ((M.toOutput P z.val).2 k) = g z.val) :
    L ((M.toOutput P j).2 (k + 1)) = dg := by
  have hout := ((h.toOutput M hf).output k)
  have dl := L.hasFDerivAt.comp_hasDerivAt 0 hout
  refine dl.unique (hd.congr_of_eventuallyEq ?_)
  filter_upwards [hphys, h.onMotion M.source hj] with s hp hs
  exact he ⟨γ s, hp⟩ hs

end RigidBodyFlatness.M2
