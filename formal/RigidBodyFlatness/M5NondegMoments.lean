/- Principal moments in the mass plane and the converse of the invariant planar inequality. -/
module
public import RigidBodyFlatness.M5NondegInertia
public import RigidBodyFlatness.M4Spectral
import Mathlib.Tactic

@[expose] public section
noncomputable section
open Matrix
open scoped Matrix.Norms.Elementwise
namespace RigidBodyFlatness.M5

/-- At least two independent principal inertias lie in the image of the mass second moment. -/
theorem exists_plane_moments (P : Plant) : ∃ l h, P.PlaneMoments l h := by
  obtain ⟨F⟩ := principal_frame P
  have ord (i j : Fin 3) (hn : i≠j) (hi : F.second i≠0) (hj : F.second j≠0)
      (hij : F.J i ≤ F.J j) : P.PlaneMoments (F.J i) (F.J j) := by
    have mem (k : Fin 3) (hk : F.second k≠0) : F.E.col k ∈ Set.range P.massMoment.mulVec := by
      refine ⟨(F.second k)⁻¹ • F.E.col k,?_⟩
      rw [mulVec_smul,F.second_eigen,smul_smul,inv_mul_cancel₀ hk,one_smul]
    have orth (k m : Fin 3) : F.E.col k ⬝ᵥ F.E.col m = (1:Mat3) k m :=
      congrFun (congrFun F.proper.1 k) m
    exact ⟨F.pos _,hij,F.E.col i,F.E.col j,mem i hi,mem j hj,by simpa using orth i i,
      by simpa using orth j j,by simpa [Matrix.one_apply,hn] using orth i j,F.eigen i,F.eigen j⟩
  have pair (i j : Fin 3) (hn : i≠j) (hi : F.second i≠0) (hj : F.second j≠0) : ∃ l h, P.PlaneMoments l h := by
    rcases le_total (F.J i) (F.J j) with le|le
    · exact ⟨_,_,ord i j hn hi hj le⟩
    · exact ⟨_,_,ord j i hn.symm hj hi le⟩
  have hab : 0<F.second 0 + F.second 1 := by dsimp [PrincipalFrame.second]; linarith only [F.pos 2]
  have hbc : 0<F.second 1 + F.second 2 := by dsimp [PrincipalFrame.second]; linarith only [F.pos 0]
  have hca : 0<F.second 2 + F.second 0 := by dsimp [PrincipalFrame.second]; linarith only [F.pos 1]
  by_cases h0 : F.second 0=0
  · rw [h0,zero_add] at hab; rw [h0,add_zero] at hca
    exact pair 1 2 (by decide) hab.ne' hca.ne'
  by_cases h1 : F.second 1=0
  · rw [h1,zero_add] at hbc
    exact pair 0 2 (by decide) h0 hbc.ne'
  exact pair 0 1 (by decide) h0 h1

/-- The coordinate determinant test implies the original harmonic-mean inequality, including equality. -/
theorem planar_spectral_converse {P : Plant} (F : M4.PlanarFrame P)
    (hi : 2*F.jxz^2 ≤ F.jz*(F.jx-F.jz)) : ∃ l h, P.PlaneMoments l h ∧
      P.axis ⬝ᵥ (P.inertia *ᵥ P.axis) ≤ 2*l*h/(l+h) := by
  obtain ⟨l,h,hm⟩ := exists_plane_moments P
  obtain ⟨ht,hd⟩ := F.spectral_invariants hm
  refine ⟨l,h,hm,?_⟩
  rw [F.axial_inertia,←ht,le_div_iff₀ F.sum_pos]
  nlinarith

/-- Failure of the original design in the skew planar family forces a wrong sign or a negative angular direction. -/
theorem planar_failure {P : Plant} (F : M4.PlanarFrame P) (β μ : ℝ) (hr : P.massMoment.rank=2)
    (ha : P.axis ∈ Set.range P.massMoment.mulVec) (hs : P.mass⁻¹ • (P.coupling*P.inertia)=β • hat P.axis)
    (hne : β≠0) (hm : 0<μ) (hf : ¬Geometric P μ) :
    0<β ∨ ∃ x z : ℝ, (1-F.δ)*x^2+4*F.ε*x*z+F.δ*z^2<0 := by
  rcases lt_or_gt_of_ne hne with hb|hb
  · have hg : F.jz*(F.jx-F.jz)<2*F.jxz^2 := lt_of_not_ge fun e =>
      hf ⟨hr,ha,planar_spectral_converse F e,β,hs,mul_neg_of_neg_of_pos hb hm⟩
    refine Or.inr ⟨F.δ,-2*F.ε,?_⟩
    have det : (1-F.δ)*F.δ-4*F.ε^2 = 2*(F.jz*(F.jx-F.jz)-2*F.jxz^2)/(F.jx+F.jz)^2 := by
      unfold M4.PlanarFrame.δ M4.PlanarFrame.ε; field_simp [F.sum_pos.ne']; ring
    have dn : (1-F.δ)*F.δ-4*F.ε^2<0 := by rw [det]; exact div_neg_of_neg_of_pos (by linarith) (sq_pos_of_pos F.sum_pos)
    nlinarith only [mul_neg_of_pos_of_neg F.δ_pos dn]
  · exact Or.inl hb

end RigidBodyFlatness.M5
