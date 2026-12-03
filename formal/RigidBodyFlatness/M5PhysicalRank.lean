/- Rank and range of the physical mass second moment, including the semidefinite boundary. -/
module
public import RigidBodyFlatness.M5NondegMoments
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace RigidBodyFlatness.M5
open Matrix
open scoped Matrix.Norms.Elementwise

/-- Two orthogonal principal directions in the physical range exclude ranks zero and one. -/
theorem mass_rank_ge_two (P : Plant) : 2 ≤ P.massMoment.rank := by
  obtain ⟨_,_,_,_,v,w,hv,hw,hvv,hww,hvw,_,_⟩ := exists_plane_moments P
  let S := P.massMoment.mulVecLin.range
  let x : S := ⟨v,hv⟩
  let y : S := ⟨w,hw⟩
  have li : LinearIndependent ℝ ![x,y] := by
    apply LinearIndependent.pair_iff.mpr
    intro s t h
    have e : s • v + t • w = 0 := congrArg (fun z : S => (z : V3)) h
    have left := congrArg (v ⬝ᵥ ·) e
    have right := congrArg (w ⬝ᵥ ·) e
    simp only [dotProduct_add,dotProduct_smul,hvv,hww,hvw,dotProduct_comm w v,smul_eq_mul,
      mul_one,mul_zero,add_zero,zero_add,dotProduct_zero] at left right
    exact ⟨left,right⟩
  exact (show Fintype.card (Fin 2) ≤ Module.finrank ℝ S from li.fintype_card_le_finrank)

/-- A semidefinite physical second moment that is not positive definite has rank exactly two. -/
theorem mass_rank_two {P : Plant} (hp : P.massMoment.PosSemidef) (hn : ¬ P.massMoment.PosDef) :
    P.massMoment.rank=2 := by
  have full : P.massMoment.rank ≠ 3 := fun h => hn (hp.posDef_iff_isUnit.mpr
    (mulVec_surjective_iff_isUnit.mp (mulVec_surjective_iff_rank_eq_card.mpr (by simpa using h))))
  have upper := P.massMoment.rank_le_height
  have lower := mass_rank_ge_two P
  omega

/-- Orthogonality to the full mass kernel realizes a vector as an actual second-moment image. -/
theorem mass_mem_range {P : Plant} {a : V3} (h : ∀ v : V3, P.massMoment *ᵥ v=0 → a ⬝ᵥ v=0) :
    a ∈ Set.range P.massMoment.mulVec := by
  obtain ⟨F⟩ := principal_frame P
  let c (i : Fin 3) := F.E.col i ⬝ᵥ a
  have he : (∑ i, c i • F.E.col i) = a := by
    calc
      _ = F.E *ᵥ (F.Eᵀ *ᵥ a) := by
        ext j; simp [c,Matrix.col,mulVec,dotProduct,Finset.sum_apply,mul_comm]
      _ = a := by
        have e : F.E * F.Eᵀ = 1 := (M2.rotation_transpose F.proper).1
        rw [mulVec_mulVec,e,one_mulVec]
  refine ⟨∑ i, (c i / F.second i) • F.E.col i,?_⟩
  rw [mulVec_sum,←he]
  apply Finset.sum_congr rfl
  intro i _
  rw [mulVec_smul,F.second_eigen,smul_smul]
  by_cases hz : F.second i=0
  · have h0 := h (F.E.col i) (by simp [F.second_eigen,hz])
    have hc : c i=0 := (dotProduct_comm _ _).trans h0
    simp [hc]
  · rw [div_mul_cancel₀ _ hz]

end RigidBodyFlatness.M5
