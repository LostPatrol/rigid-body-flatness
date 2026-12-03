/- Stability of an actual full-axis minor under finite-prefix analytic realization. -/
module
public import RigidBodyFlatness.M6Realization
public import RigidBodyFlatness.M3Selection
public import RigidBodyFlatness.M3LocalMaps
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace RigidBodyFlatness.M6
open Matrix Submodule Set
open scoped Matrix.Norms.Elementwise

/-- Invertibility of one six-column minor forces the rank of the entire physical axis family to be six. -/
theorem axisRank_of_minor (P : Plant) (j : MotionJet) (s : Fin 6 → ℕ)
    (hd : (M3.axisMinor P j s).det ≠ 0) : axisRank P j = 6 := by
  let col (k : ℕ) := axisColumn P k (motionPrefix k j.val)
  let W := span ℝ (range col)
  let v (i : Fin 6) : W := ⟨col (s i), subset_span ⟨s i,rfl⟩⟩
  have hi := Matrix.linearIndependent_col_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hd))
  have hv : LinearIndependent ℝ v :=
    LinearIndependent.of_comp (M3.translationCoords.toLinearMap.comp W.subtype) hi
  have lower : 6 ≤ Module.finrank ℝ W := by simpa using hv.fintype_card_le_finrank
  have upper := W.finrank_le
  have dim : Module.finrank ℝ (V3 × V3) = 6 := by simp [V3,Module.finrank_prod]
  exact le_antisymm (upper.trans dim.le) lower

/-- All raw data used by one nonsingular minor can be retained on a genuine analytic motion. -/
theorem analytic_axis_prefix (P : Plant) (j : MotionJet) (n : ℕ) (ha : axisRank P j = 6) :
    ∃ z : MotionJet, motionPrefix n z.val = motionPrefix n j.val ∧ AnalyticAtJet P z ∧ axisRank P z = 6 := by
  obtain ⟨k,s,hs,hd⟩ := M3.axisRank_six_select P j ha
  obtain ⟨z,hz,hA⟩ := analytic_same_prefix P j (max n k)
  refine ⟨z,M3.motionPrefix_eq_of_le (le_max_left _ _) hz,hA,axisRank_of_minor P z s ?_⟩
  have eq : M3.axisMinor P z s = M3.axisMinor P j s := by
    ext a b
    exact congrArg (fun d => M3.translationCoords (axisColumn P (s b) d) a)
      (M3.motionPrefix_eq_of_le ((hs b).trans (le_max_right n k)) hz)
  rwa [eq]

end RigidBodyFlatness.M6
