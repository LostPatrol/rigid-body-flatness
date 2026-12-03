/- From flat jets of unbounded finite order on a signed slice to its infinite supremum. -/
module
public import RigidBodyFlatness.M5Results
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace RigidBodyFlatness.M6

/-- Each individual flat jet has an attained, finite minimum over all complete inverses. -/
theorem flat_qMin_lt_top (P : Plant) (j : MotionJet) (hf : FlatAt P j) : qMin P j < ⊤ := by
  obtain ⟨q,_,he,_⟩ := qMin_spec hf
  rw [he]
  exact WithTop.coe_lt_top _

/-- Every prescribed finite threshold is exceeded on the same signed slice as the reference. -/
theorem slice_of_locallyUnbounded (P : Plant) (j : MotionJet) (h : LocallyUnbounded P j) (n : ℕ) :
    ∃ z : MotionJet, FlatAt P z ∧ centerThrust P z = centerThrust P j ∧
      (n : WithTop ℕ) < qMin P z ∧ qMin P z < ⊤ := by
  let U : Cylinder MotionLevel := ⟨0,Set.univ,isOpen_univ⟩
  obtain ⟨z,_,hf,hμ,hq⟩ := h U (Set.mem_univ _) n
  exact ⟨z,hf,hμ,hq,flat_qMin_lt_top P z hf⟩

/-- A single locally unbounded jet on a thrust slice forces the supremum over its flat jets to be top. -/
theorem worstOrder_of_locallyUnbounded (P : Plant) (j : MotionJet) (h : LocallyUnbounded P j) :
    worstOrder P (centerThrust P j) = ⊤ := by
  apply WithTop.eq_top_iff_forall_gt.mpr
  intro n
  obtain ⟨z,hf,hμ,hq,_⟩ := slice_of_locallyUnbounded P j h n
  exact hq.trans_le (le_iSup (fun w : {w : MotionJet // FlatAt P w ∧ centerThrust P w = centerThrust P j} =>
    qMin P w.val) ⟨z,hf,hμ⟩)

end RigidBodyFlatness.M6
