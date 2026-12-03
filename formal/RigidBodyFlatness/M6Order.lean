/- Finite-prefix necessary rank and covector obstruction for arbitrary orders of complete flat inverses. -/
module
public import RigidBodyFlatness.M6OrderDescent
import all RigidBodyFlatness.M3Necessary
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace RigidBodyFlatness.M6
open Filter M3 M3.Necessary M5
open scoped Topology ContDiff Matrix.Norms.Elementwise

/-- Span of the four original physical columns of orders strictly below L, including the empty prefix. -/
def prefixSpan (P : Plant) (j : MotionJet) (L : ℕ) : Submodule ℝ Variation :=
  Submodule.span ℝ (Set.range fun p : Fin L × Fin 4 => varColumn P p.2 p.1.val (motionPrefix p.1.val j.val))

/-- Any genuine inverse of complete order at most L forces the first L raw column layers to span.
The displayed representative of the chart itself may have a larger arity. -/
theorem completeOrder_prefixSpan (P : Plant) (j : MotionJet) (L : ℕ) (C : FlatChart P j)
    (h : C.CompleteOrderLE L) : prefixSpan P j L = ⊤ := by
  let y := C.toChartMaps.toOutput P j.val
  let q := C.inverseLevel
  let f := fun v => (C.inverse v).1
  let W := prefixSpan P j L
  let T := tangentLinear j.val.state
  have hy := C.forward_into j C.at_reference
  have recover : C.toChartMaps.toMotion y = j.val := C.recover_motion j C.at_reference
  have inc (l : ℕ) : Submodule.span ℝ (Set.range fun p : Fin (L-l) × Fin 4 =>
      chartCol C p.1.val p.2 y) ≤ W.map T := by
    apply Submodule.span_le.mpr
    rintro _ ⟨p,rfl⟩
    have hk : p.1.val<L := lt_of_lt_of_le p.1.isLt (Nat.sub_le _ _)
    refine ⟨varColumn P p.2 p.1.val (motionPrefix p.1.val j.val),
      Submodule.subset_span ⟨(⟨p.1.val,hk⟩,p.2),rfl⟩,?_⟩
    simp [chartCol,T,tangentLinear,recover]
  have slot_mem (i : Fin (q+1)) (u : Four) : fderiv ℝ f (freePrefix q y) (slot q i.val u) ∈ W.map T := by
    have hi := inc i.val (chart_slot_weighted C h hy i.val u).value
    change vert i.val u (fun z => f (freePrefix q z)) y ∈ _ at hi
    rwa [vert_rep q i.val u f y ((C.inverse_smooth y hy).fst.differentiableAt (by simp))] at hi
  apply top_unique
  intro v _
  obtain ⟨d,hd,he⟩ := state_variations_surjective C v
  change fderiv ℝ f (freePrefix q y) d = T v at he
  have hm : T v ∈ W.map T := by
    rw [←he,M3.sum_slots q d hd,map_sum]
    exact (W.map T).sum_mem fun i _ => slot_mem i (d.2 i)
  obtain ⟨w,hw,e⟩ := hm
  exact (tangent_injective j e) ▸ hw

/-- A surviving covector on the first L layers excludes every complete inverse of order at most L. -/
theorem covector_not_completeOrder (P : Plant) (j : MotionJet) (L : ℕ) (A : Variation →ₗ[ℝ] ℝ)
    (hn : A≠0) (hz : ∀ k<L, ∀ i, A (varColumn P i k (motionPrefix k j.val))=0) (C : FlatChart P j) :
    ¬C.CompleteOrderLE L := by
  intro h
  have inc : prefixSpan P j L ≤ A.ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨p,rfl⟩
    exact hz _ p.1.isLt _
  rw [completeOrder_prefixSpan P j L C h] at inc
  exact hn (LinearMap.ext fun v => inc (show v ∈ (⊤ : Submodule ℝ Variation) from Submodule.mem_top))

/-- On the flat locus the obstruction is a strict bound on the minimum over all complete inverses. -/
theorem covector_lt_qMin (P : Plant) (j : MotionJet) (L : ℕ) (A : Variation →ₗ[ℝ] ℝ)
    (hn : A≠0) (hz : ∀ k<L, ∀ i, A (varColumn P i k (motionPrefix k j.val))=0) (hf : FlatAt P j) :
    (L : WithTop ℕ)<qMin P j := by
  obtain ⟨q,C,he,ho,_⟩ := qMin_spec hf
  rw [he]
  have hL : L<q := lt_of_not_ge fun le =>
    covector_not_completeOrder P j q A hn (fun k hk => hz k (lt_of_lt_of_le hk le)) C ho
  exact_mod_cast hL

end RigidBodyFlatness.M6
