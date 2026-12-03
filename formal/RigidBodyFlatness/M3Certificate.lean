/- Extract an actual nonzero affine adjoint from rank loss of the original infinite axis column family. -/
module
public import RigidBodyFlatness.M3Necessary
public import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace RigidBodyFlatness.M3
open Matrix Submodule Set

/-- Ordinary coordinate dot products represent every linear functional on the inertial translation space. -/
private theorem dot_dual (L : V3 →ₗ[ℝ] ℝ) (v : V3) :
    (fun i => L (Pi.single i 1)) ⬝ᵥ v = L v := by
  calc
    _ = ∑ i, L (v i • (Pi.single i 1 : V3)) := by
      apply Finset.sum_congr rfl
      intro i _
      simp [mul_comm]
    _ = L (∑ i, v i • (Pi.single i 1 : V3)) := (map_sum L _ _).symm
    _ = L v := by
      apply congrArg L
      ext k
      simp [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, mul_ite]

/-- A strict axis-rank deficit supplies both affine covector coefficients at the given physical
jet; the Taylor annihilation and their nontriviality are conclusions. -/
theorem exists_affine_of_axisRank_lt (P : Plant) (j : MotionJet) (hr : axisRank P j < 6) :
    ∃ x v : V3, (x,v) ≠ (0,0) ∧ affineSignal x v (axisSeries P j.val) = 0 := by
  let W := span ℝ (range fun k => axisColumn P k (motionPrefix k j.val))
  have hn : W ≠ ⊤ := by
    intro ht
    change Module.finrank ℝ W < 6 at hr
    have e := congrArg (fun U : Submodule ℝ (V3 × V3) => Module.finrank ℝ U) ht
    exact (Nat.ne_of_lt hr) (e.trans (by simp [V3,Module.finrank_prod]))
  obtain ⟨L,hL,hker⟩ := W.exists_dual_map_eq_bot_of_lt_top hn.lt_top inferInstance
  let p := L.comp (LinearMap.inl ℝ V3 V3)
  let d := L.comp (LinearMap.inr ℝ V3 V3)
  let x : V3 := fun i => d (Pi.single i 1)
  let v : V3 := -fun i => p (Pi.single i 1)
  have represent (w : V3 × V3) : x ⬝ᵥ w.2 - v ⬝ᵥ w.1 = L w := by
    rw [show v = -fun i => p (Pi.single i 1) by rfl,neg_dotProduct, sub_neg_eq_add,
      dot_dual d, dot_dual p]
    exact (map_add L (0,w.2) (w.1,0)).symm.trans (congrArg L (by simp))
  refine ⟨x,v,?_,(axis_affine_zero_iff P j.val x v).mpr fun k => ?_⟩
  · intro h
    apply hL
    apply LinearMap.ext
    intro w
    change L w = 0
    rw [← represent,show x = 0 from congrArg Prod.fst h,show v = 0 from congrArg Prod.snd h]
    simp
  · rw [represent]
    have hm : L (axisColumn P k (motionPrefix k j.val)) ∈ W.map L :=
      ⟨_,subset_span ⟨k,rfl⟩,rfl⟩
    rw [hker] at hm
    exact hm

/-- The obstruction can be exhibited as an actual nonzero affine first integral and simultaneously
rules out every local flat chart, including smooth histories with a formally zero thrust. -/
theorem singular_with_affine_witness (P : Plant) (j : MotionJet) (hC : P.coupling = 0)
    (hr : axisRank P j < 6) (hz : ∀ k, P.thrust (j.val.rotor k) = 0) :
    ∃ x v : V3, (x,v) ≠ (0,0) ∧ affineSignal x v (axisSeries P j.val) = 0 ∧ ¬ FlatAt P j := by
  obtain ⟨x,v,hn,h⟩ := exists_affine_of_axisRank_lt P j hr
  exact ⟨x,v,hn,h,parallel_affine_certificate_singular P j hC hz x v hn h⟩

end RigidBodyFlatness.M3
