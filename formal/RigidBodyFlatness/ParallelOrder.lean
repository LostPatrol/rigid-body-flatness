/- Pointwise equality for the minimum over all allowed flat charts, round9 §4 and §5.1. -/
module
public import RigidBodyFlatness.ParallelUpper
public import RigidBodyFlatness.OrderLower

@[expose] public section
noncomputable section
open scoped ContDiff Matrix.Norms.Elementwise
namespace RigidBodyFlatness

/-- A complete inverse of order m is also an inverse of any larger order on the identical domain. -/
theorem FlatChart.CompleteOrderLE.mono {P : Plant} {j : MotionJet} {C : FlatChart P j} {m n : ℕ}
    (hm : C.CompleteOrderLE m) (hle : m ≤ n) : C.CompleteOrderLE n := by
  obtain ⟨g, hg⟩ := hm
  refine ⟨g ∘ M2.freeCut m hle, fun y hy => ?_⟩
  exact ⟨(hg y hy).1.comp (freePrefix n y) (M2.smooth_freeCut m hle).contDiffAt, (hg y hy).2⟩

namespace M2

/-- For each parallel-thrust jet with nonzero signed center thrust, the minimum complete raw-input
inverse order is exactly four. The chart can depend on the jet. -/
theorem parallel_nonzero_order_eq_four (P : Plant) (j : MotionJet) (hC : P.coupling = 0)
    (hμ : centerThrust P j ≠ 0) : qMin P j = 4 := by
  obtain ⟨C, hC4⟩ := parallel_nonzero_order_upper P j hC hμ
  obtain ⟨q, D, hq, hD, hmin⟩ := qMin_spec (P := P) (j := j) ⟨C⟩
  have hu := hmin 4 C hC4
  have hl : ¬ q ≤ 3 := fun h => parallel_nonzero_order_lower P j D hC hμ (hD.mono h)
  have he : q = 4 := by omega
  rw [hq, he]
  rfl

end M2
end RigidBodyFlatness
