/- Round9 Theorem 3: the two finite signed-slice suprema, the infinite branch and unrestricted local unboundedness. -/
module
public import RigidBodyFlatness.M6Local
public import RigidBodyFlatness.M6Supremum
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace RigidBodyFlatness.M6
open scoped Classical

/-- On every failed physical design slice, the analytic rank-deficient witness has the specified signed thrust. -/
theorem worstOrder_infinite (P : Plant) (hp : P.massMoment.PosSemidef) (μ : ℝ) (hμ : μ ≠ 0)
    (failed : ¬ (P.force.rank = 1 ∨ Geometric P μ)) : worstOrder P μ = ⊤ := by
  obtain ⟨j,he,_,_,hr,_⟩ := M5.signed_failure_certificate P hp μ hμ failed
  rw [← he]
  exact worstOrder_of_locallyUnbounded P j (locally_unbounded P j hr)

/-- The supremum over all flat jets at a prescribed nonzero thrust, for every physical design. -/
theorem signed_slice_order (P : Plant) (hp : P.massMoment.PosSemidef) (μ : ℝ) (hμ : μ ≠ 0) :
    worstOrder P μ = if P.force.rank = 1 then 4 else if Geometric P μ then 5 else ⊤ := by
  classical
  by_cases hr : P.force.rank = 1
  · simpa [hr] using M4.worstOrder_four P μ hμ hr
  by_cases hg : Geometric P μ
  · simpa [hr,hg] using M4.worstOrder_five P μ hg
  · simpa [hr,hg] using worstOrder_infinite P hp μ hμ (by simp [hr,hg])

/-- The exact two scopes of cor:order as registered in M1. -/
theorem optimal_inverse_orders : OptimalOrderStatement :=
  ⟨signed_slice_order,locally_unbounded⟩

end RigidBodyFlatness.M6
