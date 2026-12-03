/- The actual order-four chart at each nonzero-thrust parallel physical jet, for either sign. -/
module
public import RigidBodyFlatness.ParallelSource
public import RigidBodyFlatness.ParallelTarget
public import RigidBodyFlatness.Statements

@[expose] public section
noncomputable section
namespace RigidBodyFlatness.M2

/-- Choose the acceleration sign at the reference time and retain it on an open cylinder. -/
def parallelChart (P : Plant) (j : MotionJet) (hC : P.coupling = 0) (hμ : centerThrust P j ≠ 0) :
    FlatChart P j := by
  let A := attitudePatch P.axis j.val.state.2.1 (axis_unit P) j.property
  let side := decide (0 < centerThrust P j)
  let M := parallelMaps P A side
  apply M.prolongFlatChart
  refine {
    at_reference := ⟨?_, A.reference_mem⟩
    forward_smooth := parallel_forward_smooth P A side
    inverse_smooth := parallel_inverse_smooth P A side
    forward_into := parallel_forward_into P A side hC
    inverse_into := parallel_inverse_into P A side
    physical := parallel_physical P A side
    dynamics := parallel_dynamics P A side hC
    motion_zero := parallel_motion_zero P A side hC
    output_zero := parallel_output_zero P A side }
  change OnSide side (centerThrust P j)
  by_cases hp : 0 < centerThrust P j
  · simp [OnSide, side, hp]
  · have hn : centerThrust P j < 0 := lt_of_le_of_ne (le_of_not_gt hp) hμ
    simp [OnSide, side, hp, hn]

/-- Position and one local spin coordinate give a fourth-order complete inverse on the original plant. -/
theorem parallel_nonzero_order_upper (P : Plant) (j : MotionJet) (hC : P.coupling = 0)
    (hμ : centerThrust P j ≠ 0) : ∃ C : FlatChart P j, C.CompleteOrderLE 4 :=
  ⟨parallelChart P j hC hμ, (parallelChart P j hC hμ).completeOrderLE_inverseLevel⟩

end RigidBodyFlatness.M2
