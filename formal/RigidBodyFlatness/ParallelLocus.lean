/- The round9 parallel-thrust flat locus for the original physical motion jet, Theorem 1. -/
module
public import RigidBodyFlatness.M3AxisChart
public import RigidBodyFlatness.M3HeightChart
public import RigidBodyFlatness.M3Certificate
public import RigidBodyFlatness.M3Rank
public import RigidBodyFlatness.M3CompletionAxis

@[expose] public section
namespace RigidBodyFlatness.M3

/-- The two nonlinear constructions and the arbitrary-chart obstruction characterize the flat jets. -/
theorem parallel_flat_iff (P : Plant) (j : MotionJet) (hC : P.coupling = 0) :
    FlatAt P j ↔ axisRank P j = 6 ∨ FiniteThrustOrder P j :=
  ⟨parallel_flat_axis_or_finite P j hC, fun h => h.elim (axis_flat P j) (height_flat P j hC)⟩

/-- The parallel-thrust theorem quantifies over the original plants and all their physical jets. -/
theorem parallel_flat_locus (P : Plant) (j : MotionJet) (hC : P.coupling = 0) :
    (FlatAt P j ↔ FullFormalRank P j) ∧
    (FullFormalRank P j ↔ axisRank P j = 6 ∨ FiniteThrustOrder P j) :=
  ⟨(parallel_flat_iff P j hC).trans (fullFormalRank_iff P j hC).symm, fullFormalRank_iff P j hC⟩

/-- This inhabits the precise three-way proposition originally registered in M1. -/
theorem parallelStatement : ParallelStatement := parallel_flat_locus

end RigidBodyFlatness.M3
