/- Reproduce Theorem 1, its two physical chart constructions and the boundary-case checks. -/
module
import RigidBodyFlatness
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Tactic

-- Original axis and variational columns, and loss of rank.
#check RigidBodyFlatness.M3.variational_rhs_fderiv
#print axioms RigidBodyFlatness.M3.variational_rhs_fderiv
#check RigidBodyFlatness.M3.affine_columns
#check RigidBodyFlatness.M3.axis_affine_zero_iff
#check RigidBodyFlatness.M3.exists_affine_of_axisRank_lt
#check RigidBodyFlatness.M3.varColumn_at
#check RigidBodyFlatness.M3.fullFormalRank_iff
#print axioms RigidBodyFlatness.M3.affine_columns
#print axioms RigidBodyFlatness.M3.axis_affine_zero_iff
#print axioms RigidBodyFlatness.M3.exists_affine_of_axisRank_lt
#print axioms RigidBodyFlatness.M3.varColumn_at
#print axioms RigidBodyFlatness.M3.fullFormalRank_iff

-- Finite prefixes, differential right inverse, lifted chain and observation of its kernel.
#check RigidBodyFlatness.M3.axisRank_six_select
#check RigidBodyFlatness.M3Completion.rightInverse_spec
#check RigidBodyFlatness.M3Completion.word_solves
#check RigidBodyFlatness.M3Completion.word_recovers
#check RigidBodyFlatness.M3Completion.injection_identity
#check RigidBodyFlatness.M3Completion.observe_read
#check RigidBodyFlatness.M3Completion.read_observe
#check RigidBodyFlatness.M3Completion.completionGerm
#check RigidBodyFlatness.M3.AxisChart.fullAxisCompletion
#print axioms RigidBodyFlatness.M3.axisRank_six_select
#print axioms RigidBodyFlatness.M3Completion.rightInverse_spec
#print axioms RigidBodyFlatness.M3Completion.word_solves
#print axioms RigidBodyFlatness.M3Completion.word_recovers
#print axioms RigidBodyFlatness.M3Completion.injection_identity
#print axioms RigidBodyFlatness.M3Completion.observe_read
#print axioms RigidBodyFlatness.M3Completion.read_observe
#print axioms RigidBodyFlatness.M3Completion.completionGerm
#print axioms RigidBodyFlatness.M3.AxisChart.fullAxisCompletion

-- Physical height determinant and reconstruction on both sides of the local chart.
#check RigidBodyFlatness.M3.heightFour_det
#check RigidBodyFlatness.M3.heightFour_physical
#check RigidBodyFlatness.M3.HeightChart.source_pivot
#check RigidBodyFlatness.M3.flat_of_local_maps
#print axioms RigidBodyFlatness.M3.heightFour_det
#print axioms RigidBodyFlatness.M3.heightFour_physical
#print axioms RigidBodyFlatness.M3.HeightChart.source_pivot
#print axioms RigidBodyFlatness.M3.flat_of_local_maps

-- The arbitrary-chart obstruction holds at formally zero signed thrust.
#check RigidBodyFlatness.M3.parallel_flat_zero_full_axisSpan
#check RigidBodyFlatness.M3.parallel_affine_certificate_singular
#check RigidBodyFlatness.M3.parallel_rank_deficit_singular
#check RigidBodyFlatness.M3.singular_with_affine_witness
#print axioms RigidBodyFlatness.M3.parallel_flat_zero_full_axisSpan
#print axioms RigidBodyFlatness.M3.parallel_affine_certificate_singular
#print axioms RigidBodyFlatness.M3.parallel_rank_deficit_singular
#print axioms RigidBodyFlatness.M3.singular_with_affine_witness

-- Two-sided algebraic substitutions underlying the explicit four-output charts.
#check RigidBodyFlatness.M3.AxisChart.right_spec
#check RigidBodyFlatness.M3.AxisChart.decode_solves
#check RigidBodyFlatness.M3.AxisChart.decode_encode
#check RigidBodyFlatness.M3.AxisChart.encode_decode
#check RigidBodyFlatness.M3.HeightChart.decode_solves
#check RigidBodyFlatness.M3.HeightChart.decode_encode
#check RigidBodyFlatness.M3.HeightChart.encode_decode
#print axioms RigidBodyFlatness.M3.AxisChart.right_spec
#print axioms RigidBodyFlatness.M3.AxisChart.decode_solves
#print axioms RigidBodyFlatness.M3.AxisChart.decode_encode
#print axioms RigidBodyFlatness.M3.AxisChart.encode_decode
#print axioms RigidBodyFlatness.M3.HeightChart.decode_solves
#print axioms RigidBodyFlatness.M3.HeightChart.decode_encode
#print axioms RigidBodyFlatness.M3.HeightChart.encode_decode

-- Physical charts, both directions of the flat-locus theorem, and the original M1 proposition.
#check RigidBodyFlatness.M3.axis_flat
#check RigidBodyFlatness.M3.height_flat
#check RigidBodyFlatness.M3.parallel_flat_axis_or_finite
#check RigidBodyFlatness.M3.parallel_flat_iff
#check RigidBodyFlatness.M3.parallel_flat_locus
#check RigidBodyFlatness.M3.parallelStatement
#print axioms RigidBodyFlatness.M3.axis_flat
#print axioms RigidBodyFlatness.M3.height_flat
#print axioms RigidBodyFlatness.M3.parallel_flat_axis_or_finite
#print axioms RigidBodyFlatness.M3.parallel_flat_iff
#print axioms RigidBodyFlatness.M3.parallel_flat_locus
#print axioms RigidBodyFlatness.M3.parallelStatement

-- Expand the fixed M1 proposition as well as checking its proof.
#print RigidBodyFlatness.ParallelStatement

open RigidBodyFlatness Matrix
open scoped Matrix.Norms.Elementwise ContDiff
noncomputable section

-- Test a six-column family for which every consecutive six-column window is singular.
example : ∃ c : ℕ → Fin 6 → ℝ,
    (Matrix.of fun a b : Fin 6 => c (2*b.val) a).det ≠ 0 ∧
    ∀ start : ℕ, (Matrix.of fun a b : Fin 6 => c (start+b.val) a).det = 0 := by
  let c := fun k (i : Fin 6) => if k = 2*i.val then (1 : ℝ) else 0
  have I : (Matrix.of fun a b : Fin 6 => c (2*b.val) a) = 1 := by
    ext a b
    change (if 2*b.val = 2*a.val then (1 : ℝ) else 0) = _
    by_cases h : a = b
    · subst b; simp
    · rw [ite_eq_right (by intro e; apply h; exact Fin.ext (by omega))]
      simp [h]
  refine ⟨c,by rw [I,Matrix.det_one]; exact one_ne_zero,fun start => ?_⟩
  by_cases h : start % 2 = 0
  · apply Matrix.det_eq_zero_of_column_eq_zero (1 : Fin 6)
    intro a
    change (if start + 1 = 2*a.val then (1 : ℝ) else 0) = 0
    rw [ite_eq_right (by omega)]
  · apply Matrix.det_eq_zero_of_column_eq_zero (0 : Fin 6)
    intro a
    change (if start + 0 = 2*a.val then (1 : ℝ) else 0) = 0
    rw [ite_eq_right (by omega)]

-- A smooth scalar thrust can have every Taylor derivative zero and be positive immediately to the right.
example : ∃ μ : ℝ → ℝ, ContDiff ℝ ∞ μ ∧ (∀ k, iteratedDeriv k μ 0 = 0) ∧
    ∀ t, 0 < t → 0 < μ t := by
  refine ⟨expNegInvGlue,expNegInvGlue.contDiff,?_,fun _ => expNegInvGlue.pos_of_pos⟩
  have h (n : ℕ) : ∃ p : Polynomial ℝ, iteratedDeriv n expNegInvGlue =
      fun t => p.eval t⁻¹ * expNegInvGlue t := by
    induction n with
    | zero => exact ⟨1,by simp⟩
    | succ n ih =>
      obtain ⟨p,hp⟩ := ih
      refine ⟨Polynomial.X ^ 2 * (p - Polynomial.derivative p),?_⟩
      rw [iteratedDeriv_succ,hp]
      exact funext fun x => (expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul p x).deriv
  intro k
  obtain ⟨p,hp⟩ := h k
  simp [hp,expNegInvGlue.zero]

-- Every prescribed finite vanishing order is realized in actual raw-rotor coordinates.
-- In particular k = 1 is the signed crossing with scalar thrust germ t ↦ t.
example (P : Plant) (j : MotionJet) (hC : P.coupling = 0) (k : ℕ) :
    ∃ z : MotionJet, z.val.state = j.val.state ∧
      (∀ l, P.thrust (z.val.rotor l) = if l = k then 1 else 0) ∧ FlatAt P z := by
  let u : Four := (M2.controlEquiv P).symm (1,0)
  have hu : P.thrust u = 1 := congrArg Prod.fst ((M2.controlEquiv P).apply_symm_apply (1,0))
  let z : MotionJet := ⟨{j.val with rotor := fun l => if l = k then u else 0}, j.property⟩
  have hz (l : ℕ) : P.thrust (z.val.rotor l) = if l = k then 1 else 0 := by
    by_cases h : l = k
    · simpa [z,h] using hu
    · simp [z,h,Plant.thrust]
  refine ⟨z,rfl,hz,M3.height_flat P z hC ⟨k,?_⟩⟩
  simp [hz]

-- Any such scalar profile, matched to the derivatives of the actual rotors, gives the obstruction.
example (P : Plant) (j : MotionJet) (hC : P.coupling = 0) (hr : axisRank P j < 6)
    (μ : ℝ → ℝ) (hμ : ∀ k, iteratedDeriv k μ 0 = 0)
    (hrho : ∀ k, P.thrust (j.val.rotor k) = iteratedDeriv k μ 0) : ¬FlatAt P j :=
  M3.parallel_rank_deficit_singular P j hC hr (fun k => (hrho k).trans (hμ k))
