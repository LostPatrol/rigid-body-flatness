/- The signed thrust/torque allocation and the parallel-force identity from the raw plant. -/
module
public import RigidBodyFlatness.Model
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic

@[expose] public section
noncomputable section

open Matrix
open scoped Matrix.Norms.Elementwise ContDiff

namespace RigidBodyFlatness.M2

/-- Euclidean length in the physical orthonormal three-frame. -/
def length3 (v : V3) : ℝ := Real.sqrt (dotProduct v v)

/-- The physical length of a nonzero vector is positive. -/
theorem length3_pos {v : V3} (hv : v ≠ 0) : 0 < length3 v := by
  apply Real.sqrt_pos.2
  exact lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg (v i))
    (Ne.symm (mt dotProduct_self_eq_zero.mp hv))

/-- Normalization gives a Euclidean unit vector. -/
theorem normalize_unit {v : V3} (hv : v ≠ 0) :
    dotProduct ((length3 v)⁻¹ • v) ((length3 v)⁻¹ • v) = 1 := by
  have h := (length3_pos hv).ne'
  have hs : length3 v ^ 2 = dotProduct v v := Real.sq_sqrt (Finset.sum_nonneg fun i _ => mul_self_nonneg (v i))
  rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← hs]
  field_simp

/-- A physical attitude preserves the body scalar product. -/
theorem rotation_dot {R : Mat3} (hR : ProperRotation R) (v w : V3) :
    dotProduct (R.mulVec v) (R.mulVec w) = dotProduct v w := by
  rw [← dotProduct_transpose_mulVec, mulVec_mulVec, hR.1, one_mulVec]
  exact dotProduct_comm _ _

/-- The torque-free direction produces a nonzero raw force by wrench injectivity. -/
private theorem kernel_force_ne (P : Plant) : P.force.mulVec P.kernelDirection ≠ 0 := by
  intro h
  apply P.kernel_ne
  apply P.wrench_injective
  simp [h, P.kernel_moment]

/-- The oriented thrust axis in the model has unit physical length. -/
theorem axis_unit (P : Plant) : dotProduct P.axis P.axis = 1 :=
  normalize_unit (kernel_force_ne P)

/-- The nonzero torque-free force is its positive length times the oriented axis. -/
private theorem force_kernel_eq (P : Plant) :
    P.force.mulVec P.kernelDirection = length3 (P.force.mulVec P.kernelDirection) • P.axis := by
  change _ = _ • ((length3 _)⁻¹ • _)
  rw [smul_smul, mul_inv_cancel₀ (length3_pos (kernel_force_ne P)).ne', one_smul]

/-- Every torque-free raw rotor direction is a multiple of the chosen kernel generator. -/
private theorem kernel_multiple (P : Plant) {u : Four} (hu : P.moment.mulVec u = 0) :
    ∃ c : ℝ, c • P.kernelDirection = u := by
  let K := P.moment.mulVecLin.ker
  have hdim := P.moment.mulVecLin.finrank_range_add_finrank_ker
  change P.moment.rank + Module.finrank ℝ K = Module.finrank ℝ Four at hdim
  have hK : Module.finrank ℝ K = 1 := by
    simp [P.moment_rank, Four] at hdim
    omega
  let e : K := ⟨P.kernelDirection, P.kernel_moment⟩
  have he : e ≠ 0 := fun h => P.kernel_ne (congrArg Subtype.val h)
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_ne_zero' e he).mp hK (⟨u, hu⟩ : K)
  exact ⟨c, congrArg Subtype.val hc⟩

/-- Linear map from the original rotor vector to thrust per mass and body torque. -/
def controlMap (P : Plant) : Four →ₗ[ℝ] ℝ × V3 where
  toFun u := (P.thrust u, P.moment.mulVec u)
  map_add' u v := by simp [Plant.thrust, mulVec_add, dotProduct_add, add_div]
  map_smul' c u := by
    simp [Plant.thrust, mulVec_smul, dotProduct_smul, smul_eq_mul, mul_div_assoc]

/-- Zero torque leaves only the kernel direction, which has strictly nonzero thrust. -/
theorem controlMap_injective (P : Plant) : Function.Injective (controlMap P) := by
  apply (LinearMap.ker_eq_bot).mp
  apply LinearMap.ker_eq_bot'.2
  intro u hu
  have hb : P.moment.mulVec u = 0 := congrArg Prod.snd hu
  have hm : P.thrust u = 0 := congrArg Prod.fst hu
  obtain ⟨c, rfl⟩ := kernel_multiple P hb
  have hf := force_kernel_eq P
  rw [Plant.thrust, mulVec_smul, dotProduct_smul, hf, dotProduct_smul, axis_unit] at hm
  simp only [smul_eq_mul, mul_one, div_eq_zero_iff] at hm
  rcases hm with h | h
  · rcases mul_eq_zero.mp h with hc | hl
    · simp [hc]
    · exact ((length3_pos (kernel_force_ne P)).ne' hl).elim
  · exact (P.mass_pos.ne' h).elim

/-- Raw allocation is a continuous linear equivalence, including either sign of thrust. -/
def controlEquiv (P : Plant) : Four ≃L[ℝ] ℝ × V3 :=
  ((controlMap P).linearEquivOfInjective (controlMap_injective P)
    (by simp [Four, V3, Module.finrank_prod])).toContinuousLinearEquiv

/-- Components of the signed allocation before inversion. -/
@[simp] theorem controlEquiv_apply (P : Plant) (u : Four) :
    controlEquiv P u = (P.thrust u, P.moment.mulVec u) := rfl

/-- The raw force splits into its axial component and the transverse torque coupling. -/
theorem force_split (P : Plant) (u : Four) :
    P.force.mulVec u = (P.mass * P.thrust u) • P.axis + P.coupling.mulVec (P.moment.mulVec u) := by
  let B := P.moment
  let G := B * B.transpose
  have hG : IsUnit G.det := by
    apply (isUnit_iff_isUnit_det G).mp
    apply mulVec_surjective_iff_isUnit.mp
    apply mulVec_surjective_iff_rank_eq_card.mpr
    simpa [G, B, rank_self_mul_transpose] using P.moment_rank
  let r := B.transpose.mulVec (G⁻¹.mulVec (B.mulVec u))
  have hr : B.mulVec r = B.mulVec u := by
    change B.mulVec (B.transpose.mulVec (G⁻¹.mulVec _)) = _
    rw [mulVec_mulVec]; change G.mulVec (G⁻¹.mulVec _) = _
    rw [mulVec_mulVec, mul_nonsing_inv G hG, one_mulVec]
  obtain ⟨c, hc⟩ := kernel_multiple P (u := u-r) (by change B.mulVec (u-r) = 0; simp [mulVec_sub, hr])
  let proj : Mat3 := 1 - vecMulVec P.axis P.axis
  have haxis : proj.mulVec P.axis = 0 := by
    simp [proj, sub_mulVec, vecMulVec_mulVec, axis_unit]
  have hk : proj.mulVec (P.force.mulVec (u - r)) = 0 := by
    rw [← hc, mulVec_smul, force_kernel_eq P, mulVec_smul, mulVec_smul, haxis, smul_zero, smul_zero]
  have he : proj.mulVec (P.force.mulVec u) = P.coupling.mulVec (P.moment.mulVec u) := by
    rw [mulVec_sub, mulVec_sub, sub_eq_zero] at hk
    exact hk.trans (by simp only [Plant.coupling, ← mulVec_mulVec]; rfl)
  change (1 - vecMulVec P.axis P.axis).mulVec (P.force.mulVec u) = _ at he
  rw [sub_mulVec, one_mulVec, vecMulVec_mulVec] at he
  have hmul : P.mass * P.thrust u = dotProduct P.axis (P.force.mulVec u) := by
    unfold Plant.thrust
    field_simp [P.mass_pos.ne']
  rw [hmul]
  rw [op_smul_eq_smul] at he
  exact eq_add_of_sub_eq' he

/-- Parallel thrust reduces the Newton acceleration of the original four-input system. -/
theorem parallel_acceleration (P : Plant) (hC : P.coupling = 0) (x : State) (u : Four) :
    (P.rhs x u).1.2 = P.gravity + P.thrust u • x.2.1.mulVec P.axis := by
  change P.gravity + P.mass⁻¹ • x.2.1.mulVec (P.force.mulVec u) = _
  rw [force_split P u, hC, zero_mulVec, add_zero, mulVec_smul, smul_smul,
    ← mul_assoc, inv_mul_cancel₀ P.mass_pos.ne', one_mul]

end RigidBodyFlatness.M2
