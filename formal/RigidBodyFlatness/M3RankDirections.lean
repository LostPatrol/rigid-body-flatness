/- Exact formal reachability of angular directions and of the translational forcing channels. -/
module
public import RigidBodyFlatness.M3RankSpan
public import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Tactic

@[expose] public section
noncomputable section
open Matrix PowerSeries
open scoped Matrix.Norms.Elementwise

namespace RigidBodyFlatness.M3

local macro "components" : tactic => `(tactic| apply Prod.ext <;> apply Prod.ext <;> funext i)

private def tiltL : Vec Series →ₗ[Series] SVar where
  toFun := tilt
  map_add' _ _ := by simp [tilt]
  map_smul' _ _ := by simp [tilt]

private def angVelL : Vec Series →ₗ[Series] SVar where
  toFun := angVel
  map_add' _ _ := by simp [angVel]
  map_smul' _ _ := by simp [angVel]

private def forceL : Vec Series →ₗ[Series] SVar where
  toFun := trans 0
  map_add' _ _ := by simp [trans]
  map_smul' _ _ := by simp [trans]

private theorem all_directions (U : Submodule Series SVar) (L : Vec Series →ₗ[Series] SVar)
    (h : ∀ v : V3, L (constVec v) ∈ U) (f : Vec Series) : L f ∈ U := by
  classical
  have he : ∑ i : Fin 3, f i • constVec (Pi.single i (1 : ℝ)) = f := by
    funext k
    simp [constVec, Finset.sum_apply, Pi.smul_apply, Pi.single_apply, apply_ite C]
  rw [← he, map_sum]
  exact U.sum_mem fun i _ => by rw [map_smul]; exact U.smul_mem _ (h _)

/-- Independent raw torques supply every pure angular-velocity direction. -/
theorem reach_rate (P : Plant) (j : MotionData) (f : Vec Series) : angVel f ∈ reach P j := by
  apply all_directions _ angVelL _ f
  intro v
  change ((0,0),(0,constVec v)) ∈ _
  simpa only [map_zero, zero_smul] using! reach_effective P j 0 v

/-- Differentiating angular-velocity directions supplies every pure body tilt. -/
theorem reach_tilt (P : Plant) (j : MotionData) (f : Vec Series) : tilt f ∈ reach P j := by
  apply all_directions _ tiltL _ f
  intro v
  have he : columnStep P j (angVel (constVec v)) =
      tilt (constVec v) + angVel (angularDrift P (omegaSeries P j) (constVec v)) := by
    components <;> simp [columnStep, formalDrift, varD, tilt, angVel, constVec]
  change tilt (constVec v) ∈ _
  rw [eq_sub_of_add_eq he.symm]
  exact (reach P j).sub_mem (reach_step P j (reach_rate P j _)) (reach_rate P j _)

/-- The signed torque-free actuator supplies the unmodified axis input. -/
theorem reach_axis (P : Plant) (j : MotionData) : trans 0 (axisSeries P j) ∈ reach P j := by
  have hz : constVec 0 = 0 := funext fun _ => C.map_zero
  simpa only [trans, map_one, one_smul, hz] using! reach_effective P j 1 0

/-- The tilt variation contributes all directions transverse to the thrust axis, with their
exact vanishing thrust factor. The remaining purely angular term is already reachable. -/
theorem reach_cross (P : Plant) (j : MotionData) (z : Vec Series) :
    trans 0 (thrustSeries P j • (rotationSeries P j *ᵥ (z ⨯₃ constVec P.axis))) ∈ reach P j := by
  let q : Vec Series := -(omegaSeries P j ⨯₃ z) - fun i => derivative (z i)
  have he : columnStep P j (tilt z) =
      trans 0 (thrustSeries P j • (rotationSeries P j *ᵥ (z ⨯₃ constVec P.axis))) + tilt q := by
    components <;> simp [columnStep, formalDrift, varD, tilt, trans, q, angularDrift]
  rw [eq_sub_of_add_eq he.symm]
  exact (reach P j).sub_mem (reach_step P j (reach_tilt P j z)) (reach_tilt P j q)

private theorem const_axis_unit (P : Plant) : constVec P.axis ⬝ᵥ constVec P.axis = 1 := by
  have h := congrArg (C : ℝ →+* Series) (M2.axis_unit P)
  simpa only [constVec, dotProduct, map_sum, map_mul, map_one] using h

/-- Combining the axial channel and the torque/tilt channels supplies thrust times any
body vector, as an identity over the full formal Taylor ring. -/
theorem reach_body_force (P : Plant) (j : MotionData) (z : Vec Series) :
    trans 0 (thrustSeries P j • (rotationSeries P j *ᵥ z)) ∈ reach P j := by
  let a := constVec P.axis
  have he : (z ⬝ᵥ a) • a + (a ⨯₃ z) ⨯₃ a = z := by
    rw [cross_cross_eq_smul_sub_smul, const_axis_unit, one_smul]
    abel
  change forceL (thrustSeries P j • (rotationSeries P j *ᵥ z)) ∈ _
  rw [← he, mulVec_add, smul_add, map_add, mulVec_smul, smul_smul, map_smul]
  exact (reach P j).add_mem ((reach P j).smul_mem _ (reach_axis P j)) (reach_cross P j (a ⨯₃ z))

/-- At a physical center the rotation series is invertible, since its constant determinant is one. -/
theorem rotationSeries_unit (P : Plant) (j : MotionJet) : IsUnit (rotationSeries P j.val).det := by
  apply isUnit_iff_constantCoeff.mpr
  rw [RingHom.map_det]
  have he : (rotationSeries P j.val).map (constantCoeff : Series →+* ℝ) = j.val.state.2.1 := by
    ext i l
    exact (rotation_lift P i l).value j.val
  change IsUnit ((rotationSeries P j.val).map (constantCoeff : Series →+* ℝ)).det
  rw [he, j.property.2]
  exact isUnit_one

/-- Thus any inertial forcing signal multiplied by the thrust series is reachable. -/
theorem reach_force (P : Plant) (j : MotionJet) (z : Vec Series) :
    trans 0 (thrustSeries P j.val • z) ∈ reach P j.val := by
  have h := reach_body_force P j.val ((rotationSeries P j.val)⁻¹ *ᵥ z)
  rwa [mulVec_mulVec, mul_nonsing_inv _ (rotationSeries_unit P j), one_mulVec] at h

/-- Each available translational forcing signal gives its consecutive height columns. -/
theorem reach_translation_column (P : Plant) (j : MotionData) (f : Vec Series)
    (hf : trans 0 f ∈ reach P j) (k : ℕ) :
    trans (fun i => (Height.column (f i) k).1) (fun i => (Height.column (f i) k).2) ∈ reach P j := by
  induction k with
  | zero => exact hf
  | succ k ih =>
    have he : columnStep P j (trans (fun i => (Height.column (f i) k).1)
        (fun i => (Height.column (f i) k).2)) =
        trans (fun i => (Height.column (f i) (k+1)).1) (fun i => (Height.column (f i) (k+1)).2) := by
      components <;> simp [columnStep, formalDrift, varD, trans, Height.column, angularDrift]
    exact he ▸ reach_step P j ih

end RigidBodyFlatness.M3
