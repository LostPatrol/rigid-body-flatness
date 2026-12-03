/- Taylor lift of the four original twelve-state controllability recurrences for parallel thrust. -/
module
public import RigidBodyFlatness.M3RankAxis
import Mathlib.Tactic

@[expose] public section
noncomputable section
open Matrix PowerSeries
open scoped ContDiff Matrix.Norms.Elementwise

namespace RigidBodyFlatness.M3

/-- Right-trivialized variational coordinates over the formal Taylor ring. -/
abbrev SVar := (Vec Series × Vec Series) × (Vec Series × Vec Series)

/-- Embed a real three-vector or matrix as constant formal coefficients. -/
def constVec (v : V3) : Vec Series := fun i => C (v i)

/-- Constant matrix of formal series. -/
def constMat (M : Mat3) : Matrix (Fin 3) (Fin 3) Series := M.map (C : ℝ →+* Series)

/-- Formal angular velocity of the reference raw plant. -/
def omegaSeries (P : Plant) (j : MotionData) : Vec Series :=
  fun i => sourceTaylor P 0 (fun z => z.1.2.2.2 i) j

/-- The body Euler variational drift acting on an angular-velocity variation. -/
def angularDrift (P : Plant) (w v : Vec Series) : Vec Series :=
  constMat P.inertia⁻¹ *ᵥ (-(v ⨯₃ (constMat P.inertia *ᵥ w)) - w ⨯₃ (constMat P.inertia *ᵥ v))

/-- The Taylor variational drift in the very same right-trivialized coordinates as `varDrift`. -/
def formalDrift (P : Plant) (j : MotionData) (v : SVar) : SVar :=
  ((v.1.2, thrustSeries P j • (rotationSeries P j *ᵥ (v.2.1 ⨯₃ constVec P.axis))),
   (v.2.2 - omegaSeries P j ⨯₃ v.2.1, angularDrift P (omegaSeries P j) v.2.2))

/-- A raw rotor direction in the unmodified physical input allocation. -/
def inputSeries (P : Plant) (j : MotionData) (u : Four) : SVar :=
  ((0, C (P.thrust u) • axisSeries P j), (0, constVec (P.inertia⁻¹ *ᵥ (P.moment *ᵥ u))))

/-- Componentwise physical-time differentiation of a formal variational column. -/
def varD (v : SVar) : SVar :=
  ((fun i => derivative (v.1.1 i), fun i => derivative (v.1.2 i)),
    (fun i => derivative (v.2.1 i), fun i => derivative (v.2.2 i)))

/-- The exact formal counterpart of the raw recurrence, allowing any constant input direction. -/
def formalColumn (P : Plant) (j : MotionData) (u : Four) : ℕ → SVar
  | 0 => inputSeries P j u
  | k+1 => formalDrift P j (formalColumn P j u k) - varD (formalColumn P j u k)

/-- Evaluate every physical tangent component at the reference time. -/
def varValue (v : SVar) : Variation :=
  ((fun i => constantCoeff (v.1.1 i), fun i => constantCoeff (v.1.2 i)),
    (fun i => constantCoeff (v.2.1 i), fun i => constantCoeff (v.2.2 i)))

/-- A Taylor lift in the four physical three-vector blocks. -/
def VarLift (P : Plant) (v : MotionData → Variation) (V : MotionData → SVar) : Prop :=
  VecLift P (fun j => (v j).1.1) (fun j => (V j).1.1) ∧
  VecLift P (fun j => (v j).1.2) (fun j => (V j).1.2) ∧
  VecLift P (fun j => (v j).2.1) (fun j => (V j).2.1) ∧
  VecLift P (fun j => (v j).2.2) (fun j => (V j).2.2)

private theorem const_mat_lift (P : Plant) (M : Mat3) (i : Fin 3) :
    VecLift P (fun _ => M i) (fun _ => constMat M i) := VecLift.const P (M i)

private theorem omega_lift (P : Plant) : VecLift P (fun j => j.state.2.2) (omegaSeries P) :=
  fun i => sourceTaylor_is P (fun z : MotionLevel 0 => z.1.2.2.2 i) (by fun_prop)

/-- Replacing the raw force by its parallel component is an identity of the original allocation. -/
theorem parallel_varInput (P : Plant) (hC : P.coupling = 0) (x : State) (u : Four) :
    P.varInput x u = ((0, P.thrust u • (x.2.1 *ᵥ P.axis)), (0, P.inertia⁻¹ *ᵥ (P.moment *ᵥ u))) := by
  simp only [Plant.varInput, M2.force_split P u, hC, zero_mulVec, add_zero, mulVec_smul,
    smul_smul, ← mul_assoc, inv_mul_cancel₀ P.mass_pos.ne', one_mul]

/-- The angular tilt variation acts on translation through the signed thrust, including its zeros. -/
theorem parallel_varDrift (P : Plant) (hC : P.coupling = 0) (x : State) (u : Four) (v : Variation) :
    P.varDrift x u v =
      ((v.1.2, P.thrust u • (x.2.1 *ᵥ (v.2.1 ⨯₃ P.axis))),
       (v.2.2 - x.2.2 ⨯₃ v.2.1, P.inertia⁻¹ *ᵥ
        (-(v.2.2 ⨯₃ (P.inertia *ᵥ x.2.2)) - x.2.2 ⨯₃ (P.inertia *ᵥ v.2.2)))) := by
  simp only [Plant.varDrift, M2.force_split P u, hC, zero_mulVec, add_zero, map_smul,
    mulVec_smul, smul_smul, ← mul_assoc, inv_mul_cancel₀ P.mass_pos.ne', one_mul]

private theorem formal_input_lift (P : Plant) (hC : P.coupling = 0) (u : Four) :
    VarLift P (fun j => P.varInput j.state u) (fun j => inputSeries P j u) := by
  simp only [parallel_varInput P hC]
  exact ⟨VecLift.zero P, VecLift.smul (IsSourceTaylor.const P _) (axis_lift P),
    VecLift.zero P, VecLift.const P _⟩

private theorem formal_drift_lift (P : Plant) (hC : P.coupling = 0)
    {v : MotionData → Variation} {V : MotionData → SVar} (hv : VarLift P v V) :
    VarLift P (fun j => P.varDrift j.state (j.rotor 0) (v j)) (fun j => formalDrift P j (V j)) := by
  simp only [parallel_varDrift P hC]
  obtain ⟨_, hv, hξ, hdw⟩ := hv
  let hw := omega_lift P
  exact ⟨hv, VecLift.smul (thrust_lift P) (VecLift.mulVec (rotation_lift P)
    (hξ.cross (VecLift.const P P.axis))), hdw.sub (hw.cross hξ),
    VecLift.mulVec (const_mat_lift P P.inertia⁻¹) ((hdw.cross
      (VecLift.mulVec (const_mat_lift P P.inertia) hw)).neg.sub
      (hw.cross (VecLift.mulVec (const_mat_lift P P.inertia) hdw)))⟩

private theorem smooth_varDrift (P : Plant) :
    ContDiff ℝ ∞ (fun z : (State × Four) × Variation => P.varDrift z.1.1 z.1.2 z.2) := by
  unfold Plant.varDrift
  apply ContDiff.prodMk <;> apply ContDiff.prodMk <;> apply contDiff_pi.mpr <;> intro i
  all_goals fin_cases i <;> simp [cross_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> fun_prop

/-- Finite-level raw variational columns are smooth on the entire ambient jet space. -/
theorem smooth_varColumn (P : Plant) (i : Fin 4) (k : ℕ) (j : MotionData) :
    ContDiffAt ℝ ∞ (varColumn P i k) (motionPrefix k j) := by
  induction k with
  | zero =>
    apply ContDiffAt.prodMk _ contDiffAt_const
    apply ContDiffAt.prodMk contDiffAt_const
    apply contDiffAt_pi.mpr; intro l
    simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct]
    fun_prop
  | succ k ih =>
    let tr : MotionLevel (k+1) → MotionLevel k := fun z => (z.1, fun l => z.2 l.castSucc)
    have ht : ContDiff ℝ ∞ tr := by unfold tr; fun_prop
    exact ((smooth_varDrift P).contDiffAt.comp _ ((contDiffAt_fst.snd.prodMk (by fun_prop)).prodMk
      (ih.comp (f := tr) _ ht.contDiffAt))).sub
        (Prolongation.smooth_plantIter P k (varColumn P i k) j ih 1)

/-- All four original variational columns and their formal lifts agree to every Taylor order. -/
theorem varColumn_lift (P : Plant) (hC : P.coupling = 0) (i : Fin 4) (k : ℕ) :
    VarLift P (fun j => varColumn P i k (motionPrefix k j))
      (fun j => formalColumn P j (Pi.single i 1) k) := by
  induction k with
  | zero => exact formal_input_lift P hC _
  | succ k ih =>
    have hd {j γ} (h : Prolongation.PlantCurveAt P γ j) :=
      h.deriv k (varColumn P i k) ((smooth_varColumn P i k j).differentiableAt (by simp))
    have hA := formal_drift_lift P hC ih
    refine ⟨fun l => (hA.1 l).sub ((ih.1 l).derivative_of_curve _ (fun h => hasDerivAt_pi.mp (hd h).fst.fst l)),
      fun l => (hA.2.1 l).sub ((ih.2.1 l).derivative_of_curve _ (fun h => hasDerivAt_pi.mp (hd h).fst.snd l)),
      fun l => (hA.2.2.1 l).sub ((ih.2.2.1 l).derivative_of_curve _ (fun h => hasDerivAt_pi.mp (hd h).snd.fst l)),
      fun l => (hA.2.2.2 l).sub ((ih.2.2.2 l).derivative_of_curve _ (fun h => hasDerivAt_pi.mp (hd h).snd.snd l))⟩

/-- Evaluation of a formal column recovers the actual raw twelve-state recurrence. -/
theorem varColumn_at (P : Plant) (j : MotionData) (hC : P.coupling = 0) (i : Fin 4) (k : ℕ) :
    varValue (formalColumn P j (Pi.single i 1) k) = varColumn P i k (motionPrefix k j) := by
  obtain ⟨hp,hv,hξ,hw⟩ := varColumn_lift P hC i k
  exact Prod.ext (Prod.ext (funext fun l => (hp l).value j) (funext fun l => (hv l).value j))
    (Prod.ext (funext fun l => (hξ l).value j) (funext fun l => (hw l).value j))

end RigidBodyFlatness.M3
