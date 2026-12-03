/- The full scalar axis recurrence and its affine adjoint, in the original plant jet coordinates. -/
module
public import RigidBodyFlatness.M3RankTaylor
public import RigidBodyFlatness.Statements
public import RigidBodyFlatness.M2Allocation
import Mathlib.Tactic

@[expose] public section
noncomputable section
open Matrix PowerSeries
open scoped ContDiff Matrix.Norms.Elementwise

namespace RigidBodyFlatness.M3

/-- The entries of the physical attitude, expanded along the original Newton--Euler field. -/
def rotationSeries (P : Plant) (j : MotionData) : Matrix (Fin 3) (Fin 3) Series :=
  fun i l => sourceTaylor P 0 (fun z => z.1.2.2.1 i l) j

/-- The thrust axis in inertial coordinates as a vector of physical-time Taylor series. -/
def axisSeries (P : Plant) (j : MotionData) : Fin 3 → Series :=
  (rotationSeries P j).mulVec fun l => C (P.axis l)

/-- Every coordinate of a vector over real numbers or over formal Taylor series. -/
abbrev Vec (K : Type*) := Fin 3 → K

/-- Coordinatewise physical Taylor lift, usable for velocity, axis or angular data. -/
def VecLift (P : Plant) (v : MotionData → V3) (V : MotionData → Vec Series) : Prop :=
  ∀ i, IsSourceTaylor P (fun j => v j i) (fun j => V j i)

namespace VecLift

variable {P : Plant} {f g : MotionData → V3} {F G : MotionData → Vec Series}

theorem const (P : Plant) (v : V3) : VecLift P (fun _ => v) (fun _ i => C (v i)) :=
  fun i => IsSourceTaylor.const P (v i)

theorem zero (P : Plant) : VecLift P (fun _ => 0) (fun _ => 0) := by
  simpa [VecLift] using const P 0

theorem sub (hf : VecLift P f F) (hg : VecLift P g G) :
    VecLift P (fun j => f j - g j) (fun j => F j - G j) := fun i => (hf i).sub (hg i)

theorem neg (hf : VecLift P f F) :
    VecLift P (fun j => -f j) (fun j => -F j) := fun i => (hf i).neg

theorem add (hf : VecLift P f F) (hg : VecLift P g G) :
    VecLift P (fun j => f j + g j) (fun j => F j + G j) := fun i => (hf i).add (hg i)

theorem smul {s : MotionData → ℝ} {S : MotionData → Series} (hs : IsSourceTaylor P s S)
    (hf : VecLift P f F) : VecLift P (fun j => s j • f j) (fun j => S j • F j) :=
  fun i => hs.mul (hf i)

theorem mulVec {m : MotionData → Mat3} {M : MotionData → Matrix (Fin 3) (Fin 3) Series}
    (hm : ∀ i, VecLift P (fun j => m j i) (fun j => M j i)) (hf : VecLift P f F) :
    VecLift P (fun j => (m j).mulVec (f j)) (fun j => (M j).mulVec (F j)) :=
  fun i => IsSourceTaylor.sum Finset.univ _ _ (fun k _ => (hm i k).mul (hf k))

theorem cross (hf : VecLift P f F) (hg : VecLift P g G) :
    VecLift P (fun j => f j ⨯₃ g j) (fun j => F j ⨯₃ G j) := by
  intro i
  fin_cases i
  · exact ((hf 1).mul (hg 2)).sub ((hf 2).mul (hg 1))
  · exact ((hf 2).mul (hg 0)).sub ((hf 0).mul (hg 2))
  · exact ((hf 0).mul (hg 1)).sub ((hf 1).mul (hg 0))

end VecLift

/-- Substitution commutes with multiplying the attitude by the fixed body thrust axis. -/
theorem rotation_lift (P : Plant) (i : Fin 3) :
    VecLift P (fun j => j.state.2.1 i) (fun j => rotationSeries P j i) :=
  fun l => sourceTaylor_is P (fun z : MotionLevel 0 => z.1.2.2.1 i l) (by fun_prop)

theorem axis_lift (P : Plant) : VecLift P (fun j => j.state.2.1 *ᵥ P.axis) (axisSeries P) :=
  VecLift.mulVec (rotation_lift P) (VecLift.const P P.axis)

/-- The thrust Taylor jet uses the raw rotor derivatives; no trajectory, convergence, or
interval nonvanishing is assumed. -/
def thrustSeries (P : Plant) (j : MotionData) : Series :=
  PowerSeries.mk fun k => P.thrust (j.rotor k) / k.factorial

theorem thrust_lift (P : Plant) :
    IsSourceTaylor P (fun j => P.thrust (j.rotor 0)) (thrustSeries P) := by
  constructor
  · intro j; simp [thrustSeries]
  · intro j γ h k
    let L := (ContinuousLinearMap.fst ℝ ℝ V3).comp (M2.controlEquiv P).toContinuousLinearMap
    have hd := L.hasFDerivAt.comp_hasDerivAt 0 (h.rotor k)
    simp only [thrustSeries, coeff_derivative, coeff_mk]
    change HasDerivAt (fun s => L ((γ s).rotor k) / (k.factorial : ℝ)) _ 0
    convert hd.div_const (k.factorial : ℝ) using 1
    · rfl
    change P.thrust (j.rotor (k + 1)) / ((k + 1).factorial : ℝ) * (↑k + 1) =
      P.thrust (j.rotor (k + 1)) / (k.factorial : ℝ)
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
    field_simp

theorem thrustSeries_ne_iff (P : Plant) (j : MotionJet) :
    thrustSeries P j.val ≠ 0 ↔ FiniteThrustOrder P j := by
  classical
  unfold FiniteThrustOrder
  contrapose!
  constructor
  · intro he k
    have hh := congrArg (coeff k) he
    simpa [thrustSeries, div_eq_zero_iff, k.factorial_ne_zero] using hh
  · intro he
    exact PowerSeries.ext fun k => by simp [thrustSeries, he]

/-- Smoothness of the exact, finite-level axis columns used in the formal rank definition. -/
theorem smooth_axisColumn (P : Plant) (k : ℕ) (j : MotionData) :
    ContDiffAt ℝ ∞ (axisColumn P k) (motionPrefix k j) := by
  induction k with
  | zero =>
    apply ContDiffAt.prodMk contDiffAt_const
    apply contDiffAt_pi.mpr
    intro i
    simp only [Matrix.mulVec, dotProduct]
    fun_prop
  | succ k ih =>
    let tr : MotionLevel (k+1) → MotionLevel k := fun z => (z.1, fun i => z.2 i.castSucc)
    have ht : ContDiff ℝ ∞ tr := by unfold tr; fun_prop
    exact (((ih.comp (f := tr) _ ht.contDiffAt).snd).prodMk contDiffAt_const).sub
      (Prolongation.smooth_plantIter P k (axisColumn P k) j ih 1)

/-- Each coordinate of the original axis column is the constant term of the actual formal
double-integrator recurrence. The equality is also valid for every higher Taylor coefficient. -/
theorem axisColumn_lift (P : Plant) (k : ℕ) (i : Fin 3) :
    IsSourceTaylor P (fun j => (axisColumn P k (motionPrefix k j)).1 i)
      (fun j => (Height.column (axisSeries P j i) k).1) ∧
    IsSourceTaylor P (fun j => (axisColumn P k (motionPrefix k j)).2 i)
      (fun j => (Height.column (axisSeries P j i) k).2) := by
  induction k with
  | zero => exact ⟨by simpa [axisColumn, Height.column] using IsSourceTaylor.const P 0, axis_lift P i⟩
  | succ k ih =>
    have hd {j γ} (h : Prolongation.PlantCurveAt P γ j) :=
      h.deriv k (axisColumn P k) ((smooth_axisColumn P k j).differentiableAt (by simp))
    refine ⟨ih.2.sub (ih.1.derivative_of_curve _ (fun h => hasDerivAt_pi.mp (hd h).fst i)), ?_⟩
    have hn := (ih.2.derivative_of_curve _ (fun h => hasDerivAt_pi.mp (hd h).snd i)).neg
    simpa [axisColumn, Height.column] using hn

/-- The affine inertial adjoint applied to a vector time signal. -/
def affineSignal (x y : V3) (b : Vec Series) : Series :=
  ∑ i, (C (x i) + X * C (y i)) * b i

private def affinePair (x y : V3) (b : Vec Series) (k : ℕ) : Series :=
  ∑ i, ((C (x i) + X * C (y i)) * (Height.column (b i) k).2 -
      C (y i) * (Height.column (b i) k).1)

private theorem affine_step (x y : V3) (b : Vec Series) (k : ℕ) :
    affinePair x y b (k + 1) = -derivative (affinePair x y b k) := by
  simp only [affinePair, Height.column, map_sum, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [map_sub, Derivation.leibniz, map_add, derivative_C, derivative_X, smul_eq_mul,
    mul_zero, zero_add, mul_one]
  ring

private theorem affine_iterate (x y : V3) (b : Vec Series) (k : ℕ) :
    affinePair x y b k = C ((-1 : ℝ)^k) * derivative^[k] (affineSignal x y b) := by
  induction k with
  | zero => simp [affinePair, affineSignal, Height.column]
  | succ k ih =>
    rw [affine_step, ih, Derivation.leibniz, derivative_C, pow_succ, map_mul,
      Function.iterate_succ_apply']
    simp [smul_eq_mul]

/-- Full affine identity, valid for arbitrary real formal vector signals and every order. -/
theorem affine_columns (x y : V3) (b : Vec Series) (k : ℕ) :
    (∑ i, (x i * constantCoeff (Height.column (b i) k).2 -
      y i * constantCoeff (Height.column (b i) k).1)) =
    (-1 : ℝ)^k * Height.derivativeAt (affineSignal x y b) k := by
  have h := congrArg constantCoeff (affine_iterate x y b k)
  simpa [affinePair, Height.derivativeAt] using h

/-- Vanishing of every real column pairing is equivalent to an identically zero formal signal. -/
theorem affine_zero_iff (x y : V3) (b : Vec Series) : affineSignal x y b = 0 ↔
    ∀ k : ℕ, (∑ i, (x i * constantCoeff (Height.column (b i) k).2 -
      y i * constantCoeff (Height.column (b i) k).1)) = 0 := by
  constructor
  · intro he k
    rw [affine_columns, he, Height.derivativeAt_eq_factorial_mul_coeff, map_zero, mul_zero, mul_zero]
  · intro he
    apply PowerSeries.ext
    intro k
    have hk := he k
    rw [affine_columns, Height.derivativeAt_eq_factorial_mul_coeff] at hk
    simpa [mul_eq_zero, k.factorial_ne_zero] using hk

/-- The affine adjoint test applies directly to the unmodified `axisColumn` in the rank test. -/
theorem axis_affine_zero_iff (P : Plant) (j : MotionData) (x y : V3) :
    affineSignal x y (axisSeries P j) = 0 ↔ ∀ k,
      (x ⬝ᵥ (axisColumn P k (motionPrefix k j)).2) - y ⬝ᵥ (axisColumn P k (motionPrefix k j)).1 = 0 := by
  rw [affine_zero_iff]
  apply forall_congr'
  intro k
  unfold dotProduct
  rw [← Finset.sum_sub_distrib]
  simp only [(axisColumn_lift P k _).1.value j, (axisColumn_lift P k _).2.value j]

end RigidBodyFlatness.M3
