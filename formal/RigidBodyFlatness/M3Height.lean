/- The physical signed-thrust Taylor data and the four selected columns of the height reduction. -/
module
public import RigidBodyFlatness.Height
public import RigidBodyFlatness.M3RankAxis
public import RigidBodyFlatness.M3Physical
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace RigidBodyFlatness.M3
open Matrix PowerSeries

/-- Recover every physical derivative, including the value at the center. -/
theorem thrustSeries_derivativeAt (P : Plant) (j : MotionJet) (k : ℕ) :
    Height.derivativeAt (thrustSeries P j) k = P.thrust (j.val.rotor k) := by
  rw [Height.derivativeAt_eq_factorial_mul_coeff, thrustSeries, coeff_mk]
  exact mul_div_cancel₀ _ (by exact_mod_cast k.factorial_ne_zero)

/-- A nonzero height component of the axis preserves the exact formal thrust order. -/
theorem height_order (b μ : PowerSeries ℝ) (hb : constantCoeff b ≠ 0) :
    (b * μ).order = μ.order := by
  have hz : b.order = (0 : ℕ) := order_eq_nat.mpr ⟨by simpa using hb, by simp⟩
  simp [order_mul, hz]

/-- A single original input column of the two horizontal integrators, in one observed block. -/
def heightColumn (h : PowerSeries ℝ) (observed input : Fin 2) : ℕ → PowerSeries ℝ × PowerSeries ℝ
  | 0 => (0, if observed = input then h else 0)
  | k + 1 =>
    let c := heightColumn h observed input k
    (c.2 - derivative c.1, -derivative c.2)

/-- The recurrence decouples the two horizontal double-integrator blocks at every order. -/
theorem heightColumn_eq (h : PowerSeries ℝ) (o i : Fin 2) (k : ℕ) :
    heightColumn h o i k = if o = i then Height.column h k else 0 := by
  induction k with
  | zero => by_cases e : o = i <;> simp [heightColumn, Height.column, e]
  | succ k ih =>
    rw [heightColumn, ih]
    by_cases e : o = i <;> simp [Height.column, e]

/-- The selected columns of one block are the derivatives at orders k and k+1. -/
def heightBlock (h : PowerSeries ℝ) (k : ℕ) (o i : Fin 2) : Matrix (Fin 2) (Fin 2) ℝ :=
  let a := heightColumn h o i k
  let b := heightColumn h o i (k + 1)
  !![constantCoeff a.1, constantCoeff b.1; constantCoeff a.2, constantCoeff b.2]

/-- Four selected raw reduced columns, with the two coordinate blocks ordered separately. -/
def heightFourMatrix (h : PowerSeries ℝ) (k : ℕ) :
    Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ :=
  fromBlocks (heightBlock h k 0 0) (heightBlock h k 0 1)
    (heightBlock h k 1 0) (heightBlock h k 1 1)

/-- The four-dimensional reduced system is regular at every finite vanishing order. -/
theorem heightFour_det (h : PowerSeries ℝ) (k : ℕ) (hk : h.order = k) :
    (heightFourMatrix h k).det = (Height.heightMinor h k) ^ 2 ∧ (heightFourMatrix h k).det ≠ 0 := by
  have h21 : heightBlock h k 1 0 = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [heightBlock, heightColumn_eq]
  have hd (i : Fin 2) : (heightBlock h k i i).det = Height.heightMinor h k := by
    simp [heightBlock, Height.heightMinor, heightColumn_eq]
  have he : (heightFourMatrix h k).det = (Height.heightMinor h k) ^ 2 := by
    rw [heightFourMatrix, h21, det_fromBlocks_zero₂₁, hd, hd, pow_two]
  exact ⟨he, he ▸ pow_ne_zero 2 (Height.heightMinor_of_order_eq h k hk).2⟩

/-- A finite signed thrust order supplies both height pivots even if the reference value is zero. -/
theorem heightFour_of_finiteThrust (P : Plant) (j : MotionJet) (b : PowerSeries ℝ)
    (hb : constantCoeff b ≠ 0) (hμ : FiniteThrustOrder P j) :
    ∃ k : ℕ, (thrustSeries P j).order = k ∧
      (heightFourMatrix (b * thrustSeries P j) k).det ≠ 0 := by
  have hn := (thrustSeries_ne_iff P j).mpr hμ
  have hk := (coe_toNat_order hn).symm
  exact ⟨_, hk, (heightFour_det _ _ ((height_order _ _ hb).trans hk)).2⟩

/-- The physical Taylor series of the retained gravity-corrected acceleration in parallel thrust. -/
theorem height_lift (P : Plant) (hC : P.coupling = 0) (i : Fin 3) :
    IsSourceTaylor P (fun j => ((P.rhs j.state (j.rotor 0)).1.2 - P.gravity) i)
      (fun j => axisSeries P j i * thrustSeries P j) := by
  convert ((axis_lift P i).mul (thrust_lift P)) using 1
  funext j
  rw [M2.parallel_acceleration P hC, add_sub_cancel_left]
  exact mul_comm _ _

/-- The original physical reference selects a valid height coordinate and four independent reduced columns. -/
theorem heightFour_physical (P : Plant) (j : MotionJet) (hμ : FiniteThrustOrder P j) :
    ∃ (i : Fin 3) (k : ℕ), (j.val.state.2.1.mulVec P.axis) i ≠ 0 ∧
      (thrustSeries P j.val).order = k ∧
      (heightFourMatrix (axisSeries P j.val i * thrustSeries P j.val) k).det ≠ 0 := by
  obtain ⟨i, hi⟩ := exists_height_axis P j
  have hconst : PowerSeries.constantCoeff (axisSeries P j.val i) ≠ 0 := by
    rw [(axis_lift P i).value]; exact hi
  obtain ⟨k, hk, hd⟩ := heightFour_of_finiteThrust P j _ hconst hμ
  exact ⟨i, k, hi, hk, hd⟩

end RigidBodyFlatness.M3
