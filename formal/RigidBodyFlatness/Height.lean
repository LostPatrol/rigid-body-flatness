/- Sources: round9, `model_results.tex` (eq:columns) and `parallel.tex`
(eq:explicit-columns, eq:height-minor). The Taylor variable is physical time minus its
reference value, so evaluation at the reference time is the constant coefficient. -/
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.RingTheory.PowerSeries.Order
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

namespace RigidBodyFlatness.Height

open PowerSeries

noncomputable section

/-- The derivative of order `k` at the reference time, evaluated on a formal scalar jet. -/
def derivativeAt (h : PowerSeries ℝ) (k : ℕ) : ℝ :=
  constantCoeff (derivative^[k] h)

/-- Raw Taylor coefficients differ from physical-time derivatives by a factorial. -/
theorem derivativeAt_eq_factorial_mul_coeff (h : PowerSeries ℝ) (k : ℕ) :
    derivativeAt h k = (k.factorial : ℝ) * coeff k h :=
  constantCoeff_iterate_derivative h k

/-- The formal Taylor series of a scalar signal at a given physical time. -/
def taylorAt (h : ℝ → ℝ) (t₀ : ℝ) : PowerSeries ℝ :=
  mk fun k ↦ iteratedDeriv k h t₀ / k.factorial

/-- Evaluating a formal derivative of this Taylor jet gives the iterated time derivative. -/
theorem derivativeAt_taylorAt (h : ℝ → ℝ) (t₀ : ℝ) (k : ℕ) :
    derivativeAt (taylorAt h t₀) k = iteratedDeriv k h t₀ := by
  rw [derivativeAt_eq_factorial_mul_coeff, taylorAt, coeff_mk]
  exact mul_div_cancel₀ _ (by exact_mod_cast k.factorial_ne_zero)

/-- Position and velocity components of `c₀ = (0,h)` and `cⱼ₊₁ = A₀ cⱼ - D cⱼ`.
The scalar double-integrator drift sends `(p,v)` to `(v,0)`. -/
def column (h : PowerSeries ℝ) : ℕ → PowerSeries ℝ × PowerSeries ℝ
  | 0 => (0, h)
  | j + 1 =>
    let c := column h j
    (c.2 - derivative c.1, -derivative c.2)

/-- Induction on the original column recurrence gives both entries of every positive column. -/
theorem column_succ_eq (h : PowerSeries ℝ) (j : ℕ) :
    column h (j + 1) =
      (((-1 : ℝ) ^ j * ((j : ℝ) + 1)) • (derivative^[j] h),
        ((-1 : ℝ) ^ (j + 1)) • (derivative^[j + 1] h)) := by
  induction j with
  | zero => simp [column]
  | succ j ih =>
    rw [column, ih]
    simp only [Derivation.map_smul, Function.iterate_succ_apply', Nat.cast_succ, pow_succ,
      Prod.mk.injEq]
    constructor
    · rw [← sub_smul]
      congr 1
      ring
    · rw [← neg_smul]
      congr 1
      ring

/-- The two-by-two determinant with columns in the manuscript's order, evaluated at the center. -/
def heightMinor (h : PowerSeries ℝ) (k : ℕ) : ℝ :=
  let u := column h k
  let v := column h (k + 1)
  Matrix.det !![constantCoeff u.1, constantCoeff v.1; constantCoeff u.2, constantCoeff v.2]

/-- At every finite vanishing order, including zero, the consecutive height minor is nonzero. -/
theorem heightMinor_of_order_eq (h : PowerSeries ℝ) (k : ℕ) (hk : h.order = k) :
    heightMinor h k = -((k : ℝ) + 1) * (derivativeAt h k) ^ 2 ∧ heightMinor h k ≠ 0 := by
  obtain ⟨hlead, hlower⟩ := order_eq_nat.mp hk
  have hd : derivativeAt h k ≠ 0 := by
    rw [derivativeAt_eq_factorial_mul_coeff]
    exact mul_ne_zero (by exact_mod_cast k.factorial_ne_zero) hlead
  -- The first column has zero position even at order zero, where it is the input column.
  have hpos : constantCoeff (column h k).1 = 0 := by
    cases k with
    | zero => simp [column]
    | succ j =>
      rw [column_succ_eq, constantCoeff_smul]
      change _ * derivativeAt h j = 0
      rw [derivativeAt_eq_factorial_mul_coeff, hlower j (Nat.lt_succ_self j), mul_zero, mul_zero]
  have hvel : constantCoeff (column h k).2 = (-1 : ℝ) ^ k * derivativeAt h k := by
    cases k with
    | zero => simp [column, derivativeAt]
    | succ j => rw [column_succ_eq, constantCoeff_smul]; rfl
  have hnext : constantCoeff (column h (k + 1)).1 =
      ((-1 : ℝ) ^ k * ((k : ℝ) + 1)) * derivativeAt h k := by
    rw [column_succ_eq, constantCoeff_smul]
    rfl
  have hsign : ((-1 : ℝ) ^ k) ^ 2 = 1 := by
    rw [← pow_mul, Nat.mul_comm k 2, pow_mul, neg_one_sq, one_pow]
  have hdet : heightMinor h k = -((k : ℝ) + 1) * (derivativeAt h k) ^ 2 := by
    rw [heightMinor, Matrix.det_fin_two_of, hpos, hvel, hnext, zero_mul, zero_sub]
    calc
      _ = -((k : ℝ) + 1) * (derivativeAt h k) ^ 2 * ((-1 : ℝ) ^ k) ^ 2 := by ring
      _ = _ := by rw [hsign, mul_one]
  exact ⟨hdet, hdet ▸ mul_ne_zero (neg_ne_zero.mpr (by positivity)) (pow_ne_zero _ hd)⟩

/-- The height minor in terms of the time derivative of a scalar signal at `t₀`. -/
theorem heightMinor_taylorAt (h : ℝ → ℝ) (t₀ : ℝ) (k : ℕ) (hk : (taylorAt h t₀).order = k) :
    heightMinor (taylorAt h t₀) k = -((k : ℝ) + 1) * (iteratedDeriv k h t₀) ^ 2 ∧
    heightMinor (taylorAt h t₀) k ≠ 0 := by
  simpa only [derivativeAt_taylorAt] using heightMinor_of_order_eq (taylorAt h t₀) k hk

end

end RigidBodyFlatness.Height
