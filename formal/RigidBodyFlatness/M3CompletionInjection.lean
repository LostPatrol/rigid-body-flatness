/- Construct the fixed vector polynomial in physical time that makes the S1 kernel observable. -/
module
public import RigidBodyFlatness.M3CompletionObservation
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Tactic

@[expose] public section
noncomputable section

open Matrix

namespace RigidBodyFlatness.M3Completion

variable {R : Type*} [CommRing R] [Algebra ℝ R] {d : ℕ}
variable (D : Derivation ℝ R R) (A : Matrix (Fin (d+1)) (Fin (d+1)) R)

/-- The Taylor monomial s^n/n!, with ordinary physical-time derivatives. -/
def timeMonomial (s : R) (n : ℕ) : R := (n.factorial : ℝ)⁻¹ • s ^ n

/-- A total derivative lowers the degree of a divided-power monomial by one. -/
theorem timeMonomial_derivative (s : R) (hs : D s = 1) (n : ℕ) :
    D (timeMonomial s (n+1)) = timeMonomial s n := by
  rw [timeMonomial, Derivation.map_smul, Derivation.leibniz_pow, hs, smul_eq_mul, mul_one]
  simp only [Nat.add_sub_cancel, timeMonomial, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  rw [show (n+1) • s ^ n = ((n+1 : ℕ) : ℝ) • s^n by simp [Algebra.smul_def], smul_smul]
  congr 1
  push_cast
  field_simp

/-- The kernel-column operator and all its iterates are additive. -/
private theorem column_add (x y : Fin (d+1) → R) (n : ℕ) :
    kernelColumn D A (x+y) n = kernelColumn D A x n + kernelColumn D A y n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [kernelColumn, ih, mulVec_add]
    have hadd : dVec D (kernelColumn D A x n + kernelColumn D A y n) =
        dVec D (kernelColumn D A x n) + dVec D (kernelColumn D A y n) := by
      funext i; exact map_add D _ _
    rw [hadd]; abel

/-- Commuting an iterate with one extra kernel-column step uses the same fixed matrix. -/
private theorem column_step_first (x : Fin (d+1) → R) (n : ℕ) :
    kernelColumn D A x (n+1) = kernelColumn D A (A *ᵥ x - dVec D x) n := by
  induction n with
  | zero => rfl
  | succ n ih => change A *ᵥ kernelColumn D A x (n+1) - _ = _; rw [ih]; rfl

/-- Subtraction commutes with every column iterate. -/
private theorem column_sub (x y : Fin (d+1) → R) (n : ℕ) :
    kernelColumn D A (x-y) n = kernelColumn D A x n - kernelColumn D A y n := by
  apply eq_sub_of_add_eq
  rw [← column_add, sub_add_cancel]

/-- Evaluating a positive Taylor monomial at the reference gives zero. -/
private theorem eval_monomial (e : R →ₐ[ℝ] ℝ) (s : R) (hs : e s = 0) (n : ℕ) :
    e (timeMonomial s n) = if n=0 then 1 else 0 := by
  cases n <;> simp [timeMonomial, hs]

/-- Adding a polynomial term of degree j leaves all previous columns fixed and adds its
signed j-th derivative to column j. This includes variable coefficient matrices A. -/
private theorem monomial_column (e : R →ₐ[ℝ] ℝ) (s : R) (hs : e s = 0) (hD : D s = 1)
    (i j : ℕ) (hi : i ≤ j) (x : Fin (d+1) → R) (a : Fin (d+1)) :
    e (kernelColumn D A (timeMonomial s j • x) i a) =
      if i=j then (-1:ℝ)^i * e (x a) else 0 := by
  induction i generalizing j x with
  | zero =>
    change e (timeMonomial s j * x a) = _
    rw [map_mul, eval_monomial e s hs]
    by_cases hj : j=0
    · simp [hj]
    · simp [hj, Ne.symm hj]
  | succ i ih =>
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
    let t := timeMonomial s (j+1)
    have product : A *ᵥ (t • x) - dVec D (t • x) =
        t • (A *ᵥ x - dVec D x) - timeMonomial s j • x := by
      rw [mulVec_smul]; funext a
      simp only [dVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Derivation.leibniz]
      rw [show D t = timeMonomial s j from timeMonomial_derivative D s hD j]
      ring
    rw [column_step_first, product, column_sub, Pi.sub_apply, map_sub,
      ih (j+1) (by omega), ih j (by omega), ite_eq_right (by omega : i ≠ j+1)]
    by_cases hij : i=j <;> simp [hij, pow_succ]

variable (e : R →ₐ[ℝ] ℝ) (s : R)

/-- Build the fixed injection one Taylor coefficient at a time, targeting the standard basis. -/
def injection : ℕ → (Fin (d+1) → R)
  | 0 => 0
  | n+1 =>
    let before := injection n
    let correction := fun a : Fin (d+1) =>
      algebraMap ℝ R ((-1:ℝ)^n * ((if a.val=n then 1 else 0) - e (kernelColumn D A before n a)))
    before + timeMonomial s n • correction

/-- The chosen injection has the identity controllability matrix at the reference. -/
theorem injection_identity (hs : e s = 0) (hD : D s = 1) :
    (kernelMatrix D A (injection D A e s (d+1))).map e = 1 := by
  have fixed (n j : ℕ) (hj : j<n) (a : Fin (d+1)) :
      e (kernelColumn D A (injection D A e s n) j a) = if a.val=j then 1 else 0 := by
    induction n with
    | zero => omega
    | succ n ih =>
      rw [injection, column_add, Pi.add_apply, map_add, monomial_column D A e s hs hD _ _ (by omega)]
      by_cases eq : j=n
      · subst j
        rw [ite_eq_left rfl, AlgHom.commutes, Algebra.algebraMap_self_apply]
        have sign : (-1:ℝ)^n * (-1)^n = 1 := by
          rw [← mul_pow]; simp
        rw [← mul_assoc, sign, one_mul]
        ring
      · rw [ite_eq_right eq, add_zero, ih (by omega)]
  ext a j
  change e (kernelColumn D A (injection D A e s (d+1)) j.val a) = _
  rw [fixed _ _ j.isLt, Matrix.one_apply]
  simp only [Fin.val_inj]

/-- Evaluation at the reference for ordinary physical-time formal Taylor series. -/
def seriesCenter : PowerSeries ℝ →ₐ[ℝ] ℝ where
  toRingHom := PowerSeries.constantCoeff
  commutes' := PowerSeries.constantCoeff_C

/-- On Taylor series, the polynomial injection always produces a unit determinant.
Its real polynomial coefficients are fixed by the reference, including when A varies. -/
theorem series_injection_unit (B : Matrix (Fin (d+1)) (Fin (d+1)) (PowerSeries ℝ)) :
    let k := injection PowerSeries.derivative B seriesCenter PowerSeries.X (d+1)
    IsUnit (kernelMatrix PowerSeries.derivative B k).det := by
  let G := kernelMatrix PowerSeries.derivative B (injection PowerSeries.derivative B seriesCenter
    PowerSeries.X (d+1))
  have h : G.map seriesCenter = 1 := injection_identity _ _ _ _ PowerSeries.constantCoeff_X
    PowerSeries.derivative_X
  apply PowerSeries.isUnit_iff_constantCoeff.mpr
  change IsUnit (seriesCenter G.det)
  rw [AlgHom.map_det]
  change IsUnit (G.map seriesCenter).det
  rw [h, det_one]
  exact isUnit_one

end RigidBodyFlatness.M3Completion
