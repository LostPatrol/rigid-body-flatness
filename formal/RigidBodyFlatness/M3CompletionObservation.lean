/- Observation and exact reconstruction of the positive-dimensional kernel in round9 S1. -/
module
public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.Data.Fin.Rev
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

@[expose] public section
noncomputable section

open Matrix

namespace RigidBodyFlatness.M3Completion

variable {R : Type*} [CommRing R] [Algebra ℝ R]

/-- Apply the coefficient derivation to every component of a vector. -/
def dVec {ι : Type*} (D : Derivation ℝ R R) (v : ι → R) : ι → R := fun i => D (v i)

/-- Apply the coefficient derivation to every matrix entry. -/
def dMat {ι κ : Type*} (D : Derivation ℝ R R) (A : Matrix ι κ R) : Matrix ι κ R :=
  fun i j => D (A i j)

/-- The dot-product Leibniz rule holds for arbitrary differential coefficients. -/
theorem d_dot {ι : Type*} [Fintype ι] (D : Derivation ℝ R R) (v w : ι → R) :
    D (v ⬝ᵥ w) = dVec D v ⬝ᵥ w + v ⬝ᵥ dVec D w := by
  simp only [dotProduct, map_sum, Derivation.leibniz, smul_eq_mul, dVec, Finset.sum_add_distrib]
  simp only [mul_comm, add_comm]

/-- The projected-state calculation uses the product rule before evaluating any inverse matrix. -/
theorem d_mulVec {ι κ : Type*} [Fintype κ] (D : Derivation ℝ R R)
    (A : Matrix ι κ R) (v : κ → R) :
    dVec D (A *ᵥ v) = dMat D A *ᵥ v + A *ᵥ dVec D v :=
  funext fun i => d_dot D (A i) v

section Kernel
variable {d : ℕ} (D : Derivation ℝ R R) (A : Matrix (Fin (d+1)) (Fin (d+1)) R)
  (k : Fin (d+1) → R)

/-- Kernel controllability columns, computed recursively from the injecting vector. -/
def kernelColumn : ℕ → (Fin (d+1) → R)
  | 0 => k
  | j + 1 => A *ᵥ kernelColumn j - dVec D (kernelColumn j)

/-- The square controllability matrix for just the kernel system. -/
def kernelMatrix : Matrix (Fin (d+1)) (Fin (d+1)) R :=
  fun i j => kernelColumn D A k j.val i

/-- The observation row is computed from the last row of the kernel controllability inverse. -/
def observation : Fin (d+1) → R := (kernelMatrix D A k)⁻¹ (Fin.last d)

/-- The observation derivative rows, with the known state dynamics substituted. -/
def obsRow : ℕ → (Fin (d+1) → R)
  | 0 => observation D A k
  | i + 1 => dVec D (obsRow i) + obsRow i ᵥ* A

/-- Known differentiated contributions of the inhomogeneous term of the projected equation. -/
def known (b : Fin (d+1) → R) : ℕ → R
  | 0 => 0
  | i + 1 => D (known b i) + obsRow D A k i ⬝ᵥ b

/-- Observability matrix formed from derivatives through order `d`; the dimension is `d+1`. -/
def obsMatrix : Matrix (Fin (d+1)) (Fin (d+1)) R := fun i => obsRow D A k i.val

/-- The derivative of a row-column pairing relates both manuscript recurrences. -/
private theorem pair_step (i j : ℕ) :
    obsRow D A k (i+1) ⬝ᵥ kernelColumn D A k j =
      D (obsRow D A k i ⬝ᵥ kernelColumn D A k j) +
        obsRow D A k i ⬝ᵥ kernelColumn D A k (j+1) := by
  rw [obsRow, add_dotProduct, d_dot, kernelColumn, dotProduct_sub, dotProduct_mulVec]
  abel

/-- The triangular zero pattern and unit anti-diagonal hold as coefficient identities. -/
theorem pair_eq (hG : IsUnit (kernelMatrix D A k).det) (i j : ℕ) (hj : i+j ≤ d) :
    obsRow D A k i ⬝ᵥ kernelColumn D A k j = if i+j=d then 1 else 0 := by
  induction i generalizing j with
  | zero =>
    let s : Fin (d+1) := ⟨j, by omega⟩
    have h := congrFun (congrFun (nonsing_inv_mul (kernelMatrix D A k) hG) (Fin.last d)) s
    change obsRow D A k 0 ⬝ᵥ kernelColumn D A k j = (1 : Matrix _ _ R) (Fin.last d) s at h
    rw [h, Matrix.one_apply]
    have he : Fin.last d = s ↔ j=d := by simp [s, Fin.ext_iff, eq_comm]
    simp [he]
  | succ i ih =>
    rw [pair_step, ih j (by omega), ih (j+1) (by omega), ite_eq_right (by omega : i+j ≠ d)]
    simp only [map_zero, zero_add, Nat.succ_add, Nat.add_succ]

/-- Reverse the columns of OG: the resulting lower-triangular matrix has determinant one. -/
theorem obsMatrix_unit (hG : IsUnit (kernelMatrix D A k).det) :
    IsUnit (obsMatrix D A k).det := by
  let T := obsMatrix D A k * kernelMatrix D A k
  let L := T.submatrix (Equiv.refl _) Fin.revPerm
  have val (i j : Fin (d+1)) : L i j = obsRow D A k i.val ⬝ᵥ kernelColumn D A k j.rev.val := rfl
  have lt : L.IsLowerTriangular := by
    intro i j hij
    change i.val < j.val at hij
    rw [val, pair_eq D A k hG]
    · rw [ite_eq_right]; simp only [Fin.val_rev]; omega
    · simp only [Fin.val_rev]; omega
  have diag (i : Fin (d+1)) : L i i = 1 := by
    rw [val, pair_eq D A k hG]
    · rw [ite_eq_left]; simp only [Fin.val_rev]; omega
    · simp only [Fin.val_rev]; omega
  have hL : IsUnit L := (isUnit_iff_isUnit_det L).mpr (by
    rw [Matrix.det_of_isLowerTriangular L lt]; simp [diag])
  have hT : IsUnit T := (Matrix.isUnit_submatrix_equiv (Equiv.refl _) Fin.revPerm).mp hL
  have hprod := (isUnit_iff_isUnit_det T).mp hT
  rw [Matrix.det_mul] at hprod
  exact isUnit_of_mul_isUnit_left hprod

/-- The state reconstructed from the first `d+1` observation derivatives. -/
def readState (b : Fin (d+1) → R) (χ : R) : Fin (d+1) → R :=
  (obsMatrix D A k)⁻¹ *ᵥ (fun i => D^[i.val] χ - known D A k b i.val)

/-- The next derivative of the observation reconstructs the scalar input. -/
def readInput (b : Fin (d+1) → R) (χ : R) : R :=
  D^[d+1] χ - obsRow D A k (d+1) ⬝ᵥ readState D A k b χ - known D A k b (d+1)

/-- Define the lifted-equation residual before using any observation equation. -/
private def residual (b w : Fin (d+1) → R) (z : R) : Fin (d+1) → R :=
  dVec D w - A *ᵥ w - b - z • k

/-- One derivative of an observation consists of the next row, the input, and the true residual. -/
private theorem observation_step (b w : Fin (d+1) → R) (z : R) (i : ℕ) :
    D (obsRow D A k i ⬝ᵥ w + known D A k b i) =
      obsRow D A k (i+1) ⬝ᵥ w + known D A k b (i+1) +
      z * (obsRow D A k i ⬝ᵥ k) + obsRow D A k i ⬝ᵥ residual D A k b w z := by
  rw [map_add, d_dot, obsRow, known, add_dotProduct, residual]
  simp only [dotProduct_sub, dotProduct_smul, dotProduct_mulVec, smul_eq_mul]
  ring

/-- Below the last derivative the input coefficient is zero; the next coefficient is one. -/
private theorem input_coefficient (hG : IsUnit (kernelMatrix D A k).det) (i : ℕ) (hi : i ≤ d) :
    obsRow D A k i ⬝ᵥ k = if i = d then 1 else 0 := by
  simpa [kernelColumn] using pair_eq D A k hG i 0 (by omega)

/-- The reconstructed state satisfies all algebraic observation equations. -/
private theorem read_rows (hG : IsUnit (kernelMatrix D A k).det)
    (b : Fin (d+1) → R) (χ : R) (i : ℕ) (hi : i ≤ d) :
    D^[i] χ = obsRow D A k i ⬝ᵥ readState D A k b χ + known D A k b i := by
  let y : Fin (d+1) → R := fun a => D^[a.val] χ - known D A k b a.val
  have full : obsMatrix D A k *ᵥ readState D A k b χ = y := by
    unfold readState
    rw [mulVec_mulVec, mul_nonsing_inv _ (obsMatrix_unit D A k hG), one_mulVec]
  have one := congrFun full (⟨i, by omega⟩ : Fin (d+1))
  change obsRow D A k i ⬝ᵥ readState D A k b χ = D^[i] χ - known D A k b i at one
  rw [one, sub_add_cancel]

/-- Starting from a solution, the derivatives of its scalar observation recover both unknowns. -/
theorem observe_read (hG : IsUnit (kernelMatrix D A k).det) (b w : Fin (d+1) → R) (z : R)
    (dyn : dVec D w = A *ᵥ w + b + z • k) :
    let χ := observation D A k ⬝ᵥ w
    readState D A k b χ = w ∧ readInput D A k b χ = z := by
  let χ := observation D A k ⬝ᵥ w
  have hr : residual D A k b w z = 0 := by unfold residual; rw [dyn]; abel
  have rows (i : ℕ) (hi : i ≤ d) : D^[i] χ = obsRow D A k i ⬝ᵥ w + known D A k b i := by
    induction i with
    | zero => simp [χ, obsRow, known]
    | succ i ih =>
      rw [Function.iterate_succ_apply', ih (by omega), observation_step D A k b w z,
        hr, dotProduct_zero, input_coefficient D A k hG i (by omega), ite_eq_right (by omega : i ≠ d)]
      simp
  have rhs : (fun i : Fin (d+1) => D^[i.val] χ - known D A k b i.val) = obsMatrix D A k *ᵥ w := by
    funext i; rw [rows _ (by omega), add_sub_cancel_right]; rfl
  have hw : readState D A k b χ = w := by
    rw [readState, rhs, mulVec_mulVec, nonsing_inv_mul _ (obsMatrix_unit D A k hG), one_mulVec]
  refine ⟨hw, ?_⟩
  change readInput D A k b χ = z
  rw [readInput, Function.iterate_succ_apply', rows d le_rfl, observation_step D A k b w z,
    hr, dotProduct_zero, input_coefficient D A k hG d le_rfl, ite_eq_left rfl, hw]
  ring

/-- Starting from an arbitrary free observation, reconstruction satisfies the actual differential
equation. Differentiate the solved rows and use injectivity of O to kill the full residual. -/
theorem read_observe (hG : IsUnit (kernelMatrix D A k).det) (b : Fin (d+1) → R) (χ : R) :
    let w := readState D A k b χ
    let z := readInput D A k b χ
    observation D A k ⬝ᵥ w = χ ∧ dVec D w = A *ᵥ w + b + z • k := by
  let w := readState D A k b χ
  let z := readInput D A k b χ
  have r0 := read_rows D A k hG b χ 0 (Nat.zero_le _)
  refine ⟨by simpa only [Function.iterate_zero_apply, obsRow, known, add_zero] using r0.symm, ?_⟩
  have null : obsMatrix D A k *ᵥ residual D A k b w z = 0 := by
    funext a
    have ha : a.val ≤ d := by omega
    have eq := congrArg D (read_rows D A k hG b χ a.val ha)
    change D (D^[a.val] χ) = D (obsRow D A k a.val ⬝ᵥ w + known D A k b a.val) at eq
    rw [← Function.iterate_succ_apply' (f := (D : R → R)) a.val χ,
      observation_step D A k b w z, input_coefficient D A k hG _ ha] at eq
    change obsRow D A k a.val ⬝ᵥ residual D A k b w z = 0
    rcases lt_or_eq_of_le ha with lt | last
    · rw [ite_eq_right lt.ne, read_rows D A k hG b χ (a.val+1) (by omega)] at eq
      change _ = obsRow D A k (a.val+1) ⬝ᵥ w + known D A k b (a.val+1) +
        z * 0 + _ at eq
      linear_combination -eq
    · rw [last, ite_eq_left rfl] at eq
      rw [last]
      dsimp only [z, readInput, w] at eq ⊢
      linear_combination -eq
  have hn := congrArg (fun v => (obsMatrix D A k)⁻¹ *ᵥ v) null
  simp only [mulVec_mulVec, nonsing_inv_mul _ (obsMatrix_unit D A k hG), one_mulVec, mulVec_zero] at hn
  change dVec D w = A *ᵥ w + b + z • k
  unfold residual at hn
  linear_combination (norm := abel) hn

end Kernel
end RigidBodyFlatness.M3Completion
