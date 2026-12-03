/- Taylor coefficient determinant for the high-order slope perturbation of round9 §6.2. -/
module

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Tactic.FinCases

/-! # The six-column Taylor minor of the perturbed slopes

In round9, §6.2 (`sec:local-orders`, `eq:perturb`), the inputs `f₁` and `f₂`
are ordinary Taylor coefficient sequences in the time variable `s`. The
polynomial variable `X` below is the perturbation amplitude, independent of `s`.
-/

@[expose] public section

namespace RigidBodyFlatness.Perturbation

open Polynomial

noncomputable section

/-- Coefficients of `f(s) + ε s^d` for an arbitrary coefficient sequence `f`. -/
def addMonomial {R : Type*} [AddZeroClass R] (f : ℕ → R) (d : ℕ) (ε : R) (n : ℕ) : R :=
  f n + if n = d then ε else 0

/-- Multiplying a time series by `s` shifts its coefficient sequence one place. -/
def timesS {R : Type*} [Zero R] (f : ℕ → R) : ℕ → R
  | 0 => 0
  | n + 1 => f n

/-- Taylor degrees of the six selected rows, in the order of the manuscript. -/
def rowDegree (N : ℕ) : Fin 6 → ℕ := ![0, 1, N + 2, N + 3, N + 5, N + 6]

/-- The selected coefficient matrix, with columns `1, s, f̃₁, s f̃₁, f̃₂, s f̃₂`. -/
def coefficientMatrix {R : Type*} [CommRing R] (N : ℕ) (f₁ f₂ : ℕ → R) (ε : R) :
    Matrix (Fin 6) (Fin 6) R := fun i =>
  let n := rowDegree N i
  let g₁ := addMonomial f₁ (N + 2) ε
  let g₂ := addMonomial f₂ (N + 5) ε
  ![if n = 0 then 1 else 0, if n = 1 then 1 else 0, g₁ n, timesS g₁ n, g₂ n, timesS g₂ n]

/-- The same determinant taken with `X` as the perturbation and real constant coefficients. -/
def minorPolynomial (N : ℕ) (f₁ f₂ : ℕ → ℝ) : ℝ[X] :=
  (coefficientMatrix N (C ∘ f₁) (C ∘ f₂) X).det

/-- Laplace expansion along a first column equal to the first coordinate vector. -/
private theorem det_drop_first {R : Type*} [CommRing R] {n : ℕ}
    (M : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (h₀ : M 0 0 = 1)
    (h : ∀ i : Fin n, M i.succ 0 = 0) : M.det = (M.submatrix Fin.succ Fin.succ).det := by
  rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ]
  simp [h₀, h]

/-- The final four indices of the selected matrix, used for both rows and columns. -/
private def lastFour (i : Fin 4) : Fin 6 := i.succ.succ

/-- After removing the two unit columns, the four added time monomials contribute
`X` precisely on the diagonal. The remaining entries are the unperturbed coefficients. -/
private theorem highBlock_eq_charmatrix (N : ℕ) (f₁ f₂ : ℕ → ℝ) :
    (coefficientMatrix N (C ∘ f₁) (C ∘ f₂) X).submatrix lastFour lastFour =
      (-(coefficientMatrix N f₁ f₂ 0).submatrix lastFour lastFour).charmatrix := by
  ext i j : 2
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.submatrix_apply, lastFour, coefficientMatrix, rowDegree,
      addMonomial, timesS, add_comm]

/-- Expanding the original determinant along the two monomial columns gives the
characteristic polynomial of the negative unperturbed lower-right block. -/
private theorem minorPolynomial_eq_charpoly (N : ℕ) (f₁ f₂ : ℕ → ℝ) :
    minorPolynomial N f₁ f₂ =
      (-(coefficientMatrix N f₁ f₂ 0).submatrix lastFour lastFour).charpoly := by
  let M := coefficientMatrix N (C ∘ f₁) (C ∘ f₂) X
  change M.det = _
  rw [det_drop_first M (by simp [M, coefficientMatrix, rowDegree]) (by
    intro i
    fin_cases i <;> simp [M, coefficientMatrix, rowDegree])]
  rw [det_drop_first (M.submatrix Fin.succ Fin.succ) (by rfl) (by
    intro i
    fin_cases i <;> simp [M, Matrix.submatrix_apply, coefficientMatrix, rowDegree])]
  exact congrArg Matrix.det (highBlock_eq_charmatrix N f₁ f₂)

/-- For arbitrary slope coefficients and every `N ≥ 2`, the specified determinant
has degree four in the perturbation amplitude and leading coefficient one. -/
theorem minor_degree_leadingCoeff (N : ℕ) (_hN : 2 ≤ N) (f₁ f₂ : ℕ → ℝ) :
    (minorPolynomial N f₁ f₂).natDegree = 4 ∧ (minorPolynomial N f₁ f₂).leadingCoeff = 1 := by
  rw [minorPolynomial_eq_charpoly N f₁ f₂]
  exact ⟨by simp, Matrix.charpoly_monic _⟩

/-- Evaluation at a real amplitude commutes with forming the actual six-column minor. -/
theorem eval_minorPolynomial (N : ℕ) (f₁ f₂ : ℕ → ℝ) (ε : ℝ) :
    (minorPolynomial N f₁ f₂).eval ε = (coefficientMatrix N f₁ f₂ ε).det := by
  rw [minorPolynomial, ← Polynomial.coe_evalRingHom, RingHom.map_det]
  congr 1
  ext i j : 2
  fin_cases j <;> cases h : rowDegree N i <;>
    simp [Matrix.map_apply, coefficientMatrix, h, addMonomial, timesS, apply_ite]
  all_goals split <;> simp_all

/-- Every positive radius admits a nonzero real perturbation inside the radius
for which the determinant of the six real Taylor columns is nonzero. -/
theorem exists_small_nonzero_minor (N : ℕ) (hN : 2 ≤ N) (f₁ f₂ : ℕ → ℝ)
    (r : ℝ) (hr : 0 < r) :
    ∃ ε : ℝ, ε ≠ 0 ∧ |ε| < r ∧ (coefficientMatrix N f₁ f₂ ε).det ≠ 0 := by
  let p := minorPolynomial N f₁ f₂
  have hp : p ≠ 0 := (show p.Monic from (minor_degree_leadingCoeff N hN f₁ f₂).2).ne_zero
  obtain ⟨ε, hε, hroot⟩ := (Set.Ioo_infinite hr).exists_notMem_finset p.roots.toFinset
  refine ⟨ε, hε.1.ne', by simpa only [abs_of_pos hε.1] using hε.2, ?_⟩
  rw [← eval_minorPolynomial]
  exact fun hz => hroot (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hp).mpr hz))

end

end RigidBodyFlatness.Perturbation
