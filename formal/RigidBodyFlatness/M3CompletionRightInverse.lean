/- Differential right inverse for an arbitrary invertible selection of controllability columns. -/
module
public import RigidBodyFlatness.M3CompletionObservation
import Mathlib.Tactic

@[expose] public section
noncomputable section
open Matrix

namespace RigidBodyFlatness.M3Completion

variable {R n μ : Type*} [CommRing R] [Algebra ℝ R]
  [Fintype n] [DecidableEq n] [Fintype μ] [DecidableEq μ]
variable (D : Derivation ℝ R R) (A : Matrix n n R) (B : Matrix n μ R)

/-- All input blocks of the actual controllability recurrence. -/
def columns : ℕ → Matrix n μ R
  | 0 => B
  | j+1 => A * columns j - dMat D (columns j)

/-- The differential operator for the original affine linear equation. -/
def plantOperator (p : (n → R) × (μ → R)) : n → R := dVec D p.1 - A *ᵥ p.1 - B *ᵥ p.2

/-- S1's U_j applied to a freely varying vector, preserving right composition by D. -/
def rightBlock : ℕ → (μ → R) → (n → R) × (μ → R)
  | 0, u => (0, -u)
  | j+1, u =>
    let previous := rightBlock j (dVec D u)
    (previous.1 - columns D A B j *ᵥ u, previous.2)

omit [DecidableEq n] [DecidableEq μ] in
/-- The right-block operator identity LU_j=C_j from the controllability recurrence. -/
theorem rightBlock_spec (j : ℕ) (u : μ → R) :
    plantOperator D A B (rightBlock D A B j u) = columns D A B j *ᵥ u := by
  induction j generalizing u with
  | zero =>
    have d0 : dVec D (0 : n → R) = 0 := funext fun _ => D.map_zero
    simp [plantOperator, rightBlock, columns, d0, mulVec_neg]
  | succ j ih =>
    let p := rightBlock D A B j (dVec D u)
    have prev : dVec D p.1 - A *ᵥ p.1 - B *ᵥ p.2 = columns D A B j *ᵥ dVec D u := ih _
    have dv : dVec D (p.1 - columns D A B j *ᵥ u) =
        dVec D p.1 - dVec D (columns D A B j *ᵥ u) := funext fun _ => D.map_sub _ _
    change dVec D (p.1 - columns D A B j *ᵥ u) - A *ᵥ (p.1 - columns D A B j *ᵥ u) - B *ᵥ p.2 =
      (A * columns D A B j - dMat D (columns D A B j)) *ᵥ u
    rw [dv, d_mulVec, mulVec_sub, sub_mulVec, ← mulVec_mulVec]
    linear_combination (norm := abel) prev

/-- Select a scalar column from a potentially different order and input for each state slot. -/
def pickedMatrix (I : n → ℕ × μ) : Matrix n n R :=
  fun i j => columns D A B (I j).1 i (I j).2

/-- The right inverse acts after the selected minor inverse; time-varying coefficients are
therefore differentiated in the prescribed order. -/
def rightInverse (I : n → ℕ × μ) (f : n → R) : (n → R) × (μ → R) :=
  let x := (pickedMatrix D A B I)⁻¹ *ᵥ f
  ∑ j, rightBlock D A B (I j).1 (Pi.single (I j).2 (x j))

omit [DecidableEq n] [DecidableEq μ] in
/-- Additivity of L makes a finite superposition of selected right blocks legitimate. -/
private theorem plantOperator_sum {ι : Type*} (s : Finset ι) (p : ι → (n → R) × (μ → R)) :
    plantOperator D A B (∑ i ∈ s, p i) = ∑ i ∈ s, plantOperator D A B (p i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have d0 : dVec D (0 : n → R) = 0 := funext fun _ => D.map_zero
    simp [plantOperator, d0]
  | insert j s h ih =>
    rw [Finset.sum_insert h, Finset.sum_insert h, ← ih]
    unfold plantOperator
    simp only [Prod.fst_add, Prod.snd_add, mulVec_add]
    have dd (x y : n → R) : dVec D (x+y) = dVec D x + dVec D y := funext fun _ => D.map_add _ _
    rw [dd]; abel

/-- A unit minor anywhere in the prefix produces a differential right inverse, including
nonconsecutive selected indices and repeated derivative orders on different inputs. -/
theorem rightInverse_spec (I : n → ℕ × μ) (hI : IsUnit (pickedMatrix D A B I).det) (f : n → R) :
    plantOperator D A B (rightInverse D A B I f) = f := by
  let x := (pickedMatrix D A B I)⁻¹ *ᵥ f
  rw [rightInverse, plantOperator_sum]
  simp_rw [rightBlock_spec]
  have he : (∑ j, columns D A B (I j).1 *ᵥ Pi.single (I j).2 (x j)) =
      pickedMatrix D A B I *ᵥ x := by
    funext i
    simp [Pi.smul_apply, mulVec_single, pickedMatrix, dotProduct, mulVec, mul_comm]
  rw [he, show pickedMatrix D A B I *ᵥ x = _ from
    (mulVec_mulVec _ _ _).trans (by rw [mul_nonsing_inv _ hI, one_mulVec])]

end RigidBodyFlatness.M3Completion
