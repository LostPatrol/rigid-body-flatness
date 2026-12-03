/- Explicit two-block height completion: split each horizontal double integrator with the shared spin. -/
module
public import RigidBodyFlatness.M3CompletionRightInverse
public import RigidBodyFlatness.M3Height
import Mathlib.Tactic

@[expose] public section
noncomputable section
open Matrix

namespace RigidBodyFlatness.M3.HeightChart

variable {R : Type*} [CommRing R] [Algebra ℝ R]

/-- State matrix of a single horizontal double integrator. -/
def drift (R : Type*) [CommRing R] : Matrix (Fin 2) (Fin 2) R := !![0, 1; 0, 0]

/-- Its one input multiplies the retained height acceleration. -/
def input (h : R) : Matrix (Fin 2) Unit R := fun i _ => ![0, h] i

/-- The selected pair of actual input columns is indexed by the first nonzero height order. -/
def indices (k : ℕ) : Fin 2 → ℕ × Unit := ![(k, ()), (k+1, ())]

/-- Square pivot used by both horizontal blocks. -/
def pivot (D : Derivation ℝ R R) (h : R) (k : ℕ) : Matrix (Fin 2) (Fin 2) R :=
  M3Completion.pickedMatrix D (drift R) (input h) (indices k)

/-- The actual scalar equation on a horizontal position and its slope. -/
def eqn (D : Derivation ℝ R R) (h : R) : R × R →+ R where
  toFun z := D (D z.1) - h * z.2
  map_zero' := by simp
  map_add' x y := by simp [mul_add]; abel

/-- Read the position and slope from the S1 right inverse with forcing only on acceleration. -/
def right (D : Derivation ℝ R R) (h : R) (k : ℕ) (w : R) : R × R :=
  let z := M3Completion.rightInverse D (drift R) (input h) (indices k) ![0,w]
  (z.1 0, z.2 ())

/-- The selected minor supplies a genuine differential right inverse for `D²x − h f`. -/
theorem right_eqn (D : Derivation ℝ R R) (h : R) (k : ℕ) (ok : IsUnit (pivot D h k).det) (w : R) :
    eqn D h (right D h k w) = w := by
  let z := M3Completion.rightInverse D (drift R) (input h) (indices k) ![0,w]
  have hh : M3Completion.plantOperator D (drift R) (input h) z = ![0,w] :=
    M3Completion.rightInverse_spec D _ _ _ ok _
  have hh0 := congrFun hh (0 : Fin 2)
  have hh1 := congrFun hh (1 : Fin 2)
  simp [M3Completion.plantOperator, drift, input, mulVec, dotProduct,
    Fin.sum_univ_two] at hh0 hh1
  change D (D (z.1 0)) - h * z.2 () = w
  rw [show D (z.1 0) = z.1 1 from sub_eq_zero.mp hh0]; exact hh1

/-- The two physical blocks carry their constant gravity forcings. The injective encoding
first combines block 1 with spin and then block 2 with the new first scalar. -/
def encode (D : Derivation ℝ R R) (h : R) (k : ℕ) (z₁ z₂ : R × R) (spin : R) : Fin 3 → R :=
  let a := z₁ + right D h k spin
  let b := z₂ + right D h k a.1
  ![a.2, b.1, b.2]

/-- Free outputs invert the two splittings in reverse order, recovering both original
position-slope pairs and the sole physical spin signal. -/
def decode (D : Derivation ℝ R R) (h : R) (k : ℕ) (g₁ g₂ : R) (y : Fin 3 → R) :
    (R × R) × (R × R) × R :=
  let b := (y 1, y 2)
  let a := (eqn D h b - g₂, y 0)
  let spin := eqn D h a - g₁
  (a - right D h k spin, b - right D h k a.1, spin)

/-- Reconstructing an arbitrary free triple satisfies both physical horizontal equations. -/
theorem decode_solves (D : Derivation ℝ R R) (h : R) (k : ℕ) (ok : IsUnit (pivot D h k).det)
    (g₁ g₂ : R) (y : Fin 3 → R) :
    eqn D h (decode D h k g₁ g₂ y).1 = g₁ ∧ eqn D h (decode D h k g₁ g₂ y).2.1 = g₂ := by
  simp [decode, map_sub, right_eqn D h k ok]

/-- Reading the three outputs from their reconstruction is the identity on free coordinates. -/
theorem encode_decode (D : Derivation ℝ R R) (h : R) (k : ℕ) (g₁ g₂ : R) (y : Fin 3 → R) :
    let z := decode D h k g₁ g₂ y
    encode D h k z.1 z.2.1 z.2.2 = y := by
  dsimp only; simp only [encode, decode, sub_add_cancel]
  funext i; fin_cases i <;> rfl

/-- Every solution of the two forced horizontal equations and every spin are recovered. -/
theorem decode_encode (D : Derivation ℝ R R) (h : R) (k : ℕ) (ok : IsUnit (pivot D h k).det)
    (g₁ g₂ : R) (z₁ z₂ : R × R) (spin : R)
    (e₁ : eqn D h z₁ = g₁) (e₂ : eqn D h z₂ = g₂) :
    decode D h k g₁ g₂ (encode D h k z₁ z₂ spin) = (z₁,z₂,spin) := by
  let a := z₁ + right D h k spin
  let b := z₂ + right D h k a.1
  have h₁ : eqn D h a - g₁ = spin := by simp [a, map_add, right_eqn D h k ok, e₁]
  have h₂ : eqn D h b - g₂ = a.1 := by simp [b, map_add, right_eqn D h k ok, e₂]
  let a' : R × R := (eqn D h b - g₂, a.2)
  have haa : a' = a := Prod.ext h₂ rfl
  change (a' - right D h k (eqn D h a' - g₁), b - right D h k a'.1, eqn D h a' - g₁) = _
  rw [haa, h₁]; simp [b, a]

end RigidBodyFlatness.M3.HeightChart
