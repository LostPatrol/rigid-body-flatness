/- Naturality of the finite differential right inverse and height shear under differential substitution. -/
module
public import RigidBodyFlatness.M3HeightChartShear

@[expose] public section
noncomputable section
open Matrix

namespace RigidBodyFlatness.M3Completion

variable {R S n μ : Type*} [CommRing R] [CommRing S] [Algebra ℝ R] [Algebra ℝ S]
  [Fintype n] [DecidableEq n] [Fintype μ] [DecidableEq μ]
variable (D : Derivation ℝ R R) (E : Derivation ℝ S S) (φ : R →+* S)
  (comm : ∀ a, φ (D a) = E (φ a)) (A : Matrix n n R) (B : Matrix n μ R)

/-- Finite vectors are mapped coefficientwise through a substitution. -/
def mapVec (ι : Type*) (φ : R →+* S) : (ι → R) →+ (ι → S) where
  toFun v := φ ∘ v
  map_zero' := by ext; simp
  map_add' v w := by ext; simp

include comm in
omit [DecidableEq n] [Fintype μ] [DecidableEq μ] in
/-- Columns obtained by the actual recurrence commute with differential substitution. -/
theorem columns_map (k : ℕ) : (columns D A B k).map φ = columns E (A.map φ) (B.map φ) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    ext i j; change φ ((A * columns D A B k) i j - D (columns D A B k i j)) = _
    simp only [columns, dMat, Matrix.sub_apply, map_sub, comm, ← ih, Matrix.map_apply,
      Matrix.mul_apply, map_sum, map_mul]

include comm in
omit [DecidableEq n] [Fintype μ] [DecidableEq μ] in
/-- A selection can involve different nonconsecutive orders: each entry still substitutes exactly. -/
theorem pickedMatrix_map (I : n → ℕ × μ) :
    (pickedMatrix D A B I).map φ = pickedMatrix E (A.map φ) (B.map φ) I := by
  ext i j; exact congrFun (congrFun (columns_map D E φ comm A B (I j).1) i) (I j).2

omit [Algebra ℝ R] [Algebra ℝ S] in
/-- A matrix with unit determinant has a unique inverse, hence its substituted inverse
is precisely the inverse of the substituted matrix, including over local rings of germs. -/
theorem matrix_inv_map (M : Matrix n n R) (hM : IsUnit M.det) :
    M⁻¹.map φ = (M.map φ)⁻¹ := by
  apply (inv_eq_left_inv ?_).symm
  rw [← Matrix.map_mul, nonsing_inv_mul M hM, Matrix.map_one _ (map_zero φ) (map_one φ)]

include comm in
omit [DecidableEq n] [DecidableEq μ] in
/-- Substitution carries the recurrence for the right blocks into exactly the same recurrence. -/
theorem rightBlock_map (k : ℕ) (u : μ → R) :
    ((mapVec n φ).prodMap (mapVec μ φ)) (rightBlock D A B k u) =
      rightBlock E (A.map φ) (B.map φ) k (φ ∘ u) := by
  induction k generalizing u with
  | zero => refine Prod.ext ?_ ?_ <;> funext i <;> simp [rightBlock, mapVec]
  | succ k ih =>
    have hdu : φ ∘ dVec D u = dVec E (φ ∘ u) := funext fun i => comm (u i)
    have hp := ih (dVec D u)
    rw [hdu] at hp
    refine Prod.ext ?_ ?_
    rotate_left
    · have hs := congrArg (fun v : (n → S) × (μ → S) => v.2) hp
      exact hs
    funext i
    have hi := congrArg (fun v : (n → S) × (μ → S) => v.1 i) hp
    change φ ((rightBlock D A B k (dVec D u)).1 i - (columns D A B k *ᵥ u) i) = _
    rw [map_sub, φ.map_mulVec, columns_map D E φ comm]
    exact congrArg (fun a => a - (columns E (A.map φ) (B.map φ) k *ᵥ (φ ∘ u)) i) hi

include comm in
/-- Naturality of S1's complete right inverse uses invertibility only on the starting side. -/
theorem rightInverse_map (I : n → ℕ × μ) (ok : IsUnit (pickedMatrix D A B I).det) (w : n → R) :
    ((mapVec n φ).prodMap (mapVec μ φ)) (rightInverse D A B I w) =
      rightInverse E (A.map φ) (B.map φ) I (φ ∘ w) := by
  unfold rightInverse; rw [map_sum]
  apply Finset.sum_congr rfl; intro j _
  rw [rightBlock_map D E φ comm]
  congr 1
  funext i
  have hx := φ.map_mulVec (pickedMatrix D A B I)⁻¹ w j
  rw [matrix_inv_map φ _ ok, pickedMatrix_map D E φ comm] at hx
  by_cases h : i = (I j).2
  · subst i; simpa using hx
  · simp [Function.comp_apply, Pi.single_eq_of_ne h]

end RigidBodyFlatness.M3Completion

namespace RigidBodyFlatness.M3.HeightChart
open M3Completion

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra ℝ R] [Algebra ℝ S]
  (D : Derivation ℝ R R) (E : Derivation ℝ S S) (φ : R →+* S)
  (comm : ∀ a, φ (D a) = E (φ a))

omit [Algebra ℝ R] [Algebra ℝ S] in
/-- Scalar height drift and input map identically under substitution of the height signal. -/
private theorem map_drift : (drift R).map φ = drift S := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [drift]

omit [Algebra ℝ R] [Algebra ℝ S] in
/-- The input slot contains the height itself in precisely the acceleration row. -/
private theorem map_input (h : R) : (input h).map φ = input (φ h) := by
  ext i j; fin_cases i <;> simp [input]

include comm

/-- The determinant of the chosen two columns substitutes entrywise. -/
theorem map_pivot (h : R) (k : ℕ) : (pivot D h k).map φ = pivot E (φ h) k :=
  (pickedMatrix_map D E φ comm _ _ _).trans (by rw [map_drift, map_input]; rfl)

/-- Physical and free realizations of the scalar right inverse have identical substituted coefficients. -/
theorem map_right (h : R) (k : ℕ) (ok : IsUnit (pivot D h k).det) (w : R) :
    Prod.map φ φ (right D h k w) = right E (φ h) k (φ w) := by
  have ht : φ ∘ (![0, w] : Fin 2 → R) = ![0,φ w] := by funext i; fin_cases i <;> simp
  have hr := rightInverse_map D E φ comm (drift R) (input h) (indices k) ok ![0,w]
  rw [map_drift, map_input, ht] at hr
  exact congrArg (fun v : (Fin 2 → S) × (Unit → S) => (v.1 0, v.2 ())) hr

/-- The scalar horizontal equation commutes with differential substitution. -/
theorem map_eqn (h : R) (z : R × R) : φ (eqn D h z) = eqn E (φ h) (Prod.map φ φ z) := by
  simp [eqn, comm]

/-- Substitution of a pair obtained by adding a differential right inverse. -/
private theorem map_add_right (h : R) (k : ℕ) (ok : IsUnit (pivot D h k).det) (p : R × R) (w : R) :
    Prod.map φ φ (p + right D h k w) = Prod.map φ φ p + right E (φ h) k (φ w) := by
  rw [← map_right D E φ comm _ _ ok]
  exact Prod.ext (map_add φ _ _) (map_add φ _ _)

/-- Encoding the physical horizontal blocks and spin is natural for both substitutions. -/
theorem map_encode (h : R) (k : ℕ) (ok : IsUnit (pivot D h k).det) (z₁ z₂ : R × R) (spin : R) :
    φ ∘ encode D h k z₁ z₂ spin =
      encode E (φ h) k (Prod.map φ φ z₁) (Prod.map φ φ z₂) (φ spin) := by
  let a := z₁ + right D h k spin
  let a' := Prod.map φ φ z₁ + right E (φ h) k (φ spin)
  have ha : Prod.map φ φ a = a' := map_add_right D E φ comm _ _ ok _ _
  have h₁ : φ a.1 = a'.1 := congrArg Prod.fst ha
  have hb := map_add_right D E φ comm _ _ ok z₂ a.1
  rw [h₁] at hb
  funext i; fin_cases i
  · exact congrArg Prod.snd ha
  · exact congrArg Prod.fst hb
  · exact congrArg Prod.snd hb

/-- Decoding commutes with a differential substitution, including both gravity constants. -/
theorem map_decode (h : R) (k : ℕ) (ok : IsUnit (pivot D h k).det) (g₁ g₂ : R) (y : Fin 3 → R) :
    Prod.map (Prod.map φ φ) (Prod.map (Prod.map φ φ) φ) (decode D h k g₁ g₂ y) =
      decode E (φ h) k (φ g₁) (φ g₂) (φ ∘ y) := by
  let b := (y 1, y 2)
  let b' := Prod.map φ φ b
  let a := (eqn D h b - g₂, y 0)
  let a' := (eqn E (φ h) b' - φ g₂, φ (y 0))
  have ha : Prod.map φ φ a = a' :=
    Prod.ext (by change φ (eqn D h b - g₂) = _; rw [map_sub, map_eqn D E φ comm]) rfl
  have h₁ : φ a.1 = a'.1 := congrArg Prod.fst ha
  have hs : φ (eqn D h a - g₁) = eqn E (φ h) a' - φ g₁ := by
    rw [map_sub, map_eqn D E φ comm, ha]
  have hsub (p : R × R) (w : R) : Prod.map φ φ (p - right D h k w) =
      Prod.map φ φ p - right E (φ h) k (φ w) := by
    rw [← map_right D E φ comm _ _ ok]
    exact Prod.ext (map_sub φ _ _) (map_sub φ _ _)
  have hfst := hsub a (eqn D h a - g₁)
  have hsnd := hsub b a.1
  rw [ha, hs] at hfst
  rw [h₁] at hsnd
  exact Prod.ext hfst (Prod.ext hsnd hs)

end RigidBodyFlatness.M3.HeightChart
