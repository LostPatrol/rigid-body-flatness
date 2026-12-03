/- An arbitrary invertible column selection splits the chain into physical and omitted coordinates. -/
module
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Logic.Equiv.Set
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace RigidBodyFlatness.M3
open Matrix
open scoped Classical

variable {R ν α : Type*} [CommRing R] [Fintype ν] [DecidableEq ν] [Fintype α]

/-- The kernel-coordinate slots are exactly those not used by the selected minor. -/
abbrev Omitted (s : ν ↪ α) := ↥((Set.range s)ᶜ)

/-- A permutation of slots putting the chosen columns first. -/
def pivotSlots (s : ν ↪ α) : ν ⊕ Omitted s ≃ α :=
  ((Equiv.ofInjective s s.injective).sumCongr (Equiv.refl _)).trans (Equiv.Set.sumCompl (Set.range s))

/-- Reassemble a vector from its selected entries and omitted entries. -/
def joinSlots (s : ν ↪ α) (v : ν → R) (w : Omitted s → R) : α → R :=
  Sum.elim v w ∘ (pivotSlots s).symm

omit [CommRing R] [DecidableEq ν] [Fintype α] in
/-- The slot permutation reads either the selected or the omitted component without mixing them. -/
theorem joinSlots_pivot (s : ν ↪ α) (v : ν → R) (w : Omitted s → R) (t : ν ⊕ Omitted s) :
    joinSlots s v w (pivotSlots s t) = Sum.elim v w t := by simp [joinSlots]

omit [DecidableEq ν] in
/-- Regrouping the finite sum splits the physical projection into the two column blocks. -/
theorem mulVec_join (M : Matrix ν α R) (s : ν ↪ α) (v : ν → R) (w : Omitted s → R) :
    M.mulVec (joinSlots s v w) = (M.submatrix id s).mulVec v +
      (M.submatrix id Subtype.val).mulVec w := by
  funext i
  unfold Matrix.mulVec dotProduct
  rw [← (pivotSlots s).sum_comp (fun j => M i j * joinSlots s v w j), Fintype.sum_sum_type]
  simp only [joinSlots_pivot, Sum.elim_inl, Sum.elim_inr]
  rfl

/-- The coordinate transformation is x ↦ (Mx,Wx) with W an actual restriction of entries.
The inverse solves the selected square minor after subtracting the omitted contribution. -/
def pivotEquiv (M : Matrix ν α R) (s : ν ↪ α) (hu : IsUnit (M.submatrix id s).det) :
    (α → R) ≃ₗ[R] ((ν → R) × (Omitted s → R)) where
  toFun x := (M.mulVec x, fun j => x j.val)
  invFun p := joinSlots s ((M.submatrix id s)⁻¹.mulVec (p.1 - (M.submatrix id Subtype.val).mulVec p.2)) p.2
  map_add' x y := Prod.ext (mulVec_add M x y) rfl
  map_smul' a x := Prod.ext (mulVec_smul M a x) rfl
  left_inv x := by
    let w := fun j : Omitted s => x j.val
    have hj : joinSlots s (fun i => x (s i)) w = x := by
      funext i
      obtain ⟨i, rfl⟩ := (pivotSlots s).surjective i
      rw [joinSlots_pivot]
      cases i <;> rfl
    have hx := mulVec_join M s (fun i => x (s i)) w
    rw [hj] at hx
    change joinSlots s ((M.submatrix id s)⁻¹.mulVec (M.mulVec x - (M.submatrix id Subtype.val).mulVec w)) w = x
    rw [hx, add_sub_cancel_right, mulVec_mulVec, nonsing_inv_mul _ hu, one_mulVec, hj]
  right_inv p := by
    refine Prod.ext ?_ ?_
    · change M.mulVec (joinSlots s _ _) = p.1
      rw [mulVec_join, mulVec_mulVec, mul_nonsing_inv _ hu, one_mulVec, sub_add_cancel]
    · funext i
      have hi : (pivotSlots s) (.inr i) = i.val := rfl
      change joinSlots s _ _ i.val = _
      rw [← hi]
      simp [joinSlots]

/-- First projection of the stacked equivalence is precisely the chain matrix. -/
theorem pivotEquiv_fst (M : Matrix ν α R) (s : ν ↪ α) (hu : IsUnit (M.submatrix id s).det)
    (x : α → R) : (pivotEquiv M s hu x).1 = M.mulVec x := rfl

/-- The second projection only selects slots, so it commutes with entrywise differentiation. -/
theorem pivotEquiv_snd (M : Matrix ν α R) (s : ν ↪ α) (hu : IsUnit (M.submatrix id s).det)
    (x : α → R) (i : Omitted s) : (pivotEquiv M s hu x).2 i = x i.val := rfl

end RigidBodyFlatness.M3
