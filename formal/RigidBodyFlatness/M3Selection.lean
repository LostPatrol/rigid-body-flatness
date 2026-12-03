/- A full formal axis rank selects an invertible minor of a finite, possibly nonconsecutive prefix. -/
module
public import RigidBodyFlatness.Statements
public import Mathlib.LinearAlgebra.Basis.Prod
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace RigidBodyFlatness.M3
open Matrix Module Submodule Set

/-- Coordinates of a translational state: position first, then velocity. -/
def translationCoords : (V3 × V3) ≃ₗ[ℝ] (Fin 6 → ℝ) :=
  (((Pi.basisFun ℝ (Fin 3)).prod (Pi.basisFun ℝ (Fin 3))).reindex finSumFinEquiv).equivFun

/-- Select independent original column indices from any spanning family, without an ordering assumption. -/
theorem exists_column_minor {ι : Type*} {n : ℕ} (c : ι → Fin n → ℝ)
    (hs : span ℝ (range c) = ⊤) :
    ∃ s : Fin n ↪ ι, (Matrix.of fun a b => c (s b) a).det ≠ 0 := by
  classical
  obtain ⟨κ, f, hf, hspan, hli⟩ := exists_linearIndependent' ℝ c
  let B := Basis.mk hli (by rw [hspan, hs] : ⊤ ≤ span ℝ (range (c ∘ f)))
  let : Fintype κ := FiniteDimensional.fintypeBasisIndex B
  have hcard : Fintype.card κ = n := by
    simpa using (finrank_eq_card_basis B).symm
  let e : Fin n ≃ κ := (Fintype.equivFinOfCardEq hcard).symm
  let s : Fin n ↪ ι := e.toEmbedding.trans ⟨f, hf⟩
  refine ⟨s, ?_⟩
  apply isUnit_iff_ne_zero.mp
  apply (isUnit_iff_isUnit_det _).mp
  apply linearIndependent_col_iff_isUnit.mp
  exact hli.comp e e.injective

/-- The selected axis matrix uses the actual columns of the original physical jet. -/
def axisMinor (P : Plant) (j : MotionJet) (s : Fin 6 → ℕ) : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.of fun a b => translationCoords (axisColumn P (s b) (motionPrefix (s b) j.val)) a

/-- All six selected columns belong to one finite prefix. They may have arbitrary gaps. -/
theorem axisRank_six_select (P : Plant) (j : MotionJet) (hr : axisRank P j = 6) :
    ∃ (K : ℕ) (s : Fin 6 ↪ ℕ), (∀ i, s i ≤ K) ∧ (axisMinor P j s).det ≠ 0 := by
  classical
  let c := fun k => axisColumn P k (motionPrefix k j.val)
  have hs : span ℝ (range c) = ⊤ := Submodule.eq_top_of_finrank_eq (by
    simpa [axisRank, c, V3, Module.finrank_prod] using hr)
  have ht : span ℝ (range (translationCoords ∘ c)) = ⊤ := by
    rw [Set.range_comp]
    change span ℝ (translationCoords.toLinearMap '' range c) = ⊤
    rw [← Submodule.map_span, hs, Submodule.map_top]
    exact LinearMap.range_eq_top.mpr translationCoords.surjective
  obtain ⟨s, hdet⟩ := exists_column_minor (translationCoords ∘ c) ht
  exact ⟨Finset.univ.sup (fun i => s i), s, fun i => Finset.le_sup (Finset.mem_univ i), hdet⟩

end RigidBodyFlatness.M3
