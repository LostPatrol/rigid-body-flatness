/- The finite companion chain, its physical projection, and recovery of all lifted slots. -/
module
public import RigidBodyFlatness.M3CompletionRightInverse
public import RigidBodyFlatness.M3Pivot
public import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic

@[expose] public section
noncomputable section
open Matrix
namespace RigidBodyFlatness.M3Completion

variable {R n μ : Type*} [CommRing R] [Algebra ℝ R] [Fintype n] [Fintype μ]
variable (D : Derivation ℝ R R) (A : Matrix n n R) (B : Matrix n μ R) (K : ℕ)

/-- Lifted scalar coordinates consist of an order slot and one input component. -/
abbrev Slot (K : ℕ) (μ : Type*) := Fin (K+1) × μ

/-- The finite prefix written in decreasing derivative order, as in S1. -/
def chainMatrix : Matrix n (Slot K μ) R := fun i q => columns D A B (K-q.1.val) i q.2

/-- Read one original-input-sized block of the lifted vector. -/
def block (ξ : Slot K μ → R) (i : Fin (K+1)) : μ → R := fun a => ξ (i,a)

/-- Compute Sξ+E_l u, including the last block of the finite chain. -/
def advance (ξ : Slot K μ → R) (u : μ → R) (q : Slot K μ) : R :=
  if h : q.1.val < K then ξ (⟨q.1.val+1, by omega⟩, q.2) else u q.2

/-- Split the physical projection into the ordered blocks of the prefix. -/
theorem chainMatrix_blocks (ξ : Slot K μ → R) :
    chainMatrix D A B K *ᵥ ξ = ∑ i : Fin (K+1), columns D A B (K-i.val) *ᵥ block K ξ i := by
  funext i
  simp [chainMatrix, block, mulVec, dotProduct, Fintype.sum_prod_type, Finset.sum_apply]

/-- Entrywise differentiation commutes with the finite summation over the lift. -/
private theorem dVec_sum {ι κ : Type*} [Fintype ι] (f : ι → κ → R) :
    dVec D (∑ i, f i) = ∑ i, dVec D (f i) := by
  funext j; simp [dVec, Finset.sum_apply]

/-- Each differentiated prefix block contributes the next controllability column. -/
private theorem differentiate_blocks (ξ : Slot K μ → R) :
    dVec D (chainMatrix D A B K *ᵥ ξ) +
        ∑ i : Fin (K+1), columns D A B (K-i.val+1) *ᵥ block K ξ i =
      A *ᵥ (chainMatrix D A B K *ᵥ ξ) + chainMatrix D A B K *ᵥ dVec D ξ := by
  simp only [chainMatrix_blocks, dVec_sum, Matrix.mulVec_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [d_mulVec, columns, sub_mulVec, ← mulVec_mulVec]
  change _ = _ + columns D A B (K-i.val) *ᵥ dVec D (block K ξ i)
  abel

/-- The shifted chain supplies the interior blocks and the physical input at its last slot. -/
private theorem shift_blocks (ξ : Slot K μ → R) (u : μ → R) :
    columns D A B (K+1) *ᵥ block K ξ 0 + chainMatrix D A B K *ᵥ advance K ξ u =
      (∑ i : Fin (K+1), columns D A B (K-i.val+1) *ᵥ block K ξ i) + B *ᵥ u := by
  rw [chainMatrix_blocks, Fin.sum_univ_castSucc, Fin.sum_univ_succ
    (fun i : Fin (K+1) => columns D A B (K-i.val+1) *ᵥ block K ξ i)]
  have last : block K (advance K ξ u) (Fin.last K) = u := by
    funext a; simp [block, advance]
  have mid (i : Fin K) : block K (advance K ξ u) i.castSucc = block K ξ i.succ := by
    funext a; simp [block, advance, i.isLt]; rfl
  have c0 : columns D A B 0 = B := rfl
  simp only [last, mid, Fin.val_last, Nat.sub_self, c0, Fin.val_zero, Nat.sub_zero,
    Fin.val_castSucc, Fin.val_succ, add_assoc]
  congr 2
  apply Finset.sum_congr rfl
  intro i _
  rw [show K-(i.val+1)+1 = K-i.val by omega]

/-- Applying M to the actual lifted residual gives exactly the original homogeneous ODE
residual. The derivative of M is accounted for by the controllability recurrence. -/
theorem project_residual (ξ offset : Slot K μ → R) (u : μ → R)
    (hoff : chainMatrix D A B K *ᵥ offset = columns D A B (K+1) *ᵥ block K ξ 0) :
    chainMatrix D A B K *ᵥ (dVec D ξ - advance K ξ u - offset) =
      plantOperator D A B (chainMatrix D A B K *ᵥ ξ, u) := by
  simp only [mulVec_sub, hoff, plantOperator]
  linear_combination (norm := abel) -(differentiate_blocks D A B K ξ) - (shift_blocks D A B K ξ u)

/-- Generate each successive lifted block by one derivative and subtraction of its injection. -/
def word (y : μ → R) (offset : Slot K μ → R) : ℕ → μ → R
  | 0 => y
  | j+1 => dVec D (word y offset j) - if h : j < K+1 then block K offset ⟨j,h⟩ else 0

/-- The reconstructed lifted state uses only the first K derivatives in the finite recurrence. -/
def wordState (y : μ → R) (offset : Slot K μ → R) : Slot K μ → R :=
  fun q => word D K y offset q.1.val q.2

/-- The final block recurrence reconstructs the input at derivative order K+1. -/
def wordInput (y : μ → R) (offset : Slot K μ → R) : μ → R := word D K y offset (K+1)

omit [Fintype μ] in
/-- Every freely chosen first block gives an exact solution of the finite lifted chain. -/
theorem word_solves (y : μ → R) (offset : Slot K μ → R) :
    dVec D (wordState D K y offset) = advance K (wordState D K y offset)
      (wordInput D K y offset) + offset := by
  funext ⟨i,a⟩
  have key : word D K y offset (i.val+1) a = D (word D K y offset i.val a) - offset (i,a) := by
    simp [word, i.isLt, dVec, block]
  by_cases hi : i.val < K
  · simp only [dVec, wordState, Pi.add_apply, advance, dite_eq_left hi, key, sub_add_cancel]
  · have hil : i.val = K := by omega
    simp only [dVec, wordState, Pi.add_apply, advance, dite_eq_right hi, wordInput, ← hil, key,
      sub_add_cancel]

omit [Fintype μ] in
/-- Starting from a solution of the chain recovers each of its blocks and the physical input. -/
theorem word_recovers (ξ offset : Slot K μ → R) (u : μ → R)
    (h : dVec D ξ = advance K ξ u + offset) :
    wordState D K (block K ξ 0) offset = ξ ∧ wordInput D K (block K ξ 0) offset = u := by
  let y := block K ξ 0
  have slots (j : ℕ) (hj : j < K+1) : word D K y offset j = block K ξ ⟨j,hj⟩ := by
    induction j with
    | zero => rfl
    | succ j ih =>
      have ij : j < K := by omega
      have hj' : j < K+1 := by omega
      rw [word, dite_eq_left hj', ih hj']
      funext a
      have eq := congrFun h (⟨j,hj'⟩,a)
      simpa [dVec, block, advance, ij] using congrArg (fun r => r-offset (⟨j,hj'⟩,a)) eq
  constructor
  · funext ⟨i,a⟩; exact congrFun (slots i.val i.isLt) a
  · change word D K y offset (K+1) = u
    rw [word, dite_eq_left (by omega : K < K+1), slots K (by omega)]
    funext a
    have eq := congrFun h (Fin.last K,a)
    change D (ξ (Fin.last K,a)) - offset (Fin.last K,a) = u a
    simpa [advance, dVec] using congrArg (fun r => r-offset (Fin.last K,a)) eq

end RigidBodyFlatness.M3Completion
