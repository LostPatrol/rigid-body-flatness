/- The two-sided S1 completion for an arbitrary finite controllability minor. -/
module
public import RigidBodyFlatness.M3CompletionInjection
public import RigidBodyFlatness.M3CompletionProjection
import Mathlib.Tactic

@[expose] public section
noncomputable section
open Matrix
namespace RigidBodyFlatness.M3Completion

variable {R n μ : Type*} [CommRing R] [Algebra ℝ R] [Fintype n] [Fintype μ]
variable {K dw : ℕ} {D : Derivation ℝ R R} {A : Matrix n n R} {B : Matrix n μ R}

/-- A solved scalar observation for the kernel equation, with an explicit inverse.
The two constructors below prove its laws in positive and zero dimension. -/
structure KernelRule (D : Derivation ℝ R R) (A : Matrix (Fin dw) (Fin dw) R) where
  /-- Injection vector in the kernel equation. -/
  k : Fin dw → R
  /-- Recover the physical scalar from a lifted state and the chain input. -/
  observe : (Fin dw → R) → R → R
  /-- Recover the lifted state and scalar chain input from the forcing and physical scalar. -/
  read : (Fin dw → R) → R → (Fin dw → R) × R
  /-- Reading a freely prescribed observation satisfies the projected differential equation. -/
  solves (b : Fin dw → R) (χ : R) :
    observe (read b χ).1 (read b χ).2 = χ ∧
    dVec D (read b χ).1 = A *ᵥ (read b χ).1 + b + (read b χ).2 • k
  /-- Every solution of that equation is identified by its observation. -/
  recovers (b w : Fin dw → R) (z : R) (hw : dVec D w = A *ᵥ w + b + z • k) :
    read b (observe w z) = (w,z)

/-- The empty kernel carries the remaining scalar signal directly. -/
def zeroRule (D : Derivation ℝ R R) (A : Matrix (Fin 0) (Fin 0) R) : KernelRule D A where
  k := 0
  observe _ z := z
  read _ χ := (0,χ)
  solves _ _ := ⟨rfl, Subsingleton.elim _ _⟩
  recovers _ _ _ _ := Prod.ext (Subsingleton.elim _ _) rfl

/-- Positive-dimensional S1 observation, using only the unit determinant of the computed G. -/
def positiveRule {d : ℕ} (D : Derivation ℝ R R) (A : Matrix (Fin (d+1)) (Fin (d+1)) R)
    (k : Fin (d+1) → R) (h : IsUnit (kernelMatrix D A k).det) : KernelRule D A where
  k := k
  observe w _ := observation D A k ⬝ᵥ w
  read b χ := (readState D A k b χ, readInput D A k b χ)
  solves := read_observe D A k h
  recovers b w z hd := Prod.ext (observe_read D A k h b w z hd).1 (observe_read D A k h b w z hd).2

namespace Split
variable (S : Split (chainMatrix D A B K) dw) (C : KernelRule D S.drift)

/-- From physical homogeneous variables and spin, compute the free chain block and scalar. -/
def homEncode (p : ((n → R) × (μ → R)) × R) : (μ → R) × R :=
  let wz := C.read (S.forcing p.1.1 p.1.2) p.2
  (block K (S.equiv.symm (p.1.1,wz.1)) 0, wz.2)

/-- From freely varying chain outputs, reconstruct the homogeneous motion and physical spin. -/
def homDecode (q : (μ → R) × R) : ((n → R) × (μ → R)) × R :=
  let o := S.offset C.k q.1 q.2
  let ξ := wordState D K q.1 o
  let u := wordInput D K q.1 o
  ((chainMatrix D A B K *ᵥ ξ,u), C.observe (S.restrict ξ) q.2)

/-- Every freely prescribed output gives a true projected motion and is recovered by observation. -/
theorem homogeneous_output (q : (μ → R) × R) :
    plantOperator D A B (S.homDecode C q).1 = 0 ∧ S.homEncode C (S.homDecode C q) = q := by
  let o := S.offset C.k q.1 q.2
  let ξ := wordState D K q.1 o
  let u := wordInput D K q.1 o
  let X := chainMatrix D A B K *ᵥ ξ
  let w := S.restrict ξ
  let χ := C.observe w q.2
  have first : block K ξ 0 = q.1 := rfl
  have h := (S.lift_iff C.k ξ u q.2).mp (by rw [first]; exact word_solves D K q.1 o)
  have rd : C.read (S.forcing X u) χ = (w,q.2) := C.recovers _ _ _ h.2
  have pair : S.equiv ξ = (X,w) := Prod.ext (S.fst ξ) (funext (S.snd ξ))
  have inv : S.equiv.symm (X,w) = ξ := by rw [← pair, S.equiv.symm_apply_apply]
  refine ⟨h.1, ?_⟩
  change (block K (S.equiv.symm (X,(C.read (S.forcing X u) χ).1)) 0,
    (C.read (S.forcing X u) χ).2) = q
  rw [rd, inv]
  exact Prod.ext first rfl

/-- Starting from any homogeneous motion and any physical spin recovers all original variables. -/
theorem homogeneous_motion (p : ((n → R) × (μ → R)) × R) (hp : plantOperator D A B p.1 = 0) :
    S.homDecode C (S.homEncode C p) = p := by
  rcases p with ⟨⟨X,u⟩,χ⟩
  let b := S.forcing X u
  let wz := C.read b χ
  let ξ := S.equiv.symm (X,wz.1)
  let y := block K ξ 0
  let o := S.offset C.k y wz.2
  have pr := S.projections X wz.1
  have h := C.solves b χ
  have hd : dVec D ξ = advance K ξ u + o := by
    apply (S.lift_iff C.k ξ u wz.2).mpr
    dsimp only [ξ]
    rw [pr.1, pr.2]
    exact ⟨hp,h.2⟩
  have blocks := word_recovers D K ξ o u hd
  change ((chainMatrix D A B K *ᵥ wordState D K y o, wordInput D K y o),
    C.observe (S.restrict (wordState D K y o)) wz.2) = ((X,u),χ)
  change wordState D K y o = ξ ∧ wordInput D K y o = u at blocks
  rw [blocks.1, blocks.2]
  exact Prod.ext (Prod.ext pr.1 rfl) ((congrArg (fun w => C.observe w wz.2) pr.2).trans h.1)

/-- The explicit homogeneous differential substitutions are mutually inverse. -/
def homogeneousEquiv :
    {p : ((n → R) × (μ → R)) × R // plantOperator D A B p.1 = 0} ≃ (μ → R) × R where
  toFun p := S.homEncode C p.val
  invFun q := ⟨S.homDecode C q, (S.homogeneous_output C q).1⟩
  left_inv p := Subtype.ext (S.homogeneous_motion C p.val p.property)
  right_inv q := (S.homogeneous_output C q).2

end Split

/-- Linearity of the physical differential operator with respect to addition of motion pairs. -/
theorem plantOperator_add (p q : (n → R) × (μ → R)) :
    plantOperator D A B (p+q) = plantOperator D A B p + plantOperator D A B q := by
  have dd : dVec D (p.1+q.1) = dVec D p.1 + dVec D q.1 := funext fun _ => D.map_add _ _
  simp only [plantOperator, Prod.fst_add, Prod.snd_add, dd, mulVec_add]
  abel

/-- Linearity in difference form for the shift into the homogeneous equation. -/
theorem plantOperator_sub (p q : (n → R) × (μ → R)) :
    plantOperator D A B (p-q) = plantOperator D A B p - plantOperator D A B q := by
  have h := plantOperator_add (D:=D) (A:=A) (B:=B) (p-q) q
  rw [sub_add_cancel] at h
  linear_combination (norm := abel) -h

/-- Subtract the computed differential right inverse of the forcing at the original spin.
The inverse adds it back at the recovered spin. -/
def affineShift (D : Derivation ℝ R R) (A : Matrix n n R) (B : Matrix n μ R)
    [DecidableEq n] [DecidableEq μ] (I : n → ℕ × μ) (hi : IsUnit (pickedMatrix D A B I).det)
    (f : R → n → R) :
    {p : ((n → R) × (μ → R)) × R // plantOperator D A B p.1 = f p.2} ≃
    {p : ((n → R) × (μ → R)) × R // plantOperator D A B p.1 = 0} where
  toFun p := ⟨(p.val.1 - rightInverse D A B I (f p.val.2),p.val.2), by
    change plantOperator D A B (_-_) = 0
    rw [plantOperator_sub, p.property, rightInverse_spec D A B I hi, sub_self]⟩
  invFun p := ⟨(p.val.1 + rightInverse D A B I (f p.val.2),p.val.2), by
    change plantOperator D A B (_+_) = _
    rw [plantOperator_add, p.property, rightInverse_spec D A B I hi, zero_add]⟩
  left_inv _ := Subtype.ext (Prod.ext (sub_add_cancel _ _) rfl)
  right_inv _ := Subtype.ext (Prod.ext (add_sub_cancel_right _ _) rfl)

/-- Differential-ring completion at one finite, arbitrarily placed unit minor. Both sides
are the actual motion and free-output types. The spin-dependent affine forcing is restored. -/
def completion (D : Derivation ℝ R R) (A : Matrix n n R) (B : Matrix n μ R)
    [DecidableEq n] [DecidableEq μ] (K : ℕ) (s : n ↪ Slot K μ)
    (hs : IsUnit ((chainMatrix D A B K).submatrix id s).det)
    (e : Fin dw ≃ M3.Omitted s)
    (C : KernelRule D (splitOfMinor (chainMatrix D A B K) s hs e).drift) (f : R → n → R) :
    {p : ((n → R) × (μ → R)) × R // plantOperator D A B p.1 = f p.2} ≃ (μ → R) × R :=
  let I := fun j => (K-(s j).1.val,(s j).2)
  (affineShift D A B I hs f).trans
    ((splitOfMinor (chainMatrix D A B K) s hs e).homogeneousEquiv C)

/-- Positive kernel specialization: the hypotheses are unit minors of the prefix and G. -/
def completionPositive {d : ℕ} (D : Derivation ℝ R R) (A : Matrix n n R) (B : Matrix n μ R)
    [DecidableEq n] [DecidableEq μ] (K : ℕ) (s : n ↪ Slot K μ)
    (hs : IsUnit ((chainMatrix D A B K).submatrix id s).det)
    (e : Fin (d+1) ≃ M3.Omitted s) (k : Fin (d+1) → R)
    (hk : IsUnit (kernelMatrix D (splitOfMinor (chainMatrix D A B K) s hs e).drift k).det)
    (f : R → n → R) :
    {p : ((n → R) × (μ → R)) × R // plantOperator D A B p.1 = f p.2} ≃ (μ → R) × R :=
  completion D A B K s hs e (positiveRule D _ k hk) f

/-- Empty kernel specialization: the selected prefix alone suffices and spin passes directly. -/
def completionZero (D : Derivation ℝ R R) (A : Matrix n n R) (B : Matrix n μ R)
    [DecidableEq n] [DecidableEq μ] (K : ℕ) (s : n ↪ Slot K μ)
    (hs : IsUnit ((chainMatrix D A B K).submatrix id s).det)
    (e : Fin 0 ≃ M3.Omitted s) (f : R → n → R) :
    {p : ((n → R) × (μ → R)) × R // plantOperator D A B p.1 = f p.2} ≃ (μ → R) × R :=
  completion D A B K s hs e (zeroRule D _) f

/-- A fixed reference and a centered time coordinate construct the scalar observation in every
dimension. Only the reference values of the coefficient jets enter the chosen polynomial. -/
def centeredRule (D : Derivation ℝ R R) (ev : R →ₐ[ℝ] ℝ) (t : R)
    (ht : ev t=0) (hDt : D t=1) (unitAt : ∀ a : R, ev a ≠ 0 → IsUnit a) :
    (d : ℕ) → (A : Matrix (Fin d) (Fin d) R) → KernelRule D A
  | 0, A => zeroRule D A
  | d+1, A => by
    let k := injection D A ev t (d+1)
    have hg : (kernelMatrix D A k).map ev = 1 := injection_identity D A ev t ht hDt
    apply positiveRule D A k (unitAt _ ?_)
    rw [AlgHom.map_det]
    change ((kernelMatrix D A k).map ev).det ≠ 0
    rw [hg, det_one]
    exact one_ne_zero

/-- In a ring of local smooth germs (or formal time series), the sole rank hypothesis for the
completed two-sided substitution is a nonzero selected minor at the reference. -/
def completionAt (D : Derivation ℝ R R) (A : Matrix n n R) (B : Matrix n μ R)
    [DecidableEq n] [DecidableEq μ] (ev : R →ₐ[ℝ] ℝ) (t : R) (ht : ev t=0) (hDt : D t=1)
    (unitAt : ∀ a : R, ev a ≠ 0 → IsUnit a) (K : ℕ) (s : n ↪ Slot K μ)
    (hs : ev ((chainMatrix D A B K).submatrix id s).det ≠ 0) (f : R → n → R) :
    {p : ((n → R) × (μ → R)) × R // plantOperator D A B p.1 = f p.2} ≃ (μ → R) × R := by
  classical
  let e := (Fintype.equivFin (M3.Omitted s)).symm
  let C := centeredRule D ev t ht hDt unitAt _ (splitOfMinor (chainMatrix D A B K) s (unitAt _ hs) e).drift
  exact completion D A B K s (unitAt _ hs) e C f

/-- On real Taylor series the formal derivative and indeterminate supply all local-ring data. -/
def completionSeries (A : Matrix n n (PowerSeries ℝ)) (B : Matrix n μ (PowerSeries ℝ))
    [DecidableEq n] [DecidableEq μ] (K : ℕ) (s : n ↪ Slot K μ)
    (hs : seriesCenter ((chainMatrix PowerSeries.derivative A B K).submatrix id s).det ≠ 0)
    (f : PowerSeries ℝ → n → PowerSeries ℝ) :
    {p : ((n → PowerSeries ℝ) × (μ → PowerSeries ℝ)) × PowerSeries ℝ //
      plantOperator PowerSeries.derivative A B p.1 = f p.2} ≃ (μ → PowerSeries ℝ) × PowerSeries ℝ :=
  completionAt PowerSeries.derivative A B seriesCenter PowerSeries.X PowerSeries.constantCoeff_X
    PowerSeries.derivative_X (fun _ h => PowerSeries.isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr h))
    K s hs f

end RigidBodyFlatness.M3Completion
