/- Formal Taylor substitution for finite observables of the original Newton--Euler jet.
All derivatives are taken with the plant Cartan field; the proof uses only tangents at points. -/
module
public import RigidBodyFlatness.Prolongation
public import RigidBodyFlatness.Height
import Mathlib.Tactic

@[expose] public section
noncomputable section
open PowerSeries
open scoped ContDiff Matrix.Norms.Elementwise

namespace RigidBodyFlatness.M3

open Prolongation

/-- Scalar Taylor series centered at the physical time of a raw motion jet. -/
abbrev Series := PowerSeries ℝ

/-- Taylor substitution of a finite-level observable, with factorial-normalized coefficients. -/
def sourceTaylor (P : Plant) (n : ℕ) (f : MotionLevel n → ℝ) (j : MotionData) : Series :=
  PowerSeries.mk fun k => plantIter P n f k (motionPrefix (n + k) j) / k.factorial

/-- A formal lift has the correct value and each Taylor coefficient differentiates along
every raw Cartan tangent to the corresponding coefficient of the formal derivative. -/
structure IsSourceTaylor (P : Plant) (f : MotionData → ℝ) (S : MotionData → Series) : Prop where
  value : ∀ j, constantCoeff (S j) = f j
  along : ∀ {j γ}, PlantCurveAt P γ j → ∀ k : ℕ,
    HasDerivAt (fun s => coeff k (S (γ s))) (coeff k (derivative (S j))) 0

/-- Raw motion data admit an ambient Cartan tangent at every point. -/
def ambientProbe (P : Plant) (j : MotionData) (s : ℝ) : MotionData where
  time := j.time + s
  state := j.state + s • P.rhs j.state (j.rotor 0)
  rotor k := j.rotor k + s • j.rotor (k + 1)

theorem ambientProbe_curve (P : Plant) (j : MotionData) : PlantCurveAt P (ambientProbe P j) j := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · cases j; simp [ambientProbe]
  · apply (hasDerivAt_const_add_iff _).2; exact hasDerivAt_id _
  · apply (hasDerivAt_const_add_iff _).2
    simpa only [id_eq, one_smul] using! (hasDerivAt_id (0 : ℝ)).smul_const (P.rhs j.state (j.rotor 0))
  · intro k
    apply (hasDerivAt_const_add_iff _).2
    simpa only [id_eq, one_smul] using! (hasDerivAt_id (0 : ℝ)).smul_const (j.rotor (k + 1))

/-- The physical Cartan iterates supply the Taylor lift of every smooth finite scalar observable. -/
theorem sourceTaylor_is (P : Plant) {n : ℕ} (f : MotionLevel n → ℝ) (hf : ContDiff ℝ ∞ f) :
    IsSourceTaylor P (fun j => f (motionPrefix n j)) (sourceTaylor P n f) := by
  constructor
  · intro j; simp [sourceTaylor, plantIter]
  · intro j γ h k
    have hd := h.deriv _ (plantIter P n f k)
      ((smooth_plantIter P n f j hf.contDiffAt k).differentiableAt (by simp))
    simp only [sourceTaylor, coeff_derivative, coeff_mk]
    convert hd.div_const (k.factorial : ℝ) using 1
    change plantIter P n f (k + 1) _ / ((k + 1).factorial : ℝ) * (↑k + 1) =
      plantIter P n f (k + 1) _ / (k.factorial : ℝ)
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
    field_simp
    rfl

namespace IsSourceTaylor

variable {P : Plant} {f g : MotionData → ℝ} {S T : MotionData → Series}

/-- The first-order tangent identities determine every coefficient, even for nonanalytic jets. -/
theorem unique (h : IsSourceTaylor P f S) (h' : IsSourceTaylor P f T) : S = T := by
  have eqc (k : ℕ) : ∀ j, coeff k (S j) = coeff k (T j) := by
    induction k with
    | zero => intro j; simpa only [coeff_zero_eq_constantCoeff_apply] using (h.value j).trans (h'.value j).symm
    | succ k ih =>
      intro j
      have hp := ambientProbe_curve P j
      have eqD := (h.along hp k).unique ((h'.along hp k).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun s => ih _))
      rw [coeff_derivative, coeff_derivative] at eqD
      exact mul_right_cancel₀ (by positivity : (k : ℝ) + 1 ≠ 0) eqD
  funext j
  exact PowerSeries.ext fun k => eqc k j

/-- Constants have constant Taylor series. -/
theorem const (P : Plant) (a : ℝ) : IsSourceTaylor P (fun _ => a) (fun _ => C a) where
  value _ := by simp
  along h k := by simp; exact hasDerivAt_const _ _

/-- The physical Taylor lift respects the sum of two observables. -/
theorem add (h : IsSourceTaylor P f S) (h' : IsSourceTaylor P g T) :
    IsSourceTaylor P (fun j => f j + g j) (fun j => S j + T j) where
  value j := by simp [h.value, h'.value]
  along hp k := by simpa only [map_add, Pi.add_apply] using! (h.along hp k).add (h'.along hp k)

/-- The physical Taylor lift respects negation. -/
theorem neg (h : IsSourceTaylor P f S) :
    IsSourceTaylor P (fun j => -f j) (fun j => -S j) where
  value j := by simp [h.value]
  along hp k := by simpa only [map_neg, Pi.neg_apply] using! (h.along hp k).neg

/-- The physical Taylor lift respects the difference of two observables. -/
theorem sub (h : IsSourceTaylor P f S) (h' : IsSourceTaylor P g T) :
    IsSourceTaylor P (fun j => f j - g j) (fun j => S j - T j) := by
  simpa only [sub_eq_add_neg] using h.add h'.neg

/-- Formal multiplication is exactly the product rule on every real Cartan tangent. -/
theorem mul (h : IsSourceTaylor P f S) (h' : IsSourceTaylor P g T) :
    IsSourceTaylor P (fun j => f j * g j) (fun j => S j * T j) where
  value j := by simp [h.value, h'.value]
  along {j γ} hp k := by
    have hd := HasDerivAt.fun_sum (u := Finset.antidiagonal k) (fun p _ =>
      (h.along hp p.1).mul (h'.along hp p.2))
    have leib (u v : Series) : derivative (u*v) = derivative u * v + u * derivative v := by
      rw [Derivation.leibniz]; simp only [smul_eq_mul]; ring
    simp only [leib, map_add, coeff_mul, ← Finset.sum_add_distrib]
    rw [← hp.center]
    convert hd using 1
    rw [hp.center]

/-- A finite sum may be lifted term by term. -/
theorem sum {ι : Type*} (I : Finset ι) (f : ι → MotionData → ℝ) (S : ι → MotionData → Series)
    (hs : ∀ i ∈ I, IsSourceTaylor P (f i) (S i)) :
    IsSourceTaylor P (fun j => ∑ i ∈ I, f i j) (fun j => ∑ i ∈ I, S i j) := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa using const P 0
  | @insert i I hi ih =>
    simpa only [Finset.sum_insert hi] using
      (hs i (Finset.mem_insert_self i I)).add (ih fun k hk => hs k (Finset.mem_insert_of_mem hk))

/-- A physical-time derivative has formal lift obtained by differentiating the series. -/
theorem derivative_of_curve (h : IsSourceTaylor P f S) (g : MotionData → ℝ)
    (hg : ∀ {j γ}, PlantCurveAt P γ j → HasDerivAt (fun s => f (γ s)) (g j) 0) :
    IsSourceTaylor P g (fun j => derivative (S j)) where
  value j := by
    have hp := ambientProbe_curve P j
    have he := (h.along hp 0).unique ((hg hp).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s => (coeff_zero_eq_constantCoeff_apply _).trans (h.value _)))
    simpa only [coeff_zero_eq_constantCoeff_apply] using he
  along hp k := by
    simp only [coeff_derivative]
    simpa only [coeff_derivative] using (h.along hp (k + 1)).mul_const ((k : ℝ) + 1)

end IsSourceTaylor

end RigidBodyFlatness.M3
