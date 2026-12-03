/- Infinite raw rank loss makes every derivative of the actual angular coefficient vanish at the reference. -/
module
public import RigidBodyFlatness.M6CertificateCanonical
public import RigidBodyFlatness.M6WeightedJets
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace RigidBodyFlatness.M6
open M3 Matrix Weighted
open scoped Matrix.Norms.Elementwise

/-- The n-th Cartan derivative at a physical reference is a real-linear operation on source germs. -/
def derivativeEval (P : Plant) (j : MotionJet) : ℕ → SourceObs P j →ₗ[ℝ] ℝ
  | 0 => (sourceEval P j).toLinearMap
  | n+1 => (derivativeEval P j n).comp ((plantGeometry P).D j).toLinearMap

/-- This linear map uses precisely the ordinary physical-time derivative, with no factorial change. -/
theorem derivativeEval_eq (P : Plant) (j : MotionJet) (n : ℕ) (f : SourceObs P j) :
    derivativeEval P j n f=(plantGeometry P).eval j (((plantGeometry P).D j)^[n] f) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply]; exact ih _

/-- The second column pairing involves only the angular weight, raw angular acceleration, and the second thrust derivative. -/
theorem SpatialAffine.colObs_two (a : SpatialAffine) (P : Plant) (j : MotionJet) (i : Fin 4) :
    a.colObs P j i 2=(∑ v, rawRate P (Pi.single i 1) v • a.weightObs P j v) +
      P.thrust (Pi.single i 1) • (plantGeometry P).D j ((plantGeometry P).D j (a.thrustObs P j)) := by
  rw [a.colObs_succ P j i 1,a.colObs_one,map_neg,Derivation.map_smul,sub_neg_eq_add]
  congr 1
  apply Finset.sum_congr rfl; intro v _
  rw [tiltObs_one,Algebra.smul_def,mul_comm]

namespace AffineRow
variable {P : Plant} {j : MotionJet} (W : AffineRow P j)

/-- If the angular weights vanish through d−1, every raw column pairing vanishes through d. -/
theorem col_derivatives (d : ℕ)
    (hz : ∀ v, JetZero ((plantGeometry P).D j) ((plantGeometry P).eval j) d (W.spatial.weightObs P j v)) :
    ∀ i k, JetZero ((plantGeometry P).D j) ((plantGeometry P).eval j) (d+1) (W.spatial.colObs P j i k) := by
  induction d with
  | zero =>
    intro i k n hn
    obtain rfl : n=0 := by omega
    exact W.col_center i k
  | succ d ih =>
    intro i k
    apply JetZero.succ_iff.mpr
    refine ⟨W.col_center i k,?_⟩
    have e : (plantGeometry P).D j (W.spatial.colObs P j i k) =
        (∑ v, W.spatial.weightObs P j v * tiltObs P j i k v)-W.spatial.colObs P j i (k+1) := by
      rw [W.spatial.colObs_succ P j i k]; abel
    rw [e]
    exact (JetZero.sum Finset.univ _ (fun v _ => (hz v).mul _)).sub (ih (fun v => (hz v).mono (by omega)) i (k+1))

/-- Every Taylor coefficient of the physical body-angular readout vanishes on the deficient jet. -/
theorem body_derivatives (n : ℕ) : ∀ v : Fin 3,
    (plantGeometry P).eval j (((plantGeometry P).D j)^[n] (W.spatial.weightObs P j v))=0 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    let D := (plantGeometry P).D j
    let ev := (plantGeometry P).eval j
    let a := W.spatial
    let L := derivativeEval P j n
    let x : V3 := fun v => L (a.weightObs P j v)
    have zeroPair (i : Fin 4) : L (a.colObs P j i 2)=0 := by
      rw [show L=derivativeEval P j n from rfl,derivativeEval_eq]
      apply W.col_derivatives n _ i 2 n (by omega)
      exact fun v m hm => ih m hm v
    have zeroMu : L (D (D (a.thrustObs P j)))=0 := by
      change derivativeEval P j n (D (D (a.thrustObs P j)))=0
      rw [derivativeEval_eq]
      simpa only [Function.iterate_succ_apply,D] using W.thrust_derivatives (n+2)
    have proj (i : Fin 4) : x ⬝ᵥ rawRate P (Pi.single i 1)=0 := by
      have e := zeroPair i
      rw [a.colObs_two,map_add,map_sum,map_smul,←show D=(plantGeometry P).D j from rfl,zeroMu,smul_zero,add_zero] at e
      simpa only [dotProduct,x,map_smul,smul_eq_mul,mul_comm] using e
    let form : V3 →ₗ[ℝ] ℝ := {
      toFun := fun v => x ⬝ᵥ v
      map_add' := fun _ _ => dotProduct_add _ _ _
      map_smul' := fun s v => dotProduct_smul _ _ _ }
    intro v
    obtain ⟨u,hu⟩ := rawRate_onto P (Pi.single v 1)
    have p := zero_raw_basis (form.comp (rawRate P)) proj u
    change x ⬝ᵥ rawRate P u=0 at p
    rw [hu] at p
    have h : L (a.weightObs P j v)=0 := by simpa [x] using p
    exact (derivativeEval_eq P j n _).symm.trans h

end AffineRow
end RigidBodyFlatness.M6
