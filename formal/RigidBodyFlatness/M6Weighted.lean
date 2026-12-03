/- The manuscript's unequal thrust and angular jet weights, applied to arbitrary flat charts of the raw plant. -/
module
public import RigidBodyFlatness.M6WeightedJets
public import RigidBodyFlatness.M6CertificateReadout
public import RigidBodyFlatness.M6Order
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace RigidBodyFlatness.M6
open Matrix Filter M3
open scoped Matrix.Norms.Elementwise Topology ContDiff

/-- Rotation coefficients on the actual finite physical observable ring. -/
def rotationObs (P : Plant) (j : MotionJet) : Matrix (Fin 3) (Fin 3) (SourceObs P j) :=
  Matrix.of fun i k => (plantGeometry P).ofRep j (fun z : MotionLevel 0 => z.1.2.2.1 i k)
    (.of_forall fun _ => by fun_prop)

/-- The determinant of this matrix is a unit in the physical local ring. -/
theorem rotationObs_unit (P : Plant) (j : MotionJet) : IsUnit (rotationObs P j).det := by
  apply (plantGeometry P).unit_of_eval j
  rw [RingHom.map_det]
  change j.val.state.2.1.det ≠ 0
  rw [j.property.2]
  exact one_ne_zero

namespace SpatialAffine
variable (a : SpatialAffine)

/-- The spatial hη is obtained by evaluating the actual moving-frame angular coefficient. -/
def angularObs (P : Plant) (j : MotionJet) (v : Fin 3) : SourceObs P j :=
  (plantGeometry P).ofRep j (fun z : MotionLevel 0 => a.angularWeight P z v)
    (.of_forall fun _ => contDiffAt_pi.mp (a.angular_smooth P).contDiffAt v)

/-- The nth Cartan evaluation of the thrust weight is the nth unmodified plant prolongation. -/
theorem thrustObs_iter_eval (P : Plant) (j : MotionJet) (n : ℕ) :
    (plantGeometry P).eval j (((plantGeometry P).D j)^[n] (a.thrustObs P j)) =
      plantIter P 0 (fun z => a.thrustWeight P z.1) n (motionPrefix (0+n) j.val) :=
  congrArg (fun g : Germ (𝓝 j) ℝ => g.value) (iterate_source_rep P j _
    (.of_forall fun _ => (a.thrust_smooth P).contDiffAt.comp _ contDiffAt_fst) n)

/-- The nth derivative of a body angular component is evaluated on the actual original rotor prefix. -/
theorem weightObs_iter_eval (P : Plant) (j : MotionJet) (v : Fin 3) (n : ℕ) :
    (plantGeometry P).eval j (((plantGeometry P).D j)^[n] (a.weightObs P j v)) =
      plantIter P 0 (fun z => a.bodyWeight P z v) n (motionPrefix (0+n) j.val) :=
  congrArg (fun g : Germ (𝓝 j) ℝ => g.value) (iterate_source_rep P j _
    (.of_forall fun _ => contDiffAt_pi.mp (a.body_smooth P).contDiffAt v) n)

/-- The spatial angular coefficient uses the same original Cartan jet evaluation. -/
theorem angularObs_iter_eval (P : Plant) (j : MotionJet) (v : Fin 3) (n : ℕ) :
    (plantGeometry P).eval j (((plantGeometry P).D j)^[n] (a.angularObs P j v)) =
      plantIter P 0 (fun z => a.angularWeight P z v) n (motionPrefix (0+n) j.val) :=
  congrArg (fun g : Germ (𝓝 j) ℝ => g.value) (iterate_source_rep P j _
    (.of_forall fun _ => contDiffAt_pi.mp (a.angular_smooth P).contDiffAt v) n)

/-- The entire spatial observable, before taking any time derivatives, is the true rotation times the body observable. -/
theorem angularObs_eq (P : Plant) (j : MotionJet) :
    a.angularObs P j = rotationObs P j *ᵥ a.weightObs P j := by
  funext i
  apply Subtype.ext
  change _ = (∑ t, rotationObs P j i t * a.weightObs P j t).val
  rw [Fin.sum_univ_three]
  apply Germ.coe_eq.mpr
  apply Eventually.of_forall; intro z
  change a.angularWeight P (motionPrefix 0 z.val) i = _
  simp only [angularWeight,mulVec,dotProduct,Fin.sum_univ_three]
  rfl

/-- No finite jet of the angular weight is lost on passing from body to spatial angle coordinates. -/
theorem angular_zero_iff (P : Plant) (j : MotionJet) (d : ℕ) :
    (∀ v, Weighted.JetZero ((plantGeometry P).D j) ((plantGeometry P).eval j) d (a.angularObs P j v)) ↔
      ∀ v, Weighted.JetZero ((plantGeometry P).D j) ((plantGeometry P).eval j) d (a.weightObs P j v) := by
  rw [a.angularObs_eq]
  exact Weighted.JetZero.mulVec_iff _ (rotationObs_unit P j) _

/-- Independent position and velocity variations detect the actual affine row whenever its spatial pair is nonzero. -/
theorem row_ne_zero (P : Plant) (j : MotionJet) (hn : (a.value j.val.time,a.slope) ≠ (0,0)) :
    a.row P (j.val.time,j.val.state) ≠ 0 := by
  intro he
  apply hn
  apply Prod.ext
  · apply dotProduct_self_eq_zero.mp
    simpa [he] using (a.row_translations P (j.val.time,j.val.state) j.property 0 (a.value j.val.time)).symm
  · apply dotProduct_self_eq_zero.mp
    simpa [he] using a.row_translations P (j.val.time,j.val.state) j.property a.slope 0

/-- The q thrust derivatives and the max(q−2,0) body angular derivatives annihilate every original column k<q. -/
theorem weighted_columns_zero (P : Plant) (j : MotionJet) (q : ℕ)
    (hμ : ∀ n<q, (plantGeometry P).eval j (((plantGeometry P).D j)^[n] (a.thrustObs P j))=0)
    (hη : ∀ v n, n+2<q → (plantGeometry P).eval j (((plantGeometry P).D j)^[n] (a.weightObs P j v))=0) :
    ∀ k<q, ∀ i, a.row P (j.val.time,j.val.state) (varColumn P i k (motionPrefix k j.val))=0 := by
  intro k hk i
  have H := Weighted.readout_prefix ((plantGeometry P).D j) ((plantGeometry P).eval j) q
    (a.thrustObs P j) (a.weightObs P j) (a.colObs P j i) (tiltObs P j i) (P.thrust (Pi.single i 1))
    (a.colObs_zero P j i) (a.colObs_succ P j i) (tiltObs_zero P j i) hμ (fun v n hn => hη v n (by omega)) k
  rw [←a.eval_colObs]
  exact H 0 (by omega)

/-- The finite weighted test applies to any genuine chart, including one with redundant high arguments. -/
theorem weighted_not_completeOrder (P : Plant) (j : MotionJet) (q : ℕ)
    (hn : (a.value j.val.time,a.slope) ≠ (0,0))
    (hμ : ∀ n<q, (plantGeometry P).eval j (((plantGeometry P).D j)^[n] (a.thrustObs P j))=0)
    (hη : ∀ v n, n+2<q → (plantGeometry P).eval j (((plantGeometry P).D j)^[n] (a.weightObs P j v))=0)
    (C : FlatChart P j) : ¬C.CompleteOrderLE q :=
  covector_not_completeOrder P j q _ (a.row_ne_zero P j hn) (a.weighted_columns_zero P j q hμ hη) C

/-- The literal spatial hμ and hη derivative lists of equation (weighted) give the strict minimum-order lower bound. -/
theorem weighted_spatial_lt_qMin (P : Plant) (j : MotionJet) (q : ℕ)
    (hn : (a.value j.val.time,a.slope) ≠ (0,0))
    (hμ : ∀ n<q, (plantGeometry P).eval j (((plantGeometry P).D j)^[n] (a.thrustObs P j))=0)
    (hη : ∀ v n, n+2<q → (plantGeometry P).eval j (((plantGeometry P).D j)^[n] (a.angularObs P j v))=0)
    (hf : FlatAt P j) : (q : WithTop ℕ)<qMin P j := by
  have b := (a.angular_zero_iff P j (q-2)).mp (fun v n hm => hη v n (by omega))
  exact covector_lt_qMin P j q _ (a.row_ne_zero P j hn)
    (a.weighted_columns_zero P j q hμ (fun v n hm => b v n (by omega))) hf

end SpatialAffine
end RigidBodyFlatness.M6
