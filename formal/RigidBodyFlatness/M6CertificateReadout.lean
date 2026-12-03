/- The actual local differential-ring recursion for the affine row, the thrust channel and the body angle. -/
module
public import RigidBodyFlatness.M6CertificateSignals
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace RigidBodyFlatness.M6
open M3 M5 Matrix Filter Prolongation
open scoped Topology Matrix.Norms.Elementwise ContDiff

/-- Evaluate a physical scalar observation while preserving the real scalar coefficients. -/
def sourceEval (P : Plant) (j : MotionJet) : SourceObs P j →ₐ[ℝ] ℝ where
  toRingHom := (plantGeometry P).eval j
  commutes' _ := rfl

/-- The body angle component of one original raw input column, as a finite smooth physical germ. -/
def tiltObs (P : Plant) (j : MotionJet) (i : Fin 4) (k : ℕ) (v : Fin 3) : SourceObs P j :=
  (plantGeometry P).ofRep j (fun z : MotionLevel k => (varColumn P i k z).2.1 v)
    (.of_forall fun x => contDiffAt_pi.mp (M3.smooth_varColumn P i k x.val).snd.fst v)

/-- The zeroth raw column never directly displaces the body angle. -/
theorem tiltObs_zero (P : Plant) (j : MotionJet) (i : Fin 4) (v : Fin 3) : tiltObs P j i 0 v=0 := rfl

/-- Exactly one drift-minus-derivative step moves body angle by the raw angular acceleration. -/
theorem tiltObs_one (P : Plant) (j : MotionJet) (i : Fin 4) (v : Fin 3) :
    tiltObs P j i 1 v=algebraMap ℝ (SourceObs P j) (rawRate P (Pi.single i 1) v) := by
  apply Subtype.ext; apply Germ.coe_eq.mpr
  exact .of_forall fun z => congrFun (column_one_tilt P z.val i) v

namespace SpatialAffine
variable (a : SpatialAffine)

/-- Finite raw representative of the current row pairing with a true column. -/
def colRep (P : Plant) (i : Fin 4) (k : ℕ) (z : MotionLevel k) := a.row P z.1 (varColumn P i k z)

/-- Smoothness of the row and the polynomial raw column holds at all motion prefixes. -/
theorem colRep_smooth (P : Plant) (i : Fin 4) (k : ℕ) (j : MotionData) :
    ContDiffAt ℝ ∞ (a.colRep P i k) (motionPrefix k j) := (a.row_smooth P).contDiffAt.comp
      (f:=fun z : MotionLevel k => (z.1,varColumn P i k z)) _ (contDiffAt_fst.prodMk (M3.smooth_varColumn P i k j))

/-- The actual scalar pairing with the kth raw column, in the physical local differential ring. -/
def colObs (P : Plant) (j : MotionJet) (i : Fin 4) (k : ℕ) : SourceObs P j :=
  (plantGeometry P).ofRep j (a.colRep P i k) (.of_forall fun z => a.colRep_smooth P i k z.val)

/-- The physical thrust weight as a state and time observation. -/
def thrustObs (P : Plant) (j : MotionJet) : SourceObs P j :=
  (plantGeometry P).ofRep j (fun z : MotionLevel 0 => a.thrustWeight P z.1)
    (.of_forall fun _ => (a.thrust_smooth P).contDiffAt.comp _ contDiffAt_fst)

/-- One component of the body angular weight on the original scalar observation ring. -/
def weightObs (P : Plant) (j : MotionJet) (v : Fin 3) : SourceObs P j :=
  (plantGeometry P).ofRep j (fun z : MotionLevel 0 => a.bodyWeight P z v)
    (.of_forall fun _ => contDiffAt_pi.mp (a.body_smooth P).contDiffAt v)

/-- The actual initial row pairing has exactly the original raw physical columns. -/
theorem eval_colObs (P : Plant) (j : MotionJet) (i : Fin 4) (k : ℕ) :
    (plantGeometry P).eval j (a.colObs P j i k)=a.row P (j.val.time,j.val.state) (varColumn P i k (motionPrefix k j.val)) := rfl

/-- The zeroth column reads only the scalar normalized thrust. -/
theorem colObs_zero (P : Plant) (j : MotionJet) (i : Fin 4) :
    a.colObs P j i 0=P.thrust (Pi.single i 1) • a.thrustObs P j := by
  apply Subtype.ext; apply Germ.coe_eq.mpr
  exact .of_forall fun z => a.row_input P (z.val.time,z.val.state) z.property (Pi.single i 1)

/-- Product differentiation against the physical drift leaves precisely the body angular channel. -/
theorem colRep_step (P : Plant) (j : MotionJet) (i : Fin 4) (k : ℕ) :
    a.colRep P i (k+1) (motionPrefix (k+1) j.val)=
      a.bodyWeight P (motionPrefix 0 j.val) ⬝ᵥ (varColumn P i k (motionPrefix k j.val)).2.1 -
      plantD P k (a.colRep P i k) (motionPrefix (k+1) j.val) := by
  let γ := ambientProbe P j.val
  have hp := ambientProbe_curve P j.val
  let c := varColumn P i k (motionPrefix k j.val)
  let dc := plantD P k (varColumn P i k) (motionPrefix (k+1) j.val)
  let q := (j.val.time,j.val.state)
  have col : HasDerivAt (fun t => varColumn P i k (motionPrefix k (γ t))) dc 0 :=
    hp.deriv _ _ ((M3.smooth_varColumn P i k j.val).differentiableAt (by simp))
  have pr := (a.row_deriv P hp col).unique (hp.deriv k _ ((a.colRep_smooth P i k j.val).differentiableAt (by simp)))
  rw [show γ 0=j.val from hp.center] at pr
  have work := M5.adjoint_drift P j.val.state (j.val.rotor 0) (a.body q) (a.rate q) c j.property
  change _ + a.row P q dc=plantD P k (a.colRep P i k) _ at pr
  change _ + a.row P q (P.varDrift _ _ c)=a.bodyWeight P (motionPrefix 0 j.val) ⬝ᵥ c.2.1 at work
  change a.row P q (P.varDrift j.val.state (j.val.rotor 0) c-dc)=a.bodyWeight P (motionPrefix 0 j.val) ⬝ᵥ c.2.1-_
  rw [map_sub]; dsimp only [q,c] at pr work ⊢; linarith only [pr,work]

/-- For scalar local germs the exact A−D recurrence is the first-variation readout formula. -/
theorem colObs_succ (P : Plant) (j : MotionJet) (i : Fin 4) (k : ℕ) :
    a.colObs P j i (k+1)=∑ v, a.weightObs P j v*tiltObs P j i k v - (plantGeometry P).D j (a.colObs P j i k) := by
  have d : ((plantGeometry P).D j (a.colObs P j i k)).val=
      (plantGeometry P).represented j (plantD P k (a.colRep P i k)) :=
    (plantGeometry P).germD_rep j _ (.of_forall fun z => a.colRep_smooth P i k z.val)
  apply Subtype.ext
  change _ = (∑ v, a.weightObs P j v*tiltObs P j i k v).val - ((plantGeometry P).D j (a.colObs P j i k)).val
  rw [d,Fin.sum_univ_three]
  apply Germ.coe_eq.mpr
  apply Eventually.of_forall; intro z
  change a.colRep P i (k+1) (motionPrefix (k+1) z.val)=
    a.bodyWeight P (motionPrefix 0 z.val) 0*(varColumn P i k (motionPrefix k z.val)).2.1 0 +
    a.bodyWeight P (motionPrefix 0 z.val) 1*(varColumn P i k (motionPrefix k z.val)).2.1 1 +
    a.bodyWeight P (motionPrefix 0 z.val) 2*(varColumn P i k (motionPrefix k z.val)).2.1 2 -
    plantD P k (a.colRep P i k) (motionPrefix (k+1) z.val)
  simpa only [dotProduct,Fin.sum_univ_three] using a.colRep_step P z i k

end SpatialAffine
end RigidBodyFlatness.M6
