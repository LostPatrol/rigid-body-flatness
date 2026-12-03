/- The ambient raw annihilator is exactly its physical affine-row formula at the original jet. -/
module
public import RigidBodyFlatness.M6CertificateReadout
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace RigidBodyFlatness.M6
open M3 Matrix PowerSeries Filter Prolongation
open scoped Topology ContDiff Matrix.Norms.Elementwise

namespace SpatialAffine

/-- Physical time on the infinite jet has the Taylor series given by its center plus the indeterminate. -/
private theorem time_taylor (P : Plant) : IsSourceTaylor P (fun j => j.time) (fun j => C j.time+X) where
  value j := by simp
  along {j γ} h k := by
    cases k with
    | zero => simpa using h.time
    | succ k =>
      simp only [map_add,coeff_C,ite_false,zero_add,derivative_C,derivative_X,coeff_one,Nat.succ_ne_zero]
      exact hasDerivAt_const _ _

/-- The prescribed inertial affine vector has its actual linear Taylor polynomial on every raw jet. -/
theorem value_taylor (a : SpatialAffine) (P : Plant) (i : Fin 3) :
    IsSourceTaylor P (fun j => a.value j.time i) (fun j => C (a.value j.time i)+X*C (a.slope i)) := by
  have e := (IsSourceTaylor.const P (a.center i)).add (((time_taylor P).sub
    (IsSourceTaylor.const P a.time)).mul (IsSourceTaylor.const P (a.slope i)))
  have t (j : MotionData) : C (a.value j.time i)+X*C (a.slope i)=
      C (a.center i)+(C j.time+X-C a.time)*C (a.slope i) := by
    change C (a.center i+(j.time-a.time)*a.slope i)+X*C (a.slope i)=_
    rw [map_add,map_mul,map_sub]; ring
  simp_rw [t]; exact e

/-- Physical readout in the observable ring and the original affine-axis formal series coincide. -/
theorem thrust_taylor (a : SpatialAffine) (P : Plant) :
    IsSourceTaylor P (fun j => a.thrustWeight P (j.time,j.state))
      (fun j => affineSignal (a.value j.time) a.slope (axisSeries P j)) := by
  have h := IsSourceTaylor.sum Finset.univ (fun i (z : MotionData) => a.value z.time i*(z.state.2.1 *ᵥ P.axis) i)
    (fun i (z : MotionData) => (C (a.value z.time i)+X*C (a.slope i))*(axisSeries P z i))
    (fun i _ => (a.value_taylor P i).mul (axis_lift P i))
  have f (z : MotionData) : a.thrustWeight P (z.time,z.state)=
      ∑ i, a.value z.time i*(z.state.2.1 *ᵥ P.axis) i := by
    rw [thrustWeight,body,dotProduct_comm,dotProduct_transpose_mulVec]; rfl
  simp_rw [f]; exact h

/-- The first raw column is the negative Cartan derivative of its zeroth affine pairing. -/
theorem colObs_one (a : SpatialAffine) (P : Plant) (j : MotionJet) (i : Fin 4) :
    a.colObs P j i 1= -(P.thrust (Pi.single i 1) • (plantGeometry P).D j (a.thrustObs P j)) := by
  rw [a.colObs_succ P j i 0,a.colObs_zero]; simp [tiltObs_zero]

end SpatialAffine

namespace AffineRow
variable {P : Plant} {j : MotionJet} (W : AffineRow P j)

/-- The center evaluation of every genuine Cartan derivative of the scalar thrust readout vanishes. -/
theorem thrust_derivatives (k : ℕ) :
    (plantGeometry P).eval j (((plantGeometry P).D j)^[k] (W.spatial.thrustObs P j))=0 := by
  let a := W.spatial
  have h := M3.iterate_source_value P j (n:=0) (fun z => a.thrustWeight P z.1)
    ((a.thrust_smooth P).comp contDiff_fst) _ (a.thrust_taylor P) k
  change (plantGeometry P).eval j (((plantGeometry P).D j)^[k] (a.thrustObs P j))= _ at h
  rw [h, show a.value j.val.time=W.center from by simp [a,AffineRow.spatial,SpatialAffine.value],
    show a.slope=W.slope from rfl,W.thrust_zero,Height.derivativeAt_eq_factorial_mul_coeff,map_zero,mul_zero]

/-- The row extracted solely by raw linear algebra is identical to the canonical affine physical row. -/
theorem canonical : W.row=W.spatial.row P (j.val.time,j.val.state) := by
  let a := W.spatial
  let E := sourceEval P j
  have e0 (i : Fin 4) : E (a.colObs P j i 0)=0 := by
    rw [a.colObs_zero,map_smul,show E (a.thrustObs P j)=0 from W.thrust_derivatives 0,smul_zero]
  have e1 (i : Fin 4) : E (a.colObs P j i 1)=0 := by
    rw [a.colObs_one,map_neg,map_smul,show E ((plantGeometry P).D j (a.thrustObs P j))=0 from W.thrust_derivatives 1,
      smul_zero,neg_zero]
  have tr (p v : V3) : (W.row-a.row P (j.val.time,j.val.state)) ((p,v),(0,0))=0 := by
    rw [LinearMap.sub_apply,W.translations,a.row_translations P _ j.property]
    simp [a,AffineRow.spatial,SpatialAffine.value]
  apply sub_eq_zero.mp (row_detected P j _ (fun p => tr p 0) (fun v => tr 0 v) _ _)
  · intro i; rw [LinearMap.sub_apply,W.columns,←a.eval_colObs]; exact sub_eq_zero.mpr (e0 i).symm
  · intro i; rw [LinearMap.sub_apply,W.columns,←a.eval_colObs]; exact sub_eq_zero.mpr (e1 i).symm

/-- Every genuine finite-row pairing is zero when evaluated on the original jet. -/
theorem col_center (i : Fin 4) (k : ℕ) : (plantGeometry P).eval j (W.spatial.colObs P j i k)=0 := by
  rw [W.spatial.eval_colObs,←W.canonical,W.columns]

end AffineRow
end RigidBodyFlatness.M6
