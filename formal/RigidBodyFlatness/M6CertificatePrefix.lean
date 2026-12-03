/- The same nonzero affine annihilator retains the exact unequal readout orders on matching raw prefixes. -/
module
public import RigidBodyFlatness.M6CertificateAngular
public import RigidBodyFlatness.M6Weighted
import RigidBodyFlatness.M4ChartNormal
import RigidBodyFlatness.M5AnalyticBorder
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace RigidBodyFlatness.M6
open M3 Matrix PowerSeries Filter Prolongation
open scoped Topology ContDiff Matrix.Norms.Elementwise
attribute [local fun_prop] analyticAt_fst analyticAt_snd

namespace SpatialAffine
variable (a : SpatialAffine)

/-- The first thrust-readout derivative depends only on the state and physical time. -/
def thrustFirst (P : Plant) (q : ℝ × State) : ℝ :=
  a.slope ⬝ᵥ (q.2.2.1 *ᵥ P.axis) + a.value q.1 ⬝ᵥ (q.2.2.1 *ᵥ (q.2.2.2 ⨯₃ P.axis))

/-- Its derivative uses the original rotor at level zero. -/
def thrustSecond (P : Plant) (z : MotionLevel 0) : ℝ :=
  fderiv ℝ (a.thrustFirst P) z.1 (1,P.rhs z.1.2 (z.2 0))

private theorem first_smooth (P : Plant) : ContDiff ℝ ∞ (a.thrustFirst P) := by
  apply contDiff_iff_contDiffAt.mpr; intro q; apply AnalyticAt.contDiffAt
  unfold thrustFirst value; fun_prop

private theorem second_smooth (P : Plant) : ContDiff ℝ ∞ (a.thrustSecond P) := by
  apply contDiff_iff_contDiffAt.mpr; intro z
  have h := ((a.first_smooth P).contDiffAt (x:=z.1)).fderiv_right (m:=∞) (by simp)
  have hr : ContDiff ℝ ∞ (fun x : MotionLevel 0 => P.rhs x.1.2 (x.2 0)) :=
    P.contDiff_rhs.comp (f:=fun x : MotionLevel 0 => (x.1.2,x.2 0)) (by fun_prop)
  exact (h.comp (f:=Prod.fst) _ contDiffAt_fst).clm_apply (contDiffAt_const.prodMk hr.contDiffAt)

/-- Differentiate the physical spatial axis using R' = R hat(ω), along an arbitrary raw Cartan tangent. -/
private theorem first_along (P : Plant) {j γ} (h : PlantCurveAt P γ j) :
    HasDerivAt (fun s => a.thrustWeight P ((γ s).time,(γ s).state)) (a.thrustFirst P (j.time,j.state)) 0 := by
  let R (s : ℝ) := (γ s).state.2.1
  let w (s : ℝ) := (γ s).state.2.2
  have hR : HasDerivAt R (R 0 * hat (w 0)) 0 := by
    change HasDerivAt R ((γ 0).state.2.1 * hat (γ 0).state.2.2) 0
    rw [h.center]; exact h.state.snd.fst
  have hl : HasDerivAt (fun s => a.value (γ s).time) a.slope 0 := by
    simpa only [value,one_smul] using ((h.time.sub_const a.time).smul_const a.slope).const_add a.center
  have hb := M3.deriv_mulVec hR (hasDerivAt_const 0 P.axis)
  rw [mulVec_zero,add_zero,←mulVec_mulVec,hat_action] at hb
  have hd := M4.Chart.derivAt_dot hl hb
  have e (z : MotionData) : a.thrustWeight P (z.time,z.state)=a.value z.time ⬝ᵥ (z.state.2.1 *ᵥ P.axis) := by
    rw [thrustWeight,body,dotProduct_comm,dotProduct_transpose_mulVec,dotProduct_comm]
  simp_rw [e]
  simpa only [R,w,h.center,thrustFirst] using hd

private theorem first_taylor (P : Plant) :
    IsSourceTaylor P (fun j => a.thrustFirst P (j.time,j.state))
      (fun j => derivative (affineSignal (a.value j.time) a.slope (axisSeries P j))) :=
  (a.thrust_taylor P).derivative_of_curve _ (fun h => a.first_along P h)

private theorem second_taylor (P : Plant) :
    IsSourceTaylor P (fun j => a.thrustSecond P (motionPrefix 0 j))
      (fun j => derivative (derivative (affineSignal (a.value j.time) a.slope (axisSeries P j)))) := by
  apply (a.first_taylor P).derivative_of_curve
  intro j γ h
  exact ((a.first_smooth P).contDiffAt.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq
    0 (h.time.prodMk h.state) (congrArg (fun z : MotionData => (z.time,z.state)) h.center.symm)

private theorem thrust_taylor_eval (P : Plant) (j : MotionJet) (k : ℕ) :
    (plantGeometry P).eval j (((plantGeometry P).D j)^[k] (a.thrustObs P j)) =
      Height.derivativeAt (affineSignal (a.value j.val.time) a.slope (axisSeries P j.val)) k :=
  iterate_source_value P j (n:=0) (fun z => a.thrustWeight P z.1)
    ((a.thrust_smooth P).comp contDiff_fst) _ (a.thrust_taylor P) k

/-- Two derivatives are gained because the angular velocity, and then the rotor, first enter in successive derivatives of the axis. -/
theorem thrust_iter_two (P : Plant) (j : MotionJet) (k : ℕ) :
    (plantGeometry P).eval j (((plantGeometry P).D j)^[k+2] (a.thrustObs P j)) =
      plantIter P 0 (a.thrustSecond P) k (motionPrefix (0+k) j.val) := by
  have e := iterate_source_value P j (a.thrustSecond P) (a.second_smooth P) _ (a.second_taylor P) k
  have f : (plantGeometry P).eval j (((plantGeometry P).D j)^[k]
      ((plantGeometry P).ofRep j (a.thrustSecond P) (.of_forall fun _ => (a.second_smooth P).contDiffAt))) =
      plantIter P 0 (a.thrustSecond P) k (motionPrefix (0+k) j.val) :=
    congrArg (fun g : Germ (𝓝 j) ℝ => g.value) (iterate_source_rep P j (a.thrustSecond P)
      (.of_forall fun _ => (a.second_smooth P).contDiffAt) k)
  rw [a.thrust_taylor_eval]
  simpa only [Height.derivativeAt,Function.iterate_succ_apply] using e.symm.trans f

private theorem thrust_iter_one (P : Plant) (j : MotionJet) :
    (plantGeometry P).eval j (((plantGeometry P).D j) (a.thrustObs P j)) =
      a.thrustFirst P (j.val.time,j.val.state) :=
  (a.thrust_taylor_eval P j 1).trans ((a.first_taylor P).value j.val)

/-- A raw prefix through order N fixes the thrust readout and every derivative through order N+2. -/
theorem thrust_prefix (P : Plant) {j z : MotionJet} {N : ℕ}
    (hp : motionPrefix N z.val=motionPrefix N j.val) (k : ℕ) (hk : k<N+3) :
    (plantGeometry P).eval z (((plantGeometry P).D z)^[k] (a.thrustObs P z)) =
      (plantGeometry P).eval j (((plantGeometry P).D j)^[k] (a.thrustObs P j)) := by
  cases k with
  | zero =>
    rw [a.thrustObs_iter_eval,a.thrustObs_iter_eval,raw_prefix_mono hp (show 0+0≤N by omega)]
  | succ k =>
    cases k with
    | zero =>
      change (plantGeometry P).eval z (((plantGeometry P).D z) (a.thrustObs P z)) = _
      rw [a.thrust_iter_one]
      exact (congrArg (a.thrustFirst P) (congrArg Prod.fst hp)).trans (a.thrust_iter_one P j).symm
    | succ k =>
      rw [a.thrust_iter_two,a.thrust_iter_two,raw_prefix_mono hp (show 0+k≤N by omega)]

end SpatialAffine

/-- On the deficient raw jet all spatial angular readouts have zero Taylor series, with the same affine row. -/
theorem AffineRow.angular_derivatives {P : Plant} {j : MotionJet} (W : AffineRow P j) (n : ℕ) (v : Fin 3) :
    (plantGeometry P).eval j (((plantGeometry P).D j)^[n] (W.spatial.angularObs P j v))=0 :=
  (W.spatial.angular_zero_iff P j (n+1)).mpr (fun h k _ => W.body_derivatives k h) v n (by omega)

/-- Both actual spatial weights retain the unequal paper orders for the original affine row on any matching raw prefix. -/
theorem AffineRow.weighted_prefix {P : Plant} {j : MotionJet} (W : AffineRow P j) (z : MotionJet) (N : ℕ)
    (hp : motionPrefix N z.val=motionPrefix N j.val) :
    Weighted.JetZero ((plantGeometry P).D z) ((plantGeometry P).eval z) (N+3) (W.spatial.thrustObs P z) ∧
      ∀ v : Fin 3, Weighted.JetZero ((plantGeometry P).D z) ((plantGeometry P).eval z) (N+1)
        (W.spatial.angularObs P z v) := by
  refine ⟨fun k hk => (W.spatial.thrust_prefix P hp k hk).trans (W.thrust_derivatives k),?_⟩
  intro v k hk
  rw [W.spatial.angularObs_iter_eval,raw_prefix_mono hp (show 0+k≤N by omega),←W.spatial.angularObs_iter_eval]
  exact W.angular_derivatives k v

/-- Rank deficiency alone produces one nonzero affine covector with both readouts preserved on every raw-prefix fiber. -/
theorem deficient_weighted_certificate (P : Plant) (j : MotionJet) (hr : ¬FullFormalRank P j) :
    ∃ W : AffineRow P j, W.row=W.spatial.row P (j.val.time,j.val.state) ∧
      ∀ z : MotionJet, ∀ N, motionPrefix N z.val=motionPrefix N j.val →
        Weighted.JetZero ((plantGeometry P).D z) ((plantGeometry P).eval z) (N+3) (W.spatial.thrustObs P z) ∧
          ∀ v : Fin 3, Weighted.JetZero ((plantGeometry P).D z) ((plantGeometry P).eval z) (N+1)
            (W.spatial.angularObs P z v) := by
  obtain ⟨W⟩ := affine_row_of_deficient P j hr
  exact ⟨W,W.canonical,W.weighted_prefix⟩

end RigidBodyFlatness.M6
