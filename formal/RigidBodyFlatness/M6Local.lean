/- A single nonzero affine certificate gives large finite inverse orders at analytic flat jets in every neighborhood. -/
module
public import RigidBodyFlatness.M6AxisPrefix
public import RigidBodyFlatness.M6CertificatePrefix
public import RigidBodyFlatness.M6OrderPrefix
public import RigidBodyFlatness.M6ShearReadout
public import RigidBodyFlatness.M6Perturb
public import RigidBodyFlatness.M3Cylinder
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace RigidBodyFlatness.M6
open Matrix Filter M3
open scoped Topology Matrix.Norms.Elementwise

/-- Independent initial position and velocity variations detect either coefficient of the affine vector. -/
theorem AffineRow.row_ne_zero {P : Plant} {j : MotionJet} (W : AffineRow P j) : W.row ≠ 0 := by
  intro he
  apply W.nonzero
  apply Prod.ext
  · apply dotProduct_self_eq_zero.mp
    simpa [he] using (W.translations 0 W.center).symm
  · apply dotProduct_self_eq_zero.mp
    simpa [he] using W.translations W.slope 0

/-- One affine certificate works at every depth. Retaining the original rotors through n preserves
the thrust readout through n+2 and the angular readout through n. The same analytic flat motion
then excludes every complete inverse of order at most n+3. -/
theorem flat_perturbations (P : Plant) (j : MotionJet) (hr : ¬ FullFormalRank P j) :
    ∃ W : AffineRow P j, ∀ n : ℕ, ∃ z : MotionJet,
      motionPrefix n z.val = motionPrefix n j.val ∧ AnalyticAtJet P z ∧ axisRank P z = 6 ∧
      FlatAt P z ∧
      Weighted.JetZero ((plantGeometry P).D z) ((plantGeometry P).eval z) (n+3) (W.spatial.thrustObs P z) ∧
      (∀ i, Weighted.JetZero ((plantGeometry P).D z) ((plantGeometry P).eval z) (n+1) (W.spatial.angularObs P z i)) ∧
      ((n+3 : ℕ) : WithTop ℕ) < qMin P z := by
  obtain ⟨W⟩ := affine_row_of_deficient P j hr
  refine ⟨W,fun n => ?_⟩
  obtain ⟨w,hw,ha,_⟩ := full_axis_same_prefix P j n
  obtain ⟨z,hz,analytic,axis⟩ := analytic_axis_prefix P w n ha
  have same := hz.trans hw
  have flat := M3.axis_flat P z axis
  have time : z.val.time = j.val.time := congrArg (fun q : MotionLevel n => q.1.1) same
  have nonzero : (W.spatial.value z.val.time,W.spatial.slope) ≠ (0,0) := by
    simpa only [AffineRow.spatial, SpatialAffine.value, time, sub_self, zero_smul, add_zero] using W.nonzero
  obtain ⟨hμ,hη⟩ := W.weighted_prefix z n same
  exact ⟨z,same,analytic,axis,flat,hμ,hη,W.spatial.weighted_spatial_lt_qMin P z (n+3) nonzero
    hμ (fun i k hk => hη i k (by omega)) flat⟩

/-- All open cylinders and all thresholds, with unrestricted coupling and exactly the original center thrust. -/
theorem locally_unbounded (P : Plant) (j : MotionJet) (hr : ¬ FullFormalRank P j) : LocallyUnbounded P j := by
  intro U hj L
  obtain ⟨_,h⟩ := flat_perturbations P j hr
  obtain ⟨z,eq,_,_,hf,_,_,hl⟩ := h (max U.depth L)
  have e := M3.motionPrefix_eq_of_le (le_max_left U.depth L) eq
  have hz : U.onMotion z.val := by
    change motionPrefix U.depth z.val ∈ U.base
    rwa [e]
  have le : L ≤ max U.depth L + 3 := by omega
  exact ⟨z,hz,hf,congrArg (fun d : MotionLevel U.depth => P.thrust (d.2 0)) e,
    (WithTop.coe_le_coe.mpr le).trans_lt hl⟩

/-- The cylinder conclusion extends to every neighborhood in the physical product/subspace topology. -/
theorem neighborhood_perturbation (P : Plant) (j : MotionJet) (hr : ¬ FullFormalRank P j)
    (U : Set MotionJet) (hU : U ∈ 𝓝 j) (n L : ℕ) :
    ∃ z ∈ U, motionPrefix n z.val = motionPrefix n j.val ∧ AnalyticAtJet P z ∧
      axisRank P z = 6 ∧ FlatAt P z ∧ centerThrust P z = centerThrust P j ∧ (L : WithTop ℕ) < qMin P z := by
  obtain ⟨V,hj,sub⟩ := M3.source_cylinder (p := fun z => z ∈ U) hU
  obtain ⟨_,h⟩ := flat_perturbations P j hr
  let m := max (max V.depth n) L
  obtain ⟨z,eq,ha,axis,hf,_,_,hl⟩ := h m
  have eh := M3.motionPrefix_eq_of_le ((le_max_left V.depth n).trans (le_max_left _ L)) eq
  have hz : V.onMotion z.val := by
    change motionPrefix V.depth z.val ∈ V.base
    rwa [eh]
  have le : L ≤ m + 3 := (le_max_right _ L).trans (Nat.le_add_right _ _)
  exact ⟨z,sub z hz,M3.motionPrefix_eq_of_le ((le_max_right V.depth n).trans (le_max_left _ L)) eq,ha,axis,hf,
    congrArg (fun d : MotionLevel m => P.thrust (d.2 0)) eq,(WithTop.coe_le_coe.mpr le).trans_lt hl⟩

end RigidBodyFlatness.M6
