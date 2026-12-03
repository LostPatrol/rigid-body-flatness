/- The signed-thrust classification, analytic rank-deficient jets and structural corollaries of round9 Theorem 2. -/
module
public import RigidBodyFlatness.M5Orientation
public import RigidBodyFlatness.M5Certificate
public import RigidBodyFlatness.M5Nondeg
public import RigidBodyFlatness.M5DegCases
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace RigidBodyFlatness.M5
open Matrix
open scoped Matrix.Norms.Elementwise

/-- Case II produces an intrinsically singular analytic jet of the original four-input model at the chosen thrust. -/
theorem degenerate_zero_witness (P : Plant) (hp : P.massMoment.PosSemidef) (hc : P.coupling ≠ 0)
    (deg : TangentDegenerate P) (hz : M4.Q P P.axis=0) {μ : ℝ} (hm : 0<μ) :
    ∃ j : MotionJet, centerThrust P j=μ ∧ AnalyticAtJet P j ∧ RankCertificate P j ∧ ¬FlatAt P j := by
  obtain ⟨B⟩ := Degenerate.caseII P hp hc deg hz hm
  exact B.singular_witness

/-- Case III has the same physical certificate, including the exceptional zero-column directions. -/
theorem degenerate_nonzero_witness (P : Plant) (deg : TangentDegenerate P) (hd : M4.Q P P.axis≠0)
    {μ : ℝ} (hm : 0<μ) :
    ∃ j : MotionJet, centerThrust P j=μ ∧ AnalyticAtJet P j ∧ RankCertificate P j ∧ ¬FlatAt P j := by
  obtain ⟨B⟩ := Degenerate.caseIII P deg hd hm
  exact B.singular_witness

/-- Case I, II and III exhaust every failed positive reference under the original physical inertia hypothesis. -/
theorem positive_failure_arc (P : Plant) (hp : P.massMoment.PosSemidef) (μ : ℝ) (hm : 0<μ)
    (h : ¬(P.force.rank=1 ∨ Geometric P μ)) : Nonempty (BodyArc P μ) := by
  have hc : P.coupling ≠ 0 := fun e => h (Or.inl ((M4.coupling_zero_iff_force_rank_one P).mp e))
  rcases case_partition P with hI | ⟨hd,hII⟩ | ⟨hd,hIII⟩
  · exact nondegenerate_arc P μ hm hp hc (fun g => h (Or.inr g)) hI
  · exact Degenerate.caseII P hp hc hd hII hm
  · exact Degenerate.caseIII P hd hIII hm

/-- Every specified negative reference is reached by reversing the physical kernel basis and transporting the arc back. -/
theorem negative_failure_arc (P : Plant) (hp : P.massMoment.PosSemidef) (μ : ℝ) (hm : μ<0)
    (h : ¬(P.force.rank=1 ∨ Geometric P μ)) : Nonempty (BodyArc P μ) := by
  have hf : ¬((reverse P).force.rank=1 ∨ Geometric (reverse P) (-μ)) := by
    rintro (hr|hg)
    · exact h (Or.inl hr)
    · exact h (Or.inr ((reverse_geometric P μ).mp hg))
  obtain ⟨B⟩ := positive_failure_arc (reverse P) hp (-μ) (neg_pos.mpr hm) hf
  exact ⟨B.unreverse⟩

/-- The full raw rotor Taylor jet, prescribed thrust, normalized annihilator and both obstructions on one witness. -/
theorem signed_failure_certificate (P : Plant) (hp : P.massMoment.PosSemidef) (μ : ℝ) (hm : μ≠0)
    (h : ¬(P.force.rank=1 ∨ Geometric P μ)) :
    ∃ j : MotionJet, centerThrust P j=μ ∧ AnalyticAtJet P j ∧ RankCertificate P j ∧ ¬FullFormalRank P j ∧ ¬FlatAt P j := by
  have b : Nonempty (BodyArc P μ) := hm.lt_or_gt.elim (fun hn => negative_failure_arc P hp μ hn h)
    (fun ht => positive_failure_arc P hp μ ht h)
  obtain ⟨B⟩ := b
  obtain ⟨j,hj,ha,hc,hs⟩ := B.singular_witness
  exact ⟨j,hj,ha,hc,hc.deficient,hs⟩

/-- The pointwise guarantee on one prescribed signed slice is equivalent to the two raw design alternatives. -/
theorem guarantee_iff (P : Plant) (hp : P.massMoment.PosSemidef) (μ : ℝ) (hm : μ≠0) :
    Guarantee P μ ↔ P.force.rank=1 ∨ Geometric P μ := by
  refine ⟨?_,M4.signed_thrust_sufficient P μ hm⟩
  intro guarantee
  by_contra h
  obtain ⟨j,hj,_,_,_,hs⟩ := signed_failure_certificate P hp μ hm h
  exact hs (guarantee j hj)

/-- At positive definite mass second moment, either specified nonzero sign is guaranteed precisely by force rank one. -/
theorem posDef_guarantee_iff (P : Plant) (hp : P.massMoment.PosDef) (μ : ℝ) (hm : μ≠0) :
    Guarantee P μ ↔ P.force.rank=1 := by
  rw [guarantee_iff P hp.posSemidef μ hm,or_iff_left (posDef_excludes_geometric hp μ)]

/-- Simultaneous guarantees at any fixed opposite thrust signs force and follow from raw force rank one. -/
theorem opposite_guarantees_iff (P : Plant) (hp : P.massMoment.PosSemidef) (pos neg : ℝ)
    (hpos : 0<pos) (hneg : neg<0) : (Guarantee P pos ∧ Guarantee P neg) ↔ P.force.rank=1 := by
  rw [guarantee_iff P hp pos hpos.ne',guarantee_iff P hp neg hneg.ne]
  exact ⟨fun ⟨a,b⟩ => a.elim id (fun x => b.elim id (fun y => (geometric_opposite hpos hneg ⟨x,y⟩).elim)),
    fun h => ⟨Or.inl h,Or.inl h⟩⟩

/-- Round9 thm:positive with the exact M1 quantifiers, the same original analytic jet, and both structural conclusions. -/
theorem signed_thrust_classification : SignedThrustStatement := by
  intro P hp
  refine ⟨fun μ hm => ⟨guarantee_iff P hp μ hm,?_⟩,fun h => posDef_guarantee_iff P h,opposite_guarantees_iff P hp⟩
  intro h
  obtain ⟨j,hj,ha,_,_,hs⟩ := signed_failure_certificate P hp μ hm h
  exact ⟨j,hj,ha,hs⟩

end RigidBodyFlatness.M5
