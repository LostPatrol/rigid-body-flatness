/- At zero thrust every admissible plant has the explicit analytic ballistic free-fall jet.
Its nonzero horizontal adjoint gives a singularity and unbounded minimum order on the zero slice. -/
module
public import RigidBodyFlatness.M6Results
public import RigidBodyFlatness.M5Certificate
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace RigidBodyFlatness.M6
open Matrix Filter M5
open scoped Topology Matrix.Norms.Elementwise

/-- Rest at elapsed time zero with identity attitude and every original rotor derivative zero. -/
def freeFallJet : MotionJet :=
  ⟨⟨0,((0,0),(1,0)),fun _ => 0⟩,by simp [ProperRotation]⟩

/-- The original translation follows the prescribed gravity field and attitude remains fixed. -/
def freeFallState (P : Plant) (t : ℝ) : State :=
  (((t^2/2) • P.gravity,t • P.gravity),(1,0))

/-- A horizontal unit vector exists for any body axis, including each coordinate-axis case. -/
private theorem horizontal_unit (P : Plant) : ∃ n : V3, n ⬝ᵥ n=1 ∧ n ⬝ᵥ P.axis=0 := by
  by_cases h : P.axis 0=0
  · exact ⟨Pi.single 0 1,by simp,by simpa using h⟩
  let v : V3 := ![-P.axis 1,P.axis 0,0]
  have vz : v≠0 := fun hz => h (congrFun hz 1)
  have perp : v ⬝ᵥ P.axis=0 := by simp [v,dotProduct,Fin.sum_univ_three]; ring
  exact ⟨(M2.length3 v)⁻¹ • v,M2.normalize_unit vz,by rw [smul_dotProduct,perp,smul_zero]⟩

/-- The constant horizontal body adjoint is stationary at zero angular speed and thrust. -/
private def freeFallArc (P : Plant) (n : V3) (h1 : n ⬝ᵥ n=1) (h2 : n ⬝ᵥ P.axis=0) : BodyArc P 0 where
  n := fun _ => n
  r := fun _ => 0
  w := fun _ => 0
  thrust := fun _ => 0
  regular := .of_forall fun _ => ⟨analyticAt_const,analyticAt_const,analyticAt_const,analyticAt_const⟩
  unit := h1
  center := rfl
  equations := .of_forall fun t => by
    simp [h2,EL,M4.Q,momentum,hasDerivAt_const,map_zero,LinearMap.zero_apply]

/-- The explicit zero-input ballistic motion realizes the body certificate in the original plant. -/
private def freeFallLift (P : Plant) (n : V3) (h1 : n ⬝ᵥ n=1) (h2 : n ⬝ᵥ P.axis=0) :
    Lift (freeFallArc P n h1 h2) where
  x := freeFallState P
  u := fun _ => 0
  regular := .of_forall fun _ => ⟨by unfold freeFallState; fun_prop,analyticAt_const⟩
  dynamics := .of_forall fun t => by
    have p : HasDerivAt (fun t : ℝ => (t^2/2) • P.gravity) (t • P.gravity) t := by
      have d : HasDerivAt (fun t : ℝ => t^2/2) t t := by
        convert ((hasDerivAt_id t).pow 2).div_const 2 using 1 <;> simp
      exact d.smul_const P.gravity
    have v : HasDerivAt (fun t : ℝ => t • P.gravity) P.gravity t := by simpa using (hasDerivAt_id t).smul_const P.gravity
    refine ⟨by simp [freeFallState,ProperRotation],?_⟩
    simpa only [Plant.rhs,freeFallState,mulVec_zero,smul_zero,add_zero,hat_zero,mul_zero,
      map_zero,LinearMap.zero_apply,sub_zero] using! (p.prodMk v).prodMk
        ((hasDerivAt_const t (1:Mat3)).prodMk (hasDerivAt_const t (0:V3)))
  agree := .of_forall fun _ => ⟨rfl,by simp [freeFallArc,Plant.thrust]⟩
  rotation_zero := rfl

/-- All four raw rotors of the explicit free fall are zero. Its actual analytic jet carries
one nonzero covector annihilating the complete variational column family. -/
theorem free_fall_certificate (P : Plant) : centerThrust P freeFallJet=0 ∧ AnalyticAtJet P freeFallJet ∧
    RankCertificate P freeFallJet ∧ ¬FullFormalRank P freeFallJet ∧ ¬FlatAt P freeFallJet := by
  obtain ⟨n,h1,h2⟩ := horizontal_unit P
  let L := freeFallLift P n h1 h2
  have same : L.jet=freeFallJet := by
    apply Subtype.ext
    change (⟨0,freeFallState P 0,fun k => iteratedDeriv k (fun _ : ℝ => (0:Four)) 0⟩ : MotionData)=
      ⟨0,((0,0),(1,0)),fun _ => 0⟩
    congr 1
    · simp [freeFallState]
    · funext k; cases k <;> simp
  rw [←same]
  exact ⟨L.thrust_zero,L.analytic,L.rank_certificate,L.rank_certificate.deficient,
    fun flat => L.rank_certificate.deficient (flat_fullFormalRank P L.jet flat)⟩

/-- In every physical neighborhood of free fall an analytic flat jet of strictly larger prescribed
minimum order has exactly zero center thrust and any prescribed identical raw input prefix. -/
theorem free_fall_neighborhood (P : Plant) (U : Set MotionJet) (hU : U ∈ 𝓝 freeFallJet) (N L : ℕ) :
    ∃ z ∈ U, motionPrefix N z.val=motionPrefix N freeFallJet.val ∧ AnalyticAtJet P z ∧
      axisRank P z=6 ∧ FlatAt P z ∧ centerThrust P z=0 ∧ (L : WithTop ℕ)<qMin P z := by
  obtain ⟨hz,_,_,hr,_⟩ := free_fall_certificate P
  simpa only [hz] using neighborhood_perturbation P freeFallJet hr U hU N L

/-- The entire zero reference-thrust slice has no finite uniform inverse-order bound for any plant. -/
theorem worstOrder_zero_thrust (P : Plant) : worstOrder P 0=⊤ := by
  obtain ⟨hz,_,_,hr,_⟩ := free_fall_certificate P
  rw [←hz]
  exact worstOrder_of_locallyUnbounded P freeFallJet (locally_unbounded P freeFallJet hr)

end RigidBodyFlatness.M6
