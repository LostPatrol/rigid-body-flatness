/- Extract a nonzero affine translation pair from arbitrary rank loss of the original twelve-state columns. -/
module
public import RigidBodyFlatness.M5Certificate
import RigidBodyFlatness.M3LocalMaps
import all RigidBodyFlatness.M3Certificate
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace RigidBodyFlatness.M6
open Matrix M3
open scoped Matrix.Norms.Elementwise

/-- A proper full-column span has a nonzero algebraic annihilator on all twelve physical variations. -/
theorem rank_certificate_of_deficient (P : Plant) (j : MotionJet) (hr : ¬FullFormalRank P j) :
    M5.RankCertificate P j := by
  let S := Submodule.span ℝ (Set.range fun a : ℕ × Fin 4 => varColumn P a.2 a.1 (motionPrefix a.1 j.val))
  have hn : S≠⊤ := hr
  obtain ⟨A,ha,hker⟩ := S.exists_dual_map_eq_bot_of_lt_top hn.lt_top inferInstance
  refine ⟨A,ha,fun i k => ?_⟩
  have h : A (varColumn P i k (motionPrefix k j.val)) ∈ S.map A :=
    ⟨_,Submodule.subset_span ⟨(k,i),rfl⟩,rfl⟩
  rwa [hker] at h

/-- A finite prefix projects onto every shorter raw prefix, including its time and physical state. -/
theorem raw_prefix_mono {a b : MotionData} {k N : ℕ} (h : motionPrefix N a=motionPrefix N b)
    (hk : k≤N) : motionPrefix k a=motionPrefix k b :=
  M3.motionPrefix_eq_of_le hk h

/-- All unmodified input-column readouts through the retained order have the same center value. -/
theorem raw_prefix_preserves (P : Plant) {a b : MotionData} {N : ℕ}
    (h : motionPrefix N a=motionPrefix N b) {k : ℕ} (hk : k≤N) (i : Fin 4) :
    varColumn P i k (motionPrefix k a)=varColumn P i k (motionPrefix k b) :=
  congrArg _ (raw_prefix_mono h hk)

/-- The physical acceleration of angular velocity associated to an original rotor variation. -/
def rawRate (P : Plant) : Four →ₗ[ℝ] V3 := P.inertia⁻¹.mulVecLin.comp P.moment.mulVecLin

/-- Every angular acceleration is available in the original rotor coordinates, independently of thrust. -/
theorem rawRate_onto (P : Plant) : Function.Surjective (rawRate P) := by
  intro v
  let u := (M2.controlEquiv P).symm (0,P.inertia *ᵥ v)
  have e := congrArg Prod.snd ((M2.controlEquiv P).apply_symm_apply (0,P.inertia *ᵥ v))
  change P.moment *ᵥ u=P.inertia *ᵥ v at e
  refine ⟨u,?_⟩
  change P.inertia⁻¹ *ᵥ (P.moment *ᵥ u)=v
  rw [e,mulVec_mulVec,nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp P.inertia_pos.isUnit),one_mulVec]

/-- A zero linear readout on the four raw basis directions is zero on every raw direction. -/
theorem zero_raw_basis (L : Four →ₗ[ℝ] ℝ) (h : ∀ i, L (Pi.single i 1)=0) (u : Four) : L u=0 := by
  have decomp : ∑ i, u i • (Pi.single i (1:ℝ) : Four) = u := by
    funext k; simp [Finset.sum_apply,Pi.smul_apply,Pi.single_apply]
  rw [←decomp,map_sum]; simp [h]

/-- The right-trivialized angular displacement of the first column is exactly the raw angular acceleration. -/
theorem column_one_tilt (P : Plant) (j : MotionData) (i : Fin 4) :
    (varColumn P i 1 (motionPrefix 1 j)).2.1 = rawRate P (Pi.single i 1) := by
  have h := (M3.ambientProbe_curve P j).deriv 0 (varColumn P i 0)
    ((M3.smooth_varColumn P i 0 j).differentiableAt (by simp))
  have tilt : HasDerivAt (fun s => (varColumn P i 0 (motionPrefix 0 (M3.ambientProbe P j s))).2.1)
      (plantD P 0 (varColumn P i 0) (motionPrefix 1 j)).2.1 0 := h.snd.fst
  have zero : (plantD P 0 (varColumn P i 0) (motionPrefix 1 j)).2.1=0 :=
    tilt.unique (hasDerivAt_const 0 (0 : V3))
  change (rawRate P (Pi.single i 1)-j.state.2.2 ⨯₃ 0)-(plantD P 0 (varColumn P i 0) _).2.1=_
  rw [zero,map_zero,sub_zero,sub_zero]

/-- The four physical injections into the original variational coordinates. -/
def pos : V3 →ₗ[ℝ] Variation := (LinearMap.inl ℝ _ _).comp (LinearMap.inl ℝ _ _)
/-- Inertial translational-velocity injection. -/
def vel : V3 →ₗ[ℝ] Variation := (LinearMap.inl ℝ _ _).comp (LinearMap.inr ℝ _ _)
/-- Right-trivialized physical attitude injection. -/
def tilt : V3 →ₗ[ℝ] Variation := (LinearMap.inr ℝ _ _).comp (LinearMap.inl ℝ _ _)
/-- Body angular-velocity injection. -/
def rate : V3 →ₗ[ℝ] Variation := (LinearMap.inr ℝ _ _).comp (LinearMap.inr ℝ _ _)

/-- A physical readout splits into the four original tangent blocks. -/
theorem row_split (A : Variation →ₗ[ℝ] ℝ) (v : Variation) : A v =
    A (pos v.1.1)+A (vel v.1.2)+A (tilt v.2.1)+A (rate v.2.2) := by
  rw [←map_add,←map_add,←map_add]
  exact congrArg A (by simp [pos,vel,tilt,rate])

/-- Source rank loss yields an affinely varying spatial covector, retaining the actual twelve-state row. -/
structure AffineRow (P : Plant) (j : MotionJet) where
  /-- The annihilator at the chosen reference time. -/
  row : Variation →ₗ[ℝ] ℝ
  /-- Inertial constant component of the affine vector. -/
  center : V3
  /-- Inertial slope in physical time. -/
  slope : V3
  /-- The two coefficients are jointly nonzero. -/
  nonzero : (center,slope)≠(0,0)
  /-- The translation inputs to the row sit in the raw position and velocity coordinates. -/
  translations : ∀ p v : V3, row ((p,v),(0,0)) = center ⬝ᵥ v - slope ⬝ᵥ p
  /-- The same row annihilates the entire original differential column family. -/
  columns : ∀ i k, row (varColumn P i k (motionPrefix k j.val))=0

/-- A row invisible on both translation blocks and on the zero and first raw columns vanishes identically. -/
theorem row_detected (P : Plant) (j : MotionJet) (A : Variation →ₗ[ℝ] ℝ)
    (hp : ∀ p, A (pos p)=0) (hv : ∀ v, A (vel v)=0)
    (h0 : ∀ i, A (varColumn P i 0 (motionPrefix 0 j.val))=0)
    (h1 : ∀ i, A (varColumn P i 1 (motionPrefix 1 j.val))=0) : A=0 := by
  have rates (v : V3) : A (rate v)=0 := by
    obtain ⟨u,rfl⟩ := rawRate_onto P v
    apply zero_raw_basis ((A.comp rate).comp (rawRate P)) _ u
    intro i
    change A (rate (rawRate P (Pi.single i 1)))=0
    have e := h0 i
    rw [row_split] at e
    change _ + _ + A (tilt 0) + A (rate (rawRate P (Pi.single i 1)))=0 at e
    simpa only [hp,hv,map_zero,zero_add] using e
  have tilts (v : V3) : A (tilt v)=0 := by
    obtain ⟨u,rfl⟩ := rawRate_onto P v
    apply zero_raw_basis ((A.comp tilt).comp (rawRate P)) _ u
    intro i
    change A (tilt (rawRate P (Pi.single i 1)))=0
    have e := h1 i
    rw [row_split,column_one_tilt] at e
    simpa only [hp,hv,rates,zero_add,add_zero] using e
  apply LinearMap.ext
  intro v
  change A v=0
  rw [row_split]; simp [hp,hv,tilts,rates]

/-- Extract the nonzero affine spatial vector from every deficient original plant jet. -/
theorem affine_row_of_deficient (P : Plant) (j : MotionJet) (hr : ¬FullFormalRank P j) : Nonempty (AffineRow P j) := by
  obtain ⟨A,hn,hcol⟩ := rank_certificate_of_deficient P j hr
  let v := A.comp vel
  let p := A.comp pos
  let center : V3 := fun i => v (Pi.single i 1)
  let slope : V3 := -fun i => p (Pi.single i 1)
  have cv (u : V3) : center ⬝ᵥ u=A (vel u) := M3.dot_dual v u
  have sp (u : V3) : slope ⬝ᵥ u= -A (pos u) := (neg_dotProduct _ _).trans (congrArg Neg.neg (M3.dot_dual p u))
  refine ⟨⟨A,center,slope,?_,?_,hcol⟩⟩
  · intro e
    apply hn (row_detected P j A _ _ (fun i => hcol i 0) (fun i => hcol i 1))
    · intro u; have s := sp u; rw [show slope=0 from congrArg Prod.snd e,zero_dotProduct] at s; linarith
    · intro u; have s := cv u; rwa [show center=0 from congrArg Prod.fst e,zero_dotProduct,eq_comm] at s
  · intro r s
    rw [cv,sp,row_split A ((r,s),(0,0))]
    simp; ring

end RigidBodyFlatness.M6
