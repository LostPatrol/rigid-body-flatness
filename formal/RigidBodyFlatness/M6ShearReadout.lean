/- Identify the physical spatial angular readout with K_vᵀ λ − Lᵀ λ₁ of the manuscript shear. -/
module
public import RigidBodyFlatness.M6Shear
public import RigidBodyFlatness.M6CertificateSignals
import all RigidBodyFlatness.AttitudePatch
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace RigidBodyFlatness.M6
open Matrix M3 Filter
open scoped Topology ContDiff Matrix.Norms.Elementwise

/-- Applied inertial acceleration F=D²p−g₀ in the original raw inputs. -/
def appliedForce (P : Plant) (x : State) (u : Four) := x.2.1 *ᵥ (P.mass⁻¹ • (P.force *ᵥ u))

/-- The coefficient DT+L in the sheared velocity. -/
def shearG (P : Plant) (z : MotionLevel 0) : Mat3 :=
  shearDT P z.1.2.2.1 z.1.2.2.2 + shearL P z.1.2.2.1 z.1.2.2.2

/-- K_v=−hat(F)−D(DT+L), using the unmodified plant total derivative. -/
def shearKv (P : Plant) (j : MotionData) : Mat3 :=
  -hat (appliedForce P j.state (j.rotor 0)) - plantD P 0 (shearG P) (motionPrefix 1 j)

/-- The matrix being differentiated is a smooth finite observable in the original plant. -/
private theorem shearG_smooth (P : Plant) (z : MotionLevel 0) : ContDiffAt ℝ ∞ (shearG P) z := by
  have ht : ContDiffAt ℝ ∞ (fun q : MotionLevel 0 => q.1.2.2.1ᵀ) z := by
    apply contDiffAt_pi.mpr; intro i; apply contDiffAt_pi.mpr; intro l
    change ContDiffAt ℝ ∞ (fun q : MotionLevel 0 => q.1.2.2.1 l i) z
    fun_prop
  unfold shearG shearL shearDT shearE torqueN
  fun_prop

/-- Pushing a body pullback into space recovers the original spatial vector. -/
private theorem push_pull (R : Mat3) (hr : ProperRotation R) (v : V3) : R *ᵥ (Rᵀ *ᵥ v) = v := by
  rw [mulVec_mulVec,show R*Rᵀ=1 from (M2.rotation_transpose hr).1,one_mulVec]

/-- A variation with fixed spatial angle and zero angular rate reads the force-variation term −hat(F)η. -/
private theorem test_drift (P : Plant) (x : State) (hR : ProperRotation x.2.1) (u : Four) (η : V3) :
    P.varDrift x u ((0,0),(x.2.1ᵀ *ᵥ η,0)) =
      ((0,-(hat (appliedForce P x u) *ᵥ η)), (-(x.2.2 ⨯₃ (x.2.1ᵀ *ᵥ η)),0)) := by
  have f : P.mass⁻¹ • (x.2.1 *ᵥ ((x.2.1ᵀ *ᵥ η) ⨯₃ (P.force *ᵥ u))) = -(hat (appliedForce P x u) *ᵥ η) := by
    rw [M4.rotation_cross hR,push_pull _ hR,M3.hat_action,appliedForce,mulVec_smul,←map_smul,cross_anticomm]
  simp [Plant.varDrift,f]

/-- Affine evaluation in the physical body-momentum expression is the same scalar as the spatial shear. -/
theorem SpatialAffine.row_shear (a : SpatialAffine) (P : Plant) (q : ℝ × State) (rot : ProperRotation q.2.2.1)
    (v : Variation) : a.row P q v = shearRow P q.2.2.1 q.2.2.2 (a.value q.1) a.slope v := by
  have he := shearRow_eq_adjoint P q.2.2.1 rot q.2.2.2 (a.body q) (a.rate q) v
  simpa only [SpatialAffine.row,SpatialAffine.body,SpatialAffine.rate,push_pull _ rot] using he.symm

/-- The spatial angular coefficient is exactly the printed matrix formula at every physical jet.
A constant spatial angle with zero angular rate isolates this channel on a physical Cartan probe. -/
theorem SpatialAffine.angularWeight_eq_shear (a : SpatialAffine) (P : Plant) (j : MotionJet) :
    a.angularWeight P (motionPrefix 0 j.val) =
      (shearKv P j.val)ᵀ *ᵥ a.value j.val.time - (shearL P j.val.state.2.1 j.val.state.2.2)ᵀ *ᵥ a.slope := by
  obtain ⟨γ,hγ⟩ := M3.exists_physical_probe P j
  let q (s : ℝ) := ((γ s).val.time,(γ s).val.state)
  let R (s : ℝ) := (q s).2.2.1
  let w (s : ℝ) := (q s).2.2.2
  let g (s : ℝ) := shearG P (motionPrefix 0 (γ s).val)
  let dg := plantD P 0 (shearG P) (motionPrefix 1 j.val)
  let h (s : ℝ) := a.value (q s).1
  let force := appliedForce P j.val.state (j.val.rotor 0)
  have g₀ : (γ 0).val = j.val := hγ.center
  have R₀ : R 0 = j.val.state.2.1 := congrArg (fun z : MotionData => z.state.2.1) g₀
  have w₀ : w 0 = j.val.state.2.2 := congrArg (fun z : MotionData => z.state.2.2) g₀
  have time₀ : (q 0).1 = j.val.time := congrArg MotionData.time g₀
  have dR : HasDerivAt R (R 0 * hat (w 0)) 0 := by rw [R₀,w₀]; exact hγ.state.snd.fst
  have dh : HasDerivAt h a.slope 0 := by
    simpa only [h,q,SpatialAffine.value,one_smul] using ((hγ.time.sub_const a.time).smul_const a.slope).const_add a.center
  have dG : HasDerivAt g dg 0 := hγ.deriv 0 (shearG P) ((shearG_smooth _ _).differentiableAt (by simp))
  have dot (η : V3) : a.angularWeight P (motionPrefix 0 j.val) ⬝ᵥ η =
      a.value j.val.time ⬝ᵥ (shearKv P j.val *ᵥ η) -
        a.slope ⬝ᵥ (shearL P j.val.state.2.1 j.val.state.2.2 *ᵥ η) := by
    let ξ (s : ℝ) := (R s)ᵀ *ᵥ η
    let acc := -(hat force *ᵥ η)
    let v (s : ℝ) : Variation := ((0,s • acc),(ξ s,0))
    have dξ : HasDerivAt ξ (-(w 0 ⨯₃ ξ 0)) 0 := by
      simpa only [ξ,transpose_mul,M2.hat_skew,neg_mul,neg_mulVec,←mulVec_mulVec,M3.hat_action,mulVec_zero,add_zero]
        using M3.deriv_mulVec (M2.derivAt_transpose dR) (hasDerivAt_const 0 η)
    have dacc : HasDerivAt (fun s : ℝ => s • acc) acc 0 := by
      simpa only [id_eq,one_smul] using (hasDerivAt_id (0:ℝ)).smul_const acc
    have dvar : HasDerivAt v (P.varDrift j.val.state (j.val.rotor 0) (v 0)) 0 := by
      have he : v 0 = ((0,0),(j.val.state.2.1ᵀ *ᵥ η,0)) := by simp [v,ξ,R₀]
      rw [he,test_drift _ _ j.property]
      simpa only [←R₀,←w₀] using ((hasDerivAt_const 0 (0:V3)).prodMk dacc).prodMk (dξ.prodMk (hasDerivAt_const 0 (0:V3)))
    have original := a.row_deriv P hγ dvar
    have drift := M5.adjoint_drift P j.val.state (j.val.rotor 0)
      (a.body (j.val.time,j.val.state)) (a.rate (j.val.time,j.val.state)) (v 0) j.property
    let I (s : ℝ) := h s ⬝ᵥ (s • acc-g s *ᵥ η) + a.slope ⬝ᵥ (shearT P (R s) *ᵥ η)
    have same : (fun s => a.row P (q s) (v s)) = I := by
      funext s
      rw [a.row_shear P _ (γ s).property]
      simp [I,v,shearRow,g,shearG,h,q,ξ,R,motionPrefix,push_pull _ (γ s).property]
    have dgη := M3.deriv_mulVec dG (hasDerivAt_const (0:ℝ) η)
    have dtη := M3.deriv_mulVec (shearT_deriv P dR) (hasDerivAt_const (0:ℝ) η)
    have sheared := (M4.Chart.derivAt_dot dh (dacc.sub dgη)).add (M4.Chart.derivAt_dot (hasDerivAt_const 0 a.slope) dtη)
    change HasDerivAt I _ 0 at sheared
    rw [←same] at sheared
    have eq : a.bodyWeight P (motionPrefix 0 j.val) ⬝ᵥ ξ 0 = _ :=
      drift.symm.trans (original.unique sheared)
    have work := a.angular_pair P (motionPrefix 0 j.val) j.property (ξ 0)
    have spatial : (motionPrefix 0 j.val).1.2.2.1 *ᵥ ξ 0 = η := by
      dsimp only [ξ,motionPrefix]; rw [R₀,push_pull _ j.property]
    rw [spatial] at work
    rw [work,eq]
    simp only [Pi.sub_apply,zero_smul,zero_sub,mulVec_zero,add_zero,zero_dotProduct,zero_add,h,time₀,g,g₀,shearG,motionPrefix,
      shearKv,dg,force,acc,R₀,w₀,sub_mulVec,neg_mulVec,add_mulVec,dotProduct_add,dotProduct_sub,dotProduct_neg]
    ring
  apply dotProduct_eq _ _
  intro η
  rw [dot,dotProduct_comm (_ - _) η,dotProduct_sub,dotProduct_transpose_mulVec,dotProduct_transpose_mulVec]

end RigidBodyFlatness.M6
