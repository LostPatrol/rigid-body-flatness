/- Affine readouts and differential identities on arbitrary original physical jets, using the body angular coordinate. -/
module
public import RigidBodyFlatness.M6CertificateAxis
public import RigidBodyFlatness.M3HeightChartPivot
public import RigidBodyFlatness.M3MapPull
public import RigidBodyFlatness.M5AnalyticBorder
import all RigidBodyFlatness.AttitudePatch
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace RigidBodyFlatness.M6
open M3 M5 Matrix Filter Prolongation
open scoped Topology Matrix.Norms.Elementwise ContDiff
attribute [local fun_prop] analyticAt_fst analyticAt_snd

/-- A fixed inertial affine function of physical time, anchored at the original reference time. -/
structure SpatialAffine where
  /-- Original time about which the formal series is taken. -/
  time : ℝ
  /-- Value of the inertial affine row at this time. -/
  center : V3
  /-- Its inertial derivative. -/
  slope : V3

/-- Reuse both inertial coefficients of the actual column annihilator. -/
def AffineRow.spatial {P : Plant} {j : MotionJet} (W : AffineRow P j) : SpatialAffine :=
  ⟨j.val.time,W.center,W.slope⟩

namespace SpatialAffine
variable (a : SpatialAffine)

/-- Lambda in space at an arbitrary physical time. -/
def value (t : ℝ) := a.center + (t-a.time) • a.slope

/-- Pull the affine value into the moving physical body. -/
def body (q : ℝ × State) := q.2.2.1ᵀ *ᵥ a.value q.1

/-- Pull the inertial affine slope into the moving physical body. -/
def rate (q : ℝ × State) := q.2.2.1ᵀ *ᵥ a.slope

/-- The genuine raw-state covector computed by the moving-body form of the variational shear. -/
def row (P : Plant) (q : ℝ × State) := M5.adjoint P q.2.2.1 (a.body q) (a.rate q) q.2.2.2

/-- Physical rotations recover the inertial affine translation row without a coordinate loss. -/
theorem row_translations (P : Plant) (q : ℝ × State) (rot : ProperRotation q.2.2.1) (p v : V3) :
    a.row P q ((p,v),(0,0))= a.value q.1 ⬝ᵥ v - a.slope ⬝ᵥ p := by
  have rr : q.2.2.1*q.2.2.1ᵀ=1 := (M2.rotation_transpose rot).1
  change (q.2.2.1 *ᵥ (q.2.2.1ᵀ *ᵥ _)) ⬝ᵥ v - (q.2.2.1 *ᵥ (q.2.2.1ᵀ *ᵥ _)) ⬝ᵥ p - _ - _ = _
  rw [mulVec_mulVec,rr,one_mulVec,mulVec_mulVec,rr,one_mulVec]; simp

/-- Signed thrust channel of the affine invariant. -/
def thrustWeight (P : Plant) (q : ℝ × State) := a.body q ⬝ᵥ P.axis

/-- Coefficient of the right-trivialized angular displacement `ξ` in the physical first variation. -/
def bodyWeight (P : Plant) (z : MotionLevel 0) : V3 :=
  M5.EL P (a.body z.1) (a.rate z.1) z.1.2.2.2 (P.rhs z.1.2 (z.2 0)).2.2 +
    P.thrust (z.2 0) • (P.axis ⨯₃ a.body z.1)

/-- Spatial angular coefficient for the manuscript convention `δR=hat(η) R`. -/
def angularWeight (P : Plant) (z : MotionLevel 0) : V3 := z.1.2.2.1 *ᵥ a.bodyWeight P z

/-- The spatial coefficient comes from a genuine coordinate change at physical rotations. -/
theorem angular_pair (P : Plant) (z : MotionLevel 0) (rot : ProperRotation z.1.2.2.1) (ξ : V3) :
    a.angularWeight P z ⬝ᵥ (z.1.2.2.1 *ᵥ ξ) = a.bodyWeight P z ⬝ᵥ ξ := M2.rotation_dot rot _ _

/-- The adjoint always pairs the true raw input through the scalar signed-thrust channel. -/
theorem row_input (P : Plant) (q : ℝ × State) (rot : ProperRotation q.2.2.1) (u : Four) :
    a.row P q (P.varInput q.2 u)=P.thrust u*a.thrustWeight P q := by
  change (q.2.2.1 *ᵥ a.body q) ⬝ᵥ (P.mass⁻¹ • (q.2.2.1 *ᵥ (P.force *ᵥ u))) - _ - _ - _ = _
  rw [←mulVec_smul,M2.rotation_dot rot,M5.force_per_mass,dotProduct_add,dotProduct_smul]
  simp [Plant.varInput,thrustWeight]

/-- Appropriate derivative of the body and slope along every physical Cartan tangent. -/
theorem row_deriv (P : Plant) {γ : ℝ → MotionData} {j : MotionData} (h : PlantCurveAt P γ j)
    {v : ℝ → Variation} {dv : Variation} (hv : HasDerivAt v dv 0) :
    HasDerivAt (fun s => a.row P ((γ s).time,(γ s).state) (v s))
      (M5.adjointRate P j.state.2.1 (a.body (j.time,j.state)) (a.rate (j.time,j.state)) j.state.2.2
        (P.rhs j.state (j.rotor 0)).2.2 (v 0) + a.row P (j.time,j.state) dv) 0 := by
  let R (s : ℝ) := (γ s).state.2.1
  let w (s : ℝ) := (γ s).state.2.2
  let n (s : ℝ) := a.body ((γ s).time,(γ s).state)
  let r (s : ℝ) := a.rate ((γ s).time,(γ s).state)
  have hR : HasDerivAt R (R 0 * hat (w 0)) 0 := by
    change HasDerivAt R ((γ 0).state.2.1 * hat (γ 0).state.2.2) 0
    rw [h.center]; exact h.state.snd.fst
  have hw : HasDerivAt w (P.rhs j.state (j.rotor 0)).2.2 0 := h.state.snd.snd
  have hl : HasDerivAt (fun s => a.value (γ s).time) a.slope 0 := by
    simpa only [value,one_smul] using ((h.time.sub_const a.time).smul_const a.slope).const_add a.center
  have tr := M2.derivAt_transpose hR
  have hn : HasDerivAt n (r 0-w 0 ⨯₃ n 0) 0 := by
    have eqn : (R 0*hat (w 0))ᵀ *ᵥ a.value (γ 0).time+(R 0)ᵀ *ᵥ a.slope = r 0-w 0 ⨯₃ n 0 := by
      rw [transpose_mul,M2.hat_skew,neg_mul,neg_mulVec,←mulVec_mulVec,M3.hat_action]
      change -(_ ⨯₃ n 0)+r 0=r 0-_ ; abel
    rw [←eqn]; exact M3.deriv_mulVec tr hl
  have hr : HasDerivAt r (-(w 0 ⨯₃ r 0)) 0 := by
    have eqn : (R 0*hat (w 0))ᵀ *ᵥ a.slope+(R 0)ᵀ *ᵥ 0= -(w 0 ⨯₃ r 0) := by
      rw [mulVec_zero,add_zero,transpose_mul,M2.hat_skew,neg_mul,neg_mulVec,←mulVec_mulVec,M3.hat_action]; rfl
    rw [←eqn]; exact M3.deriv_mulVec tr (hasDerivAt_const 0 a.slope)
  simpa only [n,r,w,R,h.center,row] using M5.adjoint_deriv hR hn hr hw hv

/-- Transposition preserves analyticity of finite matrix-valued signals. -/
@[local fun_prop] private theorem transpose_analytic {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f : X → Mat3} {x : X} (hf : AnalyticAt ℝ f x) : AnalyticAt ℝ (fun t => (f t)ᵀ) x := by
  apply AnalyticAt.pi; intro i; apply AnalyticAt.pi; intro k
  apply ContDiffAt.analyticAt
  have h := hf.contDiffAt (n:=ω)
  change ContDiffAt ℝ ω (fun z => f z k i) x
  fun_prop

/-- The scalar affine row is smooth jointly in the physical state, time, and variation. -/
theorem row_smooth (P : Plant) : ContDiff ℝ ∞ (fun z : (ℝ × State) × Variation => a.row P z.1 z.2) := by
  apply contDiff_iff_contDiffAt.mpr; intro x
  apply AnalyticAt.contDiffAt
  change AnalyticAt ℝ (fun z : (ℝ × State) × Variation =>
    (z.1.2.2.1 *ᵥ a.body z.1) ⬝ᵥ z.2.1.2 - (z.1.2.2.1 *ᵥ a.rate z.1) ⬝ᵥ z.2.1.1 -
    a.body z.1 ⬝ᵥ (z.2.2.1 ⨯₃ (Mc P *ᵥ z.1.2.2.2) + Mc P *ᵥ z.2.2.2) -
    momentum P (a.body z.1) (a.rate z.1) z.1.2.2.2 ⬝ᵥ z.2.2.1) x
  unfold M5.momentum body rate value
  fun_prop

/-- The scalar thrust weight is smooth at all original finite prefixes. -/
theorem thrust_smooth (P : Plant) : ContDiff ℝ ∞ (a.thrustWeight P) := by
  apply contDiff_iff_contDiffAt.mpr; intro x; apply AnalyticAt.contDiffAt
  unfold thrustWeight body value; fun_prop

/-- The angular weight is a smooth function of the actual zero-order raw rotor and state. -/
theorem body_smooth (P : Plant) : ContDiff ℝ ∞ (a.bodyWeight P) := by
  apply contDiff_iff_contDiffAt.mpr; intro x
  have hd : ContDiffAt ℝ ∞ (fun z : MotionLevel 0 => (P.rhs z.1.2 (z.2 0)).2.2) x :=
    (P.contDiff_rhs.contDiffAt.comp (f:=fun z : MotionLevel 0 => (z.1.2,z.2 0)) x (by fun_prop)).snd.snd
  have ht : ContDiffAt ℝ ∞ (fun z : MotionLevel 0 => P.thrust (z.2 0)) x := by
    change ContDiffAt ℝ ∞ (fun z : MotionLevel 0 => (M2.controlEquiv P (z.2 0)).1) x; fun_prop
  have hb : ContDiffAt ℝ ∞ (fun z : MotionLevel 0 => a.body z.1) x := by
    apply AnalyticAt.contDiffAt; unfold body value; fun_prop
  have hr : ContDiffAt ℝ ∞ (fun z : MotionLevel 0 => a.rate z.1) x := by
    apply AnalyticAt.contDiffAt; unfold rate; fun_prop
  have h := ((M5.RegularODE.residual_analytic P _).contDiffAt (n:=∞)).comp (f:=fun z : MotionLevel 0 =>
    ((a.body z.1,a.rate z.1,z.1.2.2.2),((P.rhs z.1.2 (z.2 0)).2.2,P.thrust (z.2 0)))) x
      ((hb.prodMk (hr.prodMk (by fun_prop))).prodMk (hd.prodMk ht))
  change ContDiffAt ℝ ∞ (fun z : MotionLevel 0 => EL P _ _ _ _ + _) x
  simpa only [Function.comp_def,M5.RegularODE.residual,neg_sub,sub_neg_eq_add,add_comm] using h.fst.neg

/-- The corresponding spatial angular weight has the same finite raw arity. -/
theorem angular_smooth (P : Plant) : ContDiff ℝ ∞ (a.angularWeight P) := by
  have hb := a.body_smooth P
  apply contDiff_pi.mpr; intro i; simp only [angularWeight,mulVec,dotProduct]; fun_prop

end SpatialAffine
end RigidBodyFlatness.M6
