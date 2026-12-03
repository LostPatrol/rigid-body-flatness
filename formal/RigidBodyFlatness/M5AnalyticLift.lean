/- Integrate an analytic constrained body history to a proper attitude, translation, and the original raw rotors. -/
module
public import RigidBodyFlatness.M5AnalyticLiftBase
public import RigidBodyFlatness.M5AnalyticTime
public import RigidBodyFlatness.Reconstruction
import all RigidBodyFlatness.AttitudePatch
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace RigidBodyFlatness.M5
open Filter Matrix
open scoped Topology ContDiff Matrix.Norms.Elementwise
attribute [local fun_prop] analyticAt_fst analyticAt_snd
variable {P : Plant} {μ : ℝ}

/-- The physical rotation equation preserves SO(3) locally from identity; the right Gram matrix is constant. -/
theorem proper_of_rotation_ode (R : ℝ → Mat3) (w : ℝ → V3) (h₀ : R 0=1)
    (h : ∀ᶠ t in 𝓝 0, HasDerivAt R (R t * hat (w t)) t) : ∀ᶠ t in 𝓝 0, ProperRotation (R t) := by
  have dr : ∀ᶠ t in 𝓝 0, HasDerivAt (fun z => R z * (R z)ᵀ) 0 t := by
    filter_upwards [h] with t ht
    have d := M2.derivAt_matMul ht (M2.derivAt_transpose ht)
    simpa only [transpose_mul,M2.hat_skew,neg_mul,mul_neg,Matrix.mul_assoc,add_neg_cancel] using d
  have gram := AnalyticODE.locally_constant dr
  have dc : ContinuousAt (fun t => (R t).det) 0 :=
    continuous_id.matrix_det.continuousAt.comp h.self_of_nhds.continuousAt
  have pos : ∀ᶠ t in 𝓝 0, 0 < (R t).det := dc.tendsto.eventually (lt_mem_nhds (by simp [h₀]))
  filter_upwards [gram,pos] with t ht hp
  have ort : R t * (R t)ᵀ = 1 := by simpa [h₀] using ht
  have det := congrArg Matrix.det ort
  rw [det_mul,det_transpose,det_one] at det
  exact ⟨mul_eq_one_comm.mp ort,by nlinarith⟩

namespace BodyArc
variable (B : BodyArc P μ)

/-- Mechanical coordinates integrated once angular speed has already been prescribed. -/
private abbrev Mechanical := (V3 × V3) × Mat3

/-- Unique original rotor allocation for the prescribed thrust and gyroscopic Euler torque. -/
def raw (t : ℝ) : Four := (M2.controlEquiv P).symm (B.thrust t,M2.eulerTorque P (B.w t) (deriv B.w t))

/-- Both physical allocation components are exactly realized at every time. -/
theorem raw_alloc (t : ℝ) :
    P.thrust (B.raw t) = B.thrust t ∧ P.moment *ᵥ B.raw t = M2.eulerTorque P (B.w t) (deriv B.w t) := by
  have h := (M2.controlEquiv P).apply_symm_apply (B.thrust t,M2.eulerTorque P (B.w t) (deriv B.w t))
  exact ⟨congrArg Prod.fst h,congrArg Prod.snd h⟩

/-- The four original rotor histories are locally real analytic. -/
theorem raw_analytic : AnalyticAt ℝ B.raw 0 := by
  obtain ⟨_,_,hw,hm⟩ := B.regular.self_of_nhds
  have torque : AnalyticAt ℝ (fun q : V3 × V3 => M2.eulerTorque P q.1 q.2) (B.w 0,deriv B.w 0) := by
    apply ContDiffAt.analyticAt
    apply contDiffAt_pi.mpr; intro i; fin_cases i <;> simp [M2.eulerTorque,cross_apply,mulVec,dotProduct] <;> fun_prop
  exact ((M2.controlEquiv P).symm.toContinuousLinearMap.analyticAt _).comp
    (hm.prod (torque.comp (f := fun s => (B.w s,deriv B.w s)) (hw.prod hw.deriv)))

/-- Integrate translation and attitude by a real analytic ODE, with angular speed and rotor values tied
to the supplied body history throughout a neighborhood. -/
theorem lift : Nonempty (Lift B) := by
  let f (z : ℝ × Mechanical) : Mechanical := ((z.2.1.2,P.gravity+P.mass⁻¹ • (z.2.2 *ᵥ (P.force *ᵥ B.raw z.1))),
    z.2.2 * hat (B.w z.1))
  let a : Mechanical := ((0,0),1)
  have hw := B.regular.self_of_nhds.2.2.1
  have hr := B.raw_analytic
  have hf : AnalyticAt ℝ f (0,a) := by
    have rawA : ContDiffAt ℝ ω (fun z : ℝ × Mechanical => B.raw z.1) (0,a) :=
      hr.contDiffAt.comp (f:=Prod.fst) (g:=B.raw) (0,a) contDiffAt_fst
    have wa : ContDiffAt ℝ ω (fun z : ℝ × Mechanical => B.w z.1) (0,a) :=
      hw.contDiffAt.comp (f:=Prod.fst) (g:=B.w) (0,a) contDiffAt_fst
    apply ContDiffAt.analyticAt
    refine (ContDiffAt.prodMk (contDiffAt_snd.comp _ (contDiffAt_fst.comp _ contDiffAt_snd)) ?_).prodMk ?_
    · apply contDiffAt_pi.mpr; intro i; simp [mulVec,dotProduct,Matrix.mul_apply]; fun_prop
    · apply contDiffAt_pi.mpr; intro i; apply contDiffAt_pi.mpr; intro k
      fin_cases k <;> simp [Matrix.mul_apply,hat,Fin.sum_univ_three] <;> fun_prop
  obtain ⟨s,hs₀,ha,hd⟩ := AnalyticODE.exists_analytic_timeCurve f a hf
  let x (t : ℝ) : State := ((s t).1,((s t).2,B.w t))
  have hrot : ∀ᶠ t in 𝓝 0, ProperRotation ((s t).2) :=
    proper_of_rotation_ode (fun t => (s t).2) B.w (congrArg Prod.snd hs₀) (hd.mono fun _ h => h.snd)
  have analytic : AnalyticAt ℝ x 0 := (analyticAt_fst.comp ha).prod ((analyticAt_snd.comp ha).prod hw)
  refine ⟨⟨x,B.raw,analytic.eventually_analyticAt.and hr.eventually_analyticAt,?_,
    .of_forall fun t => ⟨rfl,(B.raw_alloc t).1⟩,congrArg Prod.snd hs₀⟩⟩
  filter_upwards [hd,hrot,hw.eventually_analyticAt] with t dt rot dw
  have htr : HasDerivAt (fun z => (s z).1) (f (t,s t)).1 t := dt.fst
  have hro : HasDerivAt (fun z => (s z).2) (f (t,s t)).2 t := dt.snd
  refine ⟨rot,htr.prodMk (hro.prodMk ?_)⟩
  change HasDerivAt B.w (P.inertia⁻¹ *ᵥ (P.moment *ᵥ B.raw t - B.w t ⨯₃ (P.inertia *ᵥ B.w t))) t
  rw [(B.raw_alloc t).2,M2.eulerTorque,add_sub_cancel_right,mulVec_mulVec,
    nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp P.inertia_pos.isUnit),one_mulVec]
  exact dw.differentiableAt.hasDerivAt

end BodyArc
end RigidBodyFlatness.M5
