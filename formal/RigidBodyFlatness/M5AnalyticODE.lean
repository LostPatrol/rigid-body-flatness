/- Local real analytic integral curves obtained by time scaling an actual solution on a fixed path space. -/
module
public import RigidBodyFlatness.M5AnalyticIntegral
public import RigidBodyFlatness.M5AnalyticPath
public import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace RigidBodyFlatness.M5.AnalyticODE
open Filter Set MeasureTheory intervalIntegral
open scoped Topology ContDiff

/-- The analytic implicit function theorem with a separately supplied unknown-variable differential. -/
theorem analytic_implicit {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (H : V × E → E) (a : V) (b : E)
    (hH : AnalyticAt ℝ H (a,b)) (h0 : H (a,b) = 0)
    (hi : Function.Bijective (fderiv ℝ (fun v => H (a,v)) b)) :
    ∃ s : V → E, s a = b ∧ AnalyticAt ℝ s a ∧
      (∀ᶠ v in 𝓝 a, H (v,s v) = 0) ∧ (∀ᶠ z in 𝓝 (a,b), H z = 0 ↔ s z.1 = z.2) := by
  have h := hH.contDiffAt (n:=ω)
  let A := (fderiv ℝ H (a,b)).comp (ContinuousLinearMap.inr ℝ V E)
  have eq : fderiv ℝ (fun v => H (a,v)) b = A :=
    (hH.differentiableAt.hasFDerivAt.comp b ((hasFDerivAt_const a b).prodMk (hasFDerivAt_id b))).fderiv
  rw [eq] at hi
  have hinv : A.IsInvertible := ⟨ContinuousLinearEquiv.ofBijective A (LinearMap.ker_eq_bot.mpr hi.1)
    (LinearMap.range_eq_top.mpr hi.2),rfl⟩
  exact ⟨h.implicitFunction (by simp) hinv,h.implicitFunction_apply_self _ hinv,
    (h.contDiffAt_implicitFunction (by simp) hinv).analyticAt,
    h0 ▸ h.eventually_apply_implicitFunction (by simp) hinv,
    h0 ▸ h.eventually_apply_eq_iff_implicitFunction (by simp) hinv⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- A solution of the vector field gives a zero of the analytic path equation after time rescaling. -/
theorem stretched_solves (x : C(ℝ,E)) {f : E → E} {a : E} (hx : x 0 = a)
    (hd : ∀ᶠ t in 𝓝 0, HasDerivAt x (f (x t)) t)
    (G : C(UnitTime,E) → C(UnitTime,E))
    (hG : ∀ᶠ u in 𝓝 (ContinuousMap.const UnitTime a), ∀ t, G u t = f (u t)) :
    ∀ᶠ s in 𝓝 0, stretched x s - s • primitive (G (stretched x s)) - ContinuousMap.const UnitTime a = 0 := by
  have at0 : stretched x 0 = ContinuousMap.const UnitTime a := by ext t; simp [stretched,hx]
  have st : Tendsto (stretched x) (𝓝 0) (𝓝 (ContinuousMap.const UnitTime a)) :=
    at0 ▸ (continuous_stretched x).continuousAt.tendsto
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp hd
  filter_upwards [st.eventually hG,Metric.ball_mem_nhds (0:ℝ) hr] with s h near
  have small {t : ℝ} (ht : t ∈ Set.Icc 0 1) : s*t ∈ Metric.ball (0:ℝ) r := by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_mul,abs_of_nonneg ht.1]
    exact (mul_le_of_le_one_right (abs_nonneg _) ht.2).trans_lt (by simpa [Real.dist_eq] using near)
  ext t
  let U := G (stretched x s)
  have derivs {z : ℝ} (hz : z ∈ Set.uIcc (0:ℝ) (t:ℝ)) :
      HasDerivAt (fun v : ℝ => x (s*v)) (s • extend U z) z := by
    rw [Set.uIcc_of_le t.property.1] at hz
    have inI : z ∈ UnitTime := ⟨hz.1,hz.2.trans t.property.2⟩
    rw [extend_eq U inI,h]
    have dv := (hb (small inI)).scomp z ((hasDerivAt_id z).const_mul s)
    simpa [stretched,Function.comp_def] using dv
  have integral := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun _ hz => derivs hz)
    ((continuous_const.smul (extend U).continuous).intervalIntegrable _ _)
  change x (s*(t:ℝ)) - s • (∫ z in 0..(t:ℝ), extend U z) - a = 0
  rw [intervalIntegral.integral_smul] at integral
  simpa [mul_zero,hx,sub_eq_iff_eq_add,add_comm,sub_eq_zero] using integral.symm

/-- Every locally real-analytic autonomous vector field on a real Banach space admits
a locally real-analytic integral curve through its prescribed initial value. -/
theorem exists_analytic_integralCurve (f : E → E) (a : E) (hf : AnalyticAt ℝ f a) :
    ∃ x : ℝ → E, x 0 = a ∧ AnalyticAt ℝ x 0 ∧ ∀ᶠ t in 𝓝 0, HasDerivAt x (f (x t)) t := by
  let c := ContinuousMap.const UnitTime a
  obtain ⟨G,hG,eval⟩ := exists_superposition (K:=UnitTime) hf
  let H (z : ℝ × C(UnitTime,E)) := z.2 - z.1 • primitive (G z.2) - c
  have smooth : AnalyticAt ℝ H (0,c) := by
    change AnalyticAt ℝ (fun z : ℝ × C(UnitTime,E) => z.2 - z.1 • primitive (G z.2) - c) (0,c)
    have gh : AnalyticAt ℝ (fun z : ℝ × C(UnitTime,E) => G z.2) (0,c) :=
      hG.comp (f := Prod.snd) analyticAt_snd
    exact (analyticAt_snd.sub (analyticAt_fst.smul
      (((primitive (E:=E)).analyticAt _).comp gh))).sub analyticAt_const
  have zero : H (0,c) = 0 := by simp [H]
  have d0 : HasFDerivAt (fun u => H (0,u)) (ContinuousLinearMap.id ℝ _) c := by
    simpa [H] using (hasFDerivAt_id c).sub_const c
  obtain ⟨sol,_,an,_,unique⟩ := analytic_implicit H 0 c smooth zero
    (by rw [d0.fderiv]; exact Function.bijective_id)
  obtain ⟨x,hx,hd⟩ := continuous_curve hf
  have at0 : stretched x 0 = c := by ext t; simp [stretched,c,hx]
  have ct : ContinuousAt (fun s : ℝ => (s,stretched x s)) 0 :=
    continuousAt_id.prodMk (continuous_stretched x).continuousAt
  have agree : (fun s => sol s (1:UnitTime)) =ᶠ[𝓝 0] x := by
    filter_upwards [ct.tendsto.eventually (by simpa only [at0] using unique),
      stretched_solves x hx hd G eval] with s hu he
    have sol_eq := hu.mp he
    simpa [stretched] using congrArg (fun u : C(UnitTime,E) => u (1:UnitTime)) sol_eq
  let ev : C(UnitTime,E) →L[ℝ] E := ContinuousMap.evalCLM ℝ (1:UnitTime)
  have ae : AnalyticAt ℝ (fun s => sol s (1:UnitTime)) 0 :=
    (ev.analyticAt (sol 0)).comp an
  exact ⟨x,hx,ae.congr agree,hd⟩

end RigidBodyFlatness.M5.AnalyticODE
