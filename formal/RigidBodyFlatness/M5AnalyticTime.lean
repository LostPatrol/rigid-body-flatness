/- Local conservation and real-analytic initial-value solutions with an explicit physical time. -/
module
public import RigidBodyFlatness.M5AnalyticODE
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace RigidBodyFlatness.M5.AnalyticODE
open Filter Set Metric
open scoped Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- An everywhere vanishing derivative on a neighborhood gives a single constant germ. -/
theorem locally_constant {f : ℝ → E} (h : ∀ᶠ t in 𝓝 0, HasDerivAt f 0 t) :
    f =ᶠ[𝓝 0] fun _ => f 0 := by
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp h
  filter_upwards [Metric.ball_mem_nhds (0:ℝ) hr] with t ht
  have bd := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f:=f) (f':=fun _ => 0) (C:=0)
    (fun _ hs => (hb hs).hasDerivWithinAt) (fun _ _ => (norm_zero (E:=E)).le)
    (convex_ball (0:ℝ) r) (Metric.mem_ball_self hr) ht
  exact sub_eq_zero.mp (by simpa using bd)

/-- Augmentation by a time component reduces an analytic nonautonomous equation to the autonomous theorem. -/
theorem exists_analytic_timeCurve [CompleteSpace E] (f : ℝ × E → E) (a : E)
    (hf : AnalyticAt ℝ f (0,a)) :
    ∃ x : ℝ → E, x 0 = a ∧ AnalyticAt ℝ x 0 ∧ ∀ᶠ t in 𝓝 0, HasDerivAt x (f (t,x t)) t := by
  obtain ⟨z,h₀,hz,h⟩ := exists_analytic_integralCurve (fun u : ℝ × E => ((1:ℝ),f u)) (0,a)
    (analyticAt_const.prod hf)
  have hd : ∀ᶠ t in 𝓝 0, HasDerivAt (fun s => (z s).1 - s) 0 t := by
    filter_upwards [h] with t ht
    have first : HasDerivAt (fun v => (z v).1) (1:ℝ) t := ht.fst
    simpa [Pi.sub_def,id_def] using first.sub (hasDerivAt_id t)
  have time := (locally_constant hd).mono fun t ht => show (z t).1=t from sub_eq_zero.mp (by simpa [h₀] using ht)
  refine ⟨fun t => (z t).2,congrArg Prod.snd h₀,analyticAt_snd.comp hz,?_⟩
  filter_upwards [h,time] with t ht he
  have hp : z t = (t,(z t).2) := Prod.ext he rfl
  have last : HasDerivAt (fun u => (z u).2) (f (z t)) t := ht.snd
  simpa only [←hp] using last

end RigidBodyFlatness.M5.AnalyticODE
