/- Real physical-time motions for the full-axis perturbation. Translation is integrated from
its actual initial data and all Cartan derivatives agree with ordinary derivatives of the path. -/
module
public import RigidBodyFlatness.M6PerturbTaylor
public import RigidBodyFlatness.M3Physical
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace RigidBodyFlatness.M6
open Matrix PowerSeries Filter M3 MeasureTheory
open scoped Topology ContDiff Matrix.Norms.Elementwise

/-- Local path with the true original state equation, actual actuator histories and reference time.
The path parameter is elapsed physical time from the reference. -/
structure RawPath (P : Plant) where
  time : ℝ
  x : ℝ → State
  u : ℝ → Four
  input_smooth : ∀ᶠ t in 𝓝 0, ContDiffAt ℝ ∞ u t
  proper : ∀ᶠ t in 𝓝 0, ProperRotation (x t).2.1
  equation : ∀ᶠ t in 𝓝 0, HasDerivAt x (P.rhs (x t) (u t)) t

namespace RawPath
variable {P : Plant} (L : RawPath P)

/-- Raw input derivatives and actual state of this time-parametrized path. -/
def data (s : ℝ) : MotionData := ⟨L.time+s,L.x s,fun k => iteratedDeriv k L.u s⟩

/-- Reference jet realized by this path on the original model. -/
def center : MotionJet := ⟨L.data 0,L.proper.self_of_nhds⟩

/-- Original Cartan prolongations of each finite smooth observation along the actual path. -/
theorem read_iter (n : ℕ) (f : MotionLevel n → ℝ) (hf : ContDiff ℝ ∞ f) (k : ℕ) :
    (fun t => plantIter P n f k (motionPrefix (n+k) (L.data t))) =ᶠ[𝓝 0]
      iteratedDeriv k (fun t => f (motionPrefix n (L.data t))) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    filter_upwards [eventually_eventually_nhds.mpr ih,L.input_smooth,L.equation] with t he hu hx
    have smooth (m : ℕ) : ContDiffAt ℝ ∞ (iteratedDeriv m L.u) t := by
      induction m with
      | zero => simpa using hu
      | succ m ih => rw [iteratedDeriv_succ]; exact ih.derivWithin (by simp)
    have hp : HasDerivAt (fun s => motionPrefix (n+k) (L.data s))
        ((1,P.rhs (L.x t) (L.u t)),fun i => iteratedDeriv (i.val+1) L.u t) t := by
      refine (((hasDerivAt_id t).const_add L.time).prodMk hx).prodMk (hasDerivAt_pi.mpr fun i => ?_)
      rw [iteratedDeriv_succ]; exact ((smooth i.val).differentiableAt (by simp)).hasDerivAt
    have hd := ((Prolongation.smooth_plantIter P n f (L.data t) hf.contDiffAt k).differentiableAt
      (by simp)).hasFDerivAt.comp_hasDerivAt t hp
    have eg : (fun s => plantIter P n f k (motionPrefix _ (L.data s))) =ᶠ[𝓝 t]
      iteratedDeriv k (fun s => f (motionPrefix n (L.data s))) := he
    rw [iteratedDeriv_succ,←eg.deriv_eq]
    simpa only [plantIter,plantD,motionPrefix,data,iteratedDeriv_zero,Function.comp_def] using! hd.deriv.symm

/-- The formal physical axis of the realized raw jet is the ordinary Taylor series of its measured axis. -/
theorem axis_taylor (i : Fin 3) : axisSeries P L.center.val i =
    timeTaylor (fun t => ((L.x t).2.1 *ᵥ P.axis) i) := by
  let f (q : MotionLevel 0) := (q.1.2.2.1 *ᵥ P.axis) i
  have smooth : ContDiff ℝ ∞ f := by simp [f,mulVec,dotProduct]; fun_prop
  have lift := (axis_lift P i).unique (sourceTaylor_is P f smooth)
  change (fun j => axisSeries P j i) L.center.val = _
  rw [lift]; ext k
  simpa only [sourceTaylor,coeff_mk,timeTaylor] using! congrArg (· / (k.factorial : ℝ))
    (L.read_iter 0 f smooth k).self_of_nhds

end RawPath

/-- Integrate any locally continuous physical velocity with a chosen initial value. -/
theorem local_primitive {f : ℝ → V3} (hf : ∀ᶠ t in 𝓝 0, ContinuousAt f t) (v : V3) :
    ∃ F : ℝ → V3, F 0=v ∧ ∀ᶠ t in 𝓝 0, HasDerivAt F (f t) t := by
  obtain ⟨r,hr,rb⟩ := Metric.mem_nhds_iff.mp hf
  let U := Metric.ball (0:ℝ) r
  have hu : ContinuousOn f U := fun t ht => (rb ht).continuousWithinAt
  refine ⟨fun s => v+∫ t in (0:ℝ)..s, f t,by simp,?_⟩
  filter_upwards [Metric.ball_mem_nhds (0:ℝ) hr] with t ht
  have sub : Set.uIcc 0 t ⊆ U := by
    rw [← segment_eq_uIcc]; exact (convex_ball (0:ℝ) r).segment_subset (Metric.mem_ball_self hr) ht
  exact (intervalIntegral.integral_hasDerivAt_right (hu.mono sub).intervalIntegrable
    (hu.stronglyMeasurableAtFilter Metric.isOpen_ball t ht) (rb ht)).const_add v

/-- Real angular data with an allocated rotor history determine an original motion after
two physical-time quadratures. Both free initial translation vectors are preserved. -/
theorem realize_rotation (P : Plant) (t₀ : ℝ) (p₀ v₀ : V3) (R : ℝ → Mat3) (w : ℝ → V3) (u : ℝ → Four)
    (hu : ∀ᶠ t in 𝓝 0, ContDiffAt ℝ ∞ u t) (hp : ∀ᶠ t in 𝓝 0, ProperRotation (R t))
    (hR : ∀ᶠ t in 𝓝 0, HasDerivAt R (R t*hat (w t)) t)
    (hw : ∀ᶠ t in 𝓝 0, HasDerivAt w (P.inertia⁻¹ *ᵥ (P.moment *ᵥ u t-w t ⨯₃ (P.inertia *ᵥ w t))) t) :
    ∃ L : RawPath P, L.time=t₀ ∧ (L.x 0).1=(p₀,v₀) ∧
      (∀ t, (L.x t).2=(R t,w t)) ∧ L.u=u := by
  let a (t : ℝ) := P.gravity+P.mass⁻¹ • (R t *ᵥ (P.force *ᵥ u t))
  have ac : ∀ᶠ t in 𝓝 0, ContinuousAt a t := by
    filter_upwards [hu,hR] with t us rs
    have rc := rs.continuousAt; have uc := us.continuousAt
    dsimp only [a]; fun_prop
  obtain ⟨v,hv,dv⟩ := local_primitive ac v₀
  obtain ⟨p,hp₀,dp⟩ := local_primitive (dv.mono fun _ h => h.continuousAt) p₀
  refine ⟨⟨t₀,fun t => ((p t,v t),(R t,w t)),u,hu,hp,?_⟩,rfl,Prod.ext hp₀ hv,fun _ => rfl,rfl⟩
  filter_upwards [dp,dv,hR,hw] with t p' v' R' w'
  exact (p'.prodMk v').prodMk (R'.prodMk w')

end RigidBodyFlatness.M6
