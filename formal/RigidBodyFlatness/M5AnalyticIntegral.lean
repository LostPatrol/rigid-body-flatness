/- Volterra integration on a fixed compact parameter interval and continuous time-rescaling of a solution. -/
module
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.ContinuousMap.Ordered
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace RigidBodyFlatness.M5.AnalyticODE
open Filter Set MeasureTheory intervalIntegral
open scoped Topology ContDiff
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- The fixed interval for paths used in the time-rescaled integral equation. -/
abbrev UnitTime := Set.Icc (0:ℝ) 1

/-- Extend a unit-time path constantly past each endpoint for interval integration. -/
def extend (v : C(UnitTime,E)) : C(ℝ,E) := ContinuousMap.IccExtend zero_le_one v

omit [NormedSpace ℝ E] [CompleteSpace E] in
/-- Agreement of the extended integrand with its original values on the integration interval. -/
theorem extend_eq (v : C(UnitTime,E)) {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) :
    extend v s = v ⟨s,hs⟩ := congrArg v (Set.projIcc_of_mem zero_le_one hs)

/-- Volterra integration from zero, as a bounded real linear operator on continuous paths. -/
def primitive : C(UnitTime,E) →L[ℝ] C(UnitTime,E) := by
  let V : C(UnitTime,E) →ₗ[ℝ] C(UnitTime,E) := {
    toFun := fun v => ⟨fun s => ∫ t in 0..(s:ℝ), extend v t,
      (continuous_primitive (fun a b => (extend v).continuous.intervalIntegrable a b) 0).comp
        continuous_subtype_val⟩
    map_add' := fun u v => by
      ext s
      exact intervalIntegral.integral_add ((extend u).continuous.intervalIntegrable _ _)
        ((extend v).continuous.intervalIntegrable _ _)
    map_smul' := fun c v => by ext s; exact intervalIntegral.integral_smul c _ }
  apply V.mkContinuous 1; intro v
  rw [one_mul]
  apply (ContinuousMap.norm_le _ (norm_nonneg _)).mpr; intro s
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a:=0) (b:=(s:ℝ)) (f:=extend v)
    (C:=‖v‖) (fun t _ => v.norm_coe_le_norm (Set.projIcc 0 1 zero_le_one t))
  exact h.trans (by rw [sub_zero,abs_of_nonneg s.property.1]; exact mul_le_of_le_one_right (norm_nonneg _) s.property.2)

/-- Continuous time-rescaling of a global continuous curve on the unit interval. -/
def stretched (x : C(ℝ,E)) (s : ℝ) : C(UnitTime,E) :=
  ⟨fun t => x (s * (t:ℝ)),x.continuous.comp (continuous_const.mul continuous_subtype_val)⟩

omit [NormedSpace ℝ E] [CompleteSpace E] in
/-- Uniform continuity with respect to the time-stretch parameter in the compact-open path topology. -/
theorem continuous_stretched (x : C(ℝ,E)) : Continuous (stretched x) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact x.continuous.comp (continuous_fst.mul (continuous_subtype_val.comp continuous_snd))

/-- Classical real Picard theory supplies an actual continuous integral curve on a neighborhood. -/
theorem continuous_curve {f : E → E} {a : E} (hf : AnalyticAt ℝ f a) :
    ∃ x : C(ℝ,E), x 0 = a ∧ ∀ᶠ t in 𝓝 0, HasDerivAt x (f (x t)) t := by
  obtain ⟨z,h₀,r,hr,hz⟩ := (hf.contDiffAt (n:=1)).exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀ 0
  let d := r/2
  have hd : 0 < d := by dsimp [d]; positivity
  have hle : -d ≤ d := by linarith
  have inside : Set.Icc (-d) d ⊆ Set.Ioo (0-r) (0+r) := fun t ht => by
    dsimp [d] at ht; constructor <;> linarith [ht.1,ht.2]
  let v : C(Set.Icc (-d) d,E) := ⟨fun t => z t,
    continuousOn_iff_continuous_domRestrict.mp (fun t ht => (hz t (inside ht)).continuousAt.continuousWithinAt)⟩
  let x := ContinuousMap.IccExtend hle v
  have eq (t : ℝ) (ht : t ∈ Set.Icc (-d) d) : x t = z t := by
    change v (Set.projIcc _ _ _ t) = _
    rw [Set.projIcc_of_mem hle ht]; rfl
  have eqnear : (x : ℝ → E) =ᶠ[𝓝 0] z := by
    filter_upwards [Ioo_mem_nhds (by linarith : -d < 0) hd] with t ht
    exact eq t ⟨ht.1.le,ht.2.le⟩
  refine ⟨x,eqnear.self_of_nhds.trans h₀,?_⟩
  filter_upwards [eqnear.eventually_nhds,Ioo_mem_nhds (by linarith : -r < 0) hr] with t he ht
  have hdv := (hz t (by simpa using ht)).congr_of_eventuallyEq he
  rw [he.self_of_nhds]; exact hdv

end RigidBodyFlatness.M5.AnalyticODE
