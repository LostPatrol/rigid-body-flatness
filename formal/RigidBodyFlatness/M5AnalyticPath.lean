/- A convergent real Taylor series acts pointwise on continuous paths with the same local radius. -/
module
public import Mathlib.Analysis.Analytic.Inverse
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace RigidBodyFlatness.M5.AnalyticODE
open Filter Set Metric
open scoped Topology ENNReal NNReal
variable {K E F : Type*} [TopologicalSpace K] [CompactSpace K]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Apply one Taylor coefficient at each time of a continuous path. -/
def onPath {n : ℕ} (A : E [×n]→L[ℝ] F) : C(K,E) [×n]→L[ℝ] C(K,F) := by
  classical
  let m : (Fin n → C(K,E)) →ₘₗ[ℝ] C(K,F) := {
    toFun := fun v => ⟨fun t => A (fun i => v i t),A.cont.comp (continuous_pi fun i => (v i).continuous)⟩
    map_update_add' := fun v i x z => by
      ext t
      have eq (a : C(K,E)) :
          (fun k => Function.update v i a k t) = Function.update (fun k => v k t) i (a t) := by
        funext k; by_cases h : k=i <;> simp [Function.update,h]
      change A _ = A _ + A _
      rw [eq,eq,eq]; exact A.map_update_add _ _ _ _
    map_update_smul' := fun v i c x => by
      ext t
      have eq (a : C(K,E)) :
          (fun k => Function.update v i a k t) = Function.update (fun k => v k t) i (a t) := by
        funext k; by_cases h : k=i <;> simp [Function.update,h]
      change A _ = c • A _
      rw [eq,eq]; exact A.map_update_smul _ _ _ _ }
  exact m.mkContinuous ‖A‖ (fun v => (ContinuousMap.norm_le _ (by positivity)).mpr fun t =>
    (A.le_opNorm _).trans (mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀
      (fun _ _ => norm_nonneg _) (fun i _ => (v i).norm_coe_le_norm t)) (norm_nonneg _)))

/-- The lifted multilinear operation has its original pointwise value. -/
@[simp] theorem onPath_apply {n : ℕ} (A : E [×n]→L[ℝ] F) (v : Fin n → C(K,E)) (t : K) :
    onPath A v t = A (fun i => v i t) := rfl

/-- Pointwise extension of the Taylor coefficient does not increase its operator norm. -/
theorem onPath_norm {n : ℕ} (A : E [×n]→L[ℝ] F) : ‖onPath (K := K) A‖ ≤ ‖A‖ := by
  apply ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg _); intro v
  apply (ContinuousMap.norm_le _ (by positivity)).mpr; intro t
  exact (A.le_opNorm _).trans (mul_le_mul_of_nonneg_left
    (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => (v i).norm_coe_le_norm t)) (norm_nonneg _))

/-- A local analytic path operator agreeing with superposition wherever the path stays sufficiently close
to the constant center. Only analyticity of the original field at its initial point is required. -/
theorem exists_superposition [CompleteSpace F] {f : E → F} {a : E} (hf : AnalyticAt ℝ f a) :
    ∃ G : C(K,E) → C(K,F), AnalyticAt ℝ G (ContinuousMap.const K a) ∧
      ∀ᶠ u in 𝓝 (ContinuousMap.const K a), ∀ t, G u t = f (u t) := by
  obtain ⟨p,r,hp⟩ := hf
  obtain ⟨d,hd,hd'⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hp.r_pos
  let q : FormalMultilinearSeries ℝ C(K,E) C(K,F) := fun n => onPath (p n)
  obtain ⟨C,_,hC⟩ := p.norm_mul_pow_le_of_lt_radius (hd'.trans_le hp.r_le)
  have hq : (d : ℝ≥0∞) ≤ q.radius := q.le_radius_of_bound C fun n =>
    (mul_le_mul_of_nonneg_right (onPath_norm (K := K) (p n)) (by positivity)).trans (hC n)
  have base := q.hasFPowerSeriesOnBall (hd.trans_le hq)
  let c := ContinuousMap.const K a
  refine ⟨fun u => q.sum (u-c),?_,?_⟩
  · exact (show AnalyticAt ℝ q.sum (c-c) by simpa using base.analyticAt).comp (f := fun u => u-c)
      (analyticAt_id.sub analyticAt_const)
  · have near : ∀ᶠ u in 𝓝 c, u-c ∈ Metric.eball 0 d :=
      (show ContinuousAt (fun u : C(K,E) => u-c) c by fun_prop).tendsto.eventually
        (by rw [sub_self]; exact Metric.eball_mem_nhds (0 : C(K,E)) hd)
    filter_upwards [near] with u hu t
    have h := base.hasSum (Metric.eball_subset_eball hq hu)
    have ht := (ContinuousMap.evalCLM ℝ t).hasSum h
    have hb : (u-c) t ∈ Metric.eball 0 r := by
      rw [Metric.mem_eball,edist_zero_right] at hu ⊢
      have hall : ‖(u-c) t‖ₑ ≤ ‖u-c‖ₑ := by
        rw [← ofReal_norm,← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal ((u-c).norm_coe_le_norm t)
      exact hall.trans_lt (hu.trans hd')
    have he := ht.unique (hp.hasSum hb)
    simpa [c] using he

end RigidBodyFlatness.M5.AnalyticODE
