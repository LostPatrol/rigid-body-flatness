/- Local finite output observables and physical-time and independent vertical variations. -/
module

public import RigidBodyFlatness.Prolongation
public import RigidBodyFlatness.WeightedObstruction
public import Mathlib.Analysis.Calculus.Deriv.Mul

@[expose] public section
noncomputable section
open Filter
open scoped Topology ContDiff Matrix.Norms.Elementwise

namespace RigidBodyFlatness.M3.Necessary

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Near the specified full jet an observable has a smooth finite representative. -/
def Observable (y : OutputJet) (f : OutputJet → E) : Prop :=
  ∃ (n : ℕ) (g : FreeLevel n → E), (∀ᶠ z in 𝓝 y, ContDiffAt ℝ ∞ g (freePrefix n z)) ∧
    f =ᶠ[𝓝 y] fun z => g (freePrefix n z)

/-- The derivative-value shift along physical time, truncated to an arbitrary finite prefix. -/
def velocity (n : ℕ) (y : OutputJet) : FreeLevel n := (1, fun i => y.2 (i.val + 1))

/-- A single independent variation in the derivative layer `k`. -/
def slot (n k : ℕ) (u : Four) : FreeLevel n := (0, fun i => if i.val = k then u else 0)

/-- An affine line through the full jet with its physical-time tangent at its center. -/
def timeLine (y : OutputJet) (s : ℝ) : OutputJet := y + s • (1, fun i => y.2 (i + 1))

/-- An affine line varying one derivative of the four outputs at fixed physical time. -/
def verticalLine (k : ℕ) (u : Four) (y : OutputJet) (s : ℝ) : OutputJet :=
  y + s • (0, fun i => if i = k then u else 0)

/-- The total derivative of the full observable; on finite representatives it is exactly freeD. -/
def total (f : OutputJet → E) (y : OutputJet) : E := deriv (fun s => f (timeLine y s)) 0

/-- The variational column for an arbitrary amplitude in the chosen derivative layer. -/
def vert (k : ℕ) (u : Four) (f : OutputJet → E) (y : OutputJet) : E :=
  deriv (fun s => f (verticalLine k u y s)) 0

/-- Prefixes of an affine line differentiate to their prescribed constant vector. -/
theorem affine_deriv (a v : E) : HasDerivAt (fun s : ℝ => a + s • v) v 0 := by
  apply (hasDerivAt_const_add_iff a).2
  simpa only [id_eq, one_smul] using! (hasDerivAt_id (0 : ℝ)).smul_const v

/-- The physical line meets the tangent condition for prolongation of every inverse chart. -/
theorem timeLine_curve (y : OutputJet) : Prolongation.FreeCurveAt (timeLine y) y where
  center := by simp [timeLine]
  time := by simpa [timeLine] using affine_deriv y.1 (1 : ℝ)
  output k := affine_deriv (y.2 k) (y.2 (k+1))

/-- Continuity towards the full product jet lets every target cylinder be used as a germ. -/
theorem timeLine_tendsto (y : OutputJet) : Tendsto (timeLine y) (𝓝 0) (𝓝 y) := by
  have hc : Continuous (timeLine y) := by unfold timeLine; fun_prop
  simpa only [(timeLine_curve y).center] using hc.tendsto 0

/-- Vertical lines too remain in an arbitrary prescribed open cylinder near their center. -/
theorem verticalLine_tendsto (k : ℕ) (u : Four) (y : OutputJet) :
    Tendsto (verticalLine k u y) (𝓝 0) (𝓝 y) := by
  have hc : Continuous (verticalLine k u y) := by unfold verticalLine; fun_prop
  simpa [verticalLine] using hc.tendsto 0

/-- Physical-time derivatives respect equality on a whole output neighborhood. -/
theorem total_congr {y : OutputJet} {f g : OutputJet → E} (h : f =ᶠ[𝓝 y] g) :
    total f =ᶠ[𝓝 y] total g := h.eventuallyEq_nhds.mono fun z hz =>
  (hz.comp_tendsto (timeLine_tendsto z)).deriv_eq

/-- Independent vertical derivatives respect the same neighborhood equivalence. -/
theorem vert_congr {y : OutputJet} {f g : OutputJet → E} (h : f =ᶠ[𝓝 y] g) (k : ℕ) (u : Four) :
    vert k u f =ᶠ[𝓝 y] vert k u g := h.eventuallyEq_nhds.mono fun z hz =>
  (hz.comp_tendsto (verticalLine_tendsto k u z)).deriv_eq

/-- A neighborhood equality transports the same finite representative. -/
theorem Observable.congr {y : OutputJet} {f g : OutputJet → E}
    (hf : Observable y f) (he : g =ᶠ[𝓝 y] f) : Observable y g := by
  obtain ⟨n, p, hs, hp⟩ := hf; exact ⟨n, p, hs, he.trans hp⟩

/-- An observable remains observable at nearby output jets, with the same arity. -/
theorem Observable.near {y : OutputJet} {f : OutputJet → E} (hf : Observable y f) :
    ∀ᶠ z in 𝓝 y, Observable z f := by
  obtain ⟨n, p, hs, hp⟩ := hf
  filter_upwards [eventually_eventually_nhds.mpr hs, hp.eventuallyEq_nhds] with z h h'
  exact ⟨n, p, h, h'⟩

/-- Constant observations are finite smooth observables. -/
theorem observable_const (y : OutputJet) (a : E) : Observable y (fun _ => a) :=
  ⟨0, fun _ => a, .of_forall (fun _ => contDiffAt_const), .rfl⟩

/-- Composition with a globally smooth finite-dimensional map keeps finite arity. -/
theorem Observable.map {y : OutputJet} {f : OutputJet → E} (hf : Observable y f)
    (k : E → F) (hk : ContDiff ℝ ∞ k) : Observable y (fun z => k (f z)) := by
  obtain ⟨n, p, hs, he⟩ := hf
  exact ⟨n, k ∘ p, hs.mono fun _ h => hk.contDiffAt.comp _ h,
    he.mono fun _ h => congrArg k h⟩

/-- Pair observables of two possibly different finite arities. -/
theorem Observable.pair {y : OutputJet} {f : OutputJet → E} {g : OutputJet → F}
    (hf : Observable y f) (hg : Observable y g) : Observable y (fun z => (f z, g z)) := by
  obtain ⟨n, a, hs, ha⟩ := hf
  obtain ⟨m, b, ht, hb⟩ := hg
  let cut (j : ℕ) (h : j ≤ max n m) (z : FreeLevel (max n m)) : FreeLevel j :=
    (z.1, fun i => z.2 ⟨i.val, lt_of_lt_of_le i.isLt (Nat.succ_le_succ h)⟩)
  have hcut (j : ℕ) (h : j ≤ max n m) : ContDiff ℝ ∞ (cut j h) := by unfold cut; fun_prop
  refine ⟨max n m, fun z => (a (cut n (le_max_left _ _) z), b (cut m (le_max_right _ _) z)), ?_, ?_⟩
  · filter_upwards [hs, ht] with z hz hz'
    exact (hz.comp (f := cut n (le_max_left n m)) (freePrefix (max n m) z)
      (hcut _ (le_max_left n m)).contDiffAt).prodMk
      (hz'.comp (f := cut m (le_max_right n m)) (freePrefix (max n m) z)
        (hcut _ (le_max_right n m)).contDiffAt)
  · filter_upwards [ha, hb] with z hz hz'; exact Prod.ext hz hz'

/-- Regularity along the actual Cartan tangent is inherited from any finite representative. -/
theorem Observable.time_deriv {y : OutputJet} {f : OutputJet → E} (hf : Observable y f) :
    HasDerivAt (fun s => f (timeLine y s)) (total f y) 0 := by
  obtain ⟨n, g, hs, he⟩ := hf
  have h := ((timeLine_curve y).deriv n g (hs.self_of_nhds.differentiableAt (by simp))).congr_of_eventuallyEq
    ((timeLine_tendsto y).eventually he)
  exact h.differentiableAt.hasDerivAt

/-- The coefficient for a vertical variation is the finite Fréchet derivative on its slot. -/
theorem vert_rep (n k : ℕ) (u : Four) (g : FreeLevel n → E) (y : OutputJet)
    (hs : DifferentiableAt ℝ g (freePrefix n y)) :
    vert k u (fun z => g (freePrefix n z)) y = fderiv ℝ g (freePrefix n y) (slot n k u) := by
  have h : HasDerivAt (fun s => freePrefix n (verticalLine k u y s)) (slot n k u) 0 :=
    affine_deriv (freePrefix n y) (slot n k u)
  exact (hs.hasFDerivAt.comp_hasDerivAt_of_eq 0 h (by simp [verticalLine])).deriv

/-- Along a vertical free-output variation an observable has its actual derivative. -/
theorem Observable.vert_deriv {y : OutputJet} {f : OutputJet → E} (hf : Observable y f)
    (k : ℕ) (u : Four) : HasDerivAt (fun s => f (verticalLine k u y s)) (vert k u f y) 0 := by
  obtain ⟨n, g, hs, he⟩ := hf
  have h : HasDerivAt (fun s => freePrefix n (verticalLine k u y s)) (slot n k u) 0 :=
    affine_deriv (freePrefix n y) (slot n k u)
  have hd := ((hs.self_of_nhds.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 0 h
    (by simp [verticalLine])).congr_of_eventuallyEq ((verticalLine_tendsto k u y).eventually he)
  exact hd.differentiableAt.hasDerivAt

/-- Total differentiation raises the finite arity by one. -/
theorem Observable.total {y : OutputJet} {f : OutputJet → E} (hf : Observable y f) :
    Observable y (total f) := by
  obtain ⟨n, g, hs, he⟩ := hf
  refine ⟨n + 1, freeD n g, hs.mono fun z hz => Prolongation.smooth_freeIter n g z hz 1, ?_⟩
  exact (total_congr he).trans (hs.mono fun z hz =>
    ((timeLine_curve z).deriv n g (hz.differentiableAt (by simp))).deriv)

/-- Vertical coefficients retain the finite arity of the observable. -/
theorem Observable.vert {y : OutputJet} {f : OutputJet → E} (hf : Observable y f) (k : ℕ) (u : Four) :
    Observable y (vert k u f) := by
  obtain ⟨n, g, hs, he⟩ := hf
  exact ⟨n, fun a => fderiv ℝ g a (slot n k u), hs.mono fun z hz =>
    (hz.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const,
    (vert_congr he k u).trans (hs.mono fun z hz => vert_rep n k u g z (hz.differentiableAt (by simp)))⟩

end RigidBodyFlatness.M3.Necessary
