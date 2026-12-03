/- Pullbacks of chosen finite vector representatives, including naturality of their true time derivatives. -/
module
public import RigidBodyFlatness.M3AttitudeSignal
public import RigidBodyFlatness.M3MapPull
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace RigidBodyFlatness.M3.ContactMap
open Filter Set
open scoped Topology ContDiff Matrix.Norms.Elementwise

variable {J B K C V W : Type*} [TopologicalSpace J] [NormedAddCommGroup B] [NormedSpace ℝ B]
  [TopologicalSpace K] [NormedAddCommGroup C] [NormedSpace ℝ C]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
  {G : Geometry J B} {H : Geometry K C} {j : J} {y : K} {φ : J → K}

/-- Two chosen vector representatives agree as germs under the actual substitution. -/
def SignalRel (_c : ContactMap G H j y φ) (t : Signal H y V) (s : Signal G j V) : Prop :=
  (fun x => t.val (φ x)) =ᶠ[𝓝 j] s.val

namespace SignalRel
variable {c : ContactMap G H j y φ} {t : Signal H y V} {s : Signal G j V}

/-- The values of related signals agree at the two reference points. -/
theorem center (h : c.SignalRel t s) : t.val y = s.val j := c.center ▸ h.self_of_nhds

/-- Any common smooth postcomposition respects this comparison. -/
theorem map (h : c.SignalRel t s) (f : V → W)
    (ht : ∀ᶠ z in 𝓝 y, ContDiffAt ℝ ∞ f (t.val z)) (hs : ∀ᶠ z in 𝓝 j, ContDiffAt ℝ ∞ f (s.val z)) :
    c.SignalRel (t.map f ht) (s.map f hs) := h.mono fun _ hx => congrArg f hx

/-- Pair signals whose representatives may have different orders on the two sides. -/
theorem prod (h : c.SignalRel t s) {t' : Signal H y W} {s' : Signal G j W} (h' : c.SignalRel t' s') :
    c.SignalRel (t.prod t') (s.prod s') := (h.and h').mono fun _ h => Prod.ext h.1 h.2

/-- A differential substitution also compares the actual time derivatives of vector signals. -/
theorem dt (h : c.SignalRel t s) : c.SignalRel t.dt s.dt := by
  filter_upwards [h.eventuallyEq_nhds,c.tangent t.level,c.tends.eventually t.smooth,s.probe_deriv]
    with x hx hc ht hs
  have a := (ht.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 0 hc
    (congrArg (H.pref t.level ∘ φ) (G.center x).symm)
  exact (a.congr_of_eventuallyEq (hx.comp_tendsto (G.tends x)).symm).unique hs

/-- For a scalar signal, the comparison is precisely equality in the finite observable ring. -/
theorem obs_iff {u : Signal H y ℝ} {v : Signal G j ℝ} :
    c.SignalRel u v ↔ c.pull u.obs = v.obs := by
  constructor
  · intro h
    exact Subtype.ext (Germ.coe_eq.mpr h)
  · intro h
    exact Germ.coe_eq.mp (congrArg Subtype.val h)

/-- Comparison of scalar observables with representatives chosen on the two sides. -/
theorem ofObs {u : H.observables y} {v : G.observables j} (h : c.pull u = v) :
    c.SignalRel (Signal.ofObs u) (Signal.ofObs v) := by
  apply obs_iff.mpr
  simpa only [Signal.obs_ofObs] using h

/-- Componentwise pullback is equivalent to comparison of the two chosen finite vector tuples. -/
theorem ofTuple {ι : Type*} [Fintype ι] {a : ι → H.observables y} {b : ι → G.observables j}
    (h : ∀ i, c.pull (a i) = b i) : c.SignalRel (Signal.ofTuple a) (Signal.ofTuple b) := by
  have hh (i : ι) : (fun x => (Signal.ofTuple a).val (φ x) i) =ᶠ[𝓝 j]
      fun x => (Signal.ofTuple b).val x i := by
    apply Germ.coe_eq.mp
    exact (congrArg (fun g : Germ (𝓝 y) ℝ => g.compTendsto φ c.tends) (Signal.ofTuple_germ a i)).trans
      ((congrArg Subtype.val (h i)).trans (Signal.ofTuple_germ b i).symm)
  exact (eventually_all.mpr hh).mono fun x hx => funext hx

/-- Pullback of every scalar coordinate follows from a vector representative comparison. -/
theorem coord {ι : Type*} [Fintype ι] {a : Signal H y (ι → ℝ)} {b : Signal G j (ι → ℝ)}
    (h : c.SignalRel a b) (i : ι) : c.pull (a.coord i) = b.coord i :=
  Subtype.ext (Germ.coe_eq.mpr (h.mono fun _ hx => congrFun hx i))

end SignalRel
end RigidBodyFlatness.M3.ContactMap
