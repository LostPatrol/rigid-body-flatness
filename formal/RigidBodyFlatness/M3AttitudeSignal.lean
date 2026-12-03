/- Finite-order vector signals and their actual derivatives along the physical-time probe. -/
module
public import RigidBodyFlatness.M3Spaces
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace RigidBodyFlatness.M3
open Filter
open scoped Topology ContDiff Matrix.Norms.Elementwise

variable {J B V U W : Type*} [TopologicalSpace J]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- A finite ambient representative smooth near every nearby jet. -/
structure Signal (G : Geometry J B) (j : J) (V : Type*)
    [NormedAddCommGroup V] [NormedSpace ℝ V] where
  /-- The single jet order used by every coordinate. -/
  level : ℕ
  /-- Smooth ambient function, totalized outside its domain. -/
  rep : Level B level → V
  /-- Local ambient smoothness everywhere on a neighborhood of the reference. -/
  smooth : ∀ᶠ x in 𝓝 j, ContDiffAt ℝ ∞ rep (G.pref level x)

namespace Signal
variable {G : Geometry J B} {j : J}

/-- Evaluation at an actual nearby jet. -/
def val (s : Signal G j V) (x : J) : V := s.rep (G.pref s.level x)

/-- Finite-order signals are continuous at the reference. -/
theorem continuousAt (s : Signal G j V) : ContinuousAt s.val j :=
  s.smooth.self_of_nhds.continuousAt.comp (G.continuous_pref s.level).continuousAt

/-- The germ represented by a scalar-valued finite signal. -/
def obs (s : Signal G j ℝ) : G.observables j := G.ofRep j s.rep s.smooth

/-- Rechoose a scalar representative without changing the given finite germ. -/
def ofObs (a : G.observables j) : Signal G j ℝ :=
  ⟨a.property.choose, a.property.choose_spec.choose, a.property.choose_spec.choose_spec.1⟩

/-- The scalar adapter preserves the actual finite germ. -/
theorem obs_ofObs (a : G.observables j) : (ofObs a).obs = a :=
  Subtype.ext a.property.choose_spec.choose_spec.2

/-- Choose one common smooth prefix for a finite tuple of scalar germs. -/
def ofTuple {ι : Type*} [Fintype ι] (a : ι → G.observables j) : Signal G j (ι → ℝ) :=
  let h := G.joint_rep j a
  ⟨h.choose, h.choose_spec.choose, h.choose_spec.choose_spec.1⟩

/-- Each component of the chosen tuple is exactly the supplied germ. -/
theorem ofTuple_germ {ι : Type*} [Fintype ι] (a : ι → G.observables j) (i : ι) :
    Germ.ofFun (fun x => (ofTuple a).val x i) = (a i).val :=
  (G.joint_rep j a).choose_spec.choose_spec.2 i

/-- Evaluating a tuple of observables gives their true reference values. -/
theorem ofTuple_center {ι : Type*} [Fintype ι] (a : ι → G.observables j) :
    (ofTuple a).val j = fun i => G.eval j (a i) :=
  funext fun i => congrArg Germ.value (ofTuple_germ a i)

/-- Smooth postcomposition on a neighborhood of the reference value. -/
def map (s : Signal G j V) (F : V → W)
    (hf : ∀ᶠ x in 𝓝 j, ContDiffAt ℝ ∞ F (s.val x)) : Signal G j W :=
  ⟨s.level,F ∘ s.rep, (s.smooth.and hf).mono fun x h => h.2.comp (G.pref _ x) h.1⟩

/-- Two signals on different prefixes can be paired after raising to a common order. -/
def prod (s : Signal G j V) (t : Signal G j W) : Signal G j (V × W) := by
  let k := max s.level t.level
  let cut (k' : ℕ) (h : k' ≤ k) : Level B k → Level B k' := fun z => (z.1,fun i => z.2 ⟨i.val,by omega⟩)
  have hc (k' : ℕ) (h : k' ≤ k) : ContDiff ℝ ∞ (cut k' h) := by unfold cut; fun_prop
  refine ⟨k, fun z => (s.rep (cut _ (le_max_left _ _) z),t.rep (cut _ (le_max_right _ _) z)), ?_⟩
  filter_upwards [s.smooth,t.smooth] with x hs ht
  exact (hs.comp (f:=cut _ (le_max_left _ _)) (G.pref k x) (hc _ (le_max_left _ _)).contDiffAt).prodMk
    (ht.comp (f:=cut _ (le_max_right _ _)) (G.pref k x) (hc _ (le_max_right _ _)).contDiffAt)

/-- A postcomposition evaluates on the same vector as its input signal. -/
@[simp] theorem map_val (s : Signal G j V) (F : V → W)
    (hf : ∀ᶠ x in 𝓝 j, ContDiffAt ℝ ∞ F (s.val x)) (x : J) :
    (s.map F hf).val x = F (s.val x) := rfl

/-- Dereferencing any scalar representative at the center returns the germ's evaluation. -/
theorem ofObs_center (a : G.observables j) : (ofObs a).val j = G.eval j a :=
  congrArg (G.eval j) (obs_ofObs a)

/-- Extract one scalar coordinate of a vector signal for the finite observable ring. -/
def coord {ι : Type*} [Fintype ι] (s : Signal G j (ι → ℝ)) (i : ι) : G.observables j :=
  (s.map (fun v => v i) (.of_forall fun _ => (contDiff_apply ℝ (fun _ : ι => ℝ) i).contDiffAt)).obs

/-- Observable equality records equality of any chosen nearby scalar signal representatives. -/
theorem eq_obs {s t : Signal G j ℝ} : s.obs = t.obs ↔ s.val =ᶠ[𝓝 j] t.val :=
  Subtype.ext_iff.trans Germ.coe_eq

/-- A product evaluates componentwise after its common-prefix choice. -/
@[simp] theorem prod_val (s : Signal G j V) (t : Signal G j W) (x : J) :
    (s.prod t).val x = (s.val x, t.val x) := rfl

/-- Total time differentiation of a vector signal increases its finite order by one. -/
def dt (s : Signal G j V) : Signal G j V := by
  let cut : Level B (s.level+1) → Level B s.level := fun z => (z.1,fun i => z.2 i.castSucc)
  let dir : Level B (s.level+1) → Level B s.level :=
    fun z => (G.field (z.1,z.2 0),fun i => z.2 i.succ)
  have hc : ContDiff ℝ ∞ cut := by unfold cut; fun_prop
  have hf : ContDiff ℝ ∞ (fun z : Level B (s.level+1) => G.field (z.1,z.2 0)) :=
    G.smooth_field.comp (by fun_prop)
  have hv : ContDiff ℝ ∞ dir := hf.prodMk (by fun_prop)
  refine ⟨s.level+1, fun z => fderiv ℝ s.rep (cut z) (dir z), ?_⟩
  filter_upwards [s.smooth] with x hx
  exact ((hx.fderiv_right (m:=∞) (by simp)).comp (f:=cut) _ hc.contDiffAt).clm_apply hv.contDiffAt

/-- The finite total derivative gives the actual derivative along each nearby probe. -/
theorem probe_deriv (s : Signal G j V) :
    ∀ᶠ x in 𝓝 j, HasDerivAt (fun t => s.val (G.probe x t)) (s.dt.val x) 0 := by
  filter_upwards [s.smooth] with x h
  have p := (G.base_deriv x).prodMk (hasDerivAt_pi.mpr fun i : Fin (s.level+1) => G.input_deriv x i.val)
  exact (h.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 0 p
    (congrArg (G.pref s.level) (G.center x).symm)

/-- Scalar finite total derivatives implement precisely the geometry's differential ring operation. -/
theorem dt_obs (s : Signal G j ℝ) : s.dt.obs = G.D j s.obs :=
  Subtype.ext (G.germD_rep j s.rep s.smooth).symm

/-- Equal vector signals on a neighborhood have equal total derivatives there. -/
theorem dt_congr {s t : Signal G j V} (e : s.val =ᶠ[𝓝 j] t.val) : s.dt.val =ᶠ[𝓝 j] t.dt.val := by
  filter_upwards [e.eventuallyEq_nhds,s.probe_deriv,t.probe_deriv] with x h ds dt'
  exact (ds.congr_of_eventuallyEq (h.comp_tendsto (G.tends x)).symm).unique dt'

end Signal
end RigidBodyFlatness.M3
