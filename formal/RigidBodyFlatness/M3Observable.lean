/- Finite smooth local observables and the Cartan derivation on a physical or free jet space. -/
module
public import RigidBodyFlatness.Prolongation
public import Mathlib.Topology.Germ
public import Mathlib.RingTheory.Derivation.Basic
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace RigidBodyFlatness.M3
open Filter Set
open scoped Topology ContDiff Matrix.Norms.Elementwise

/-- A finite prefix with base variables and four unconstrained input-derivative coordinates. -/
abbrev Level (B : Type*) (n : ℕ) := B × (Fin (n+1) → Four)

/-- A jet space together with actual curves testing its time tangent inside the physical space. -/
structure Geometry (J B : Type*) [TopologicalSpace J] [NormedAddCommGroup B] [NormedSpace ℝ B] where
  base : J → B
  input : J → ℕ → Four
  base_cont : Continuous base
  input_cont : ∀ k, Continuous (fun x => input x k)
  field : B × Four → B
  smooth_field : ContDiff ℝ ∞ field
  probe : J → ℝ → J
  center : ∀ x, probe x 0 = x
  tends : ∀ x, Tendsto (probe x) (𝓝 0) (𝓝 x)
  base_deriv : ∀ x, HasDerivAt (fun t => base (probe x t)) (field (base x, input x 0)) 0
  input_deriv : ∀ x k, HasDerivAt (fun t => input (probe x t) k) (input x (k+1)) 0

namespace Geometry
variable {J B : Type*} [TopologicalSpace J] [NormedAddCommGroup B] [NormedSpace ℝ B]
variable (G : Geometry J B) (j : J)

/-- Project an abstract jet to its actual base and input prefix. -/
def pref (n : ℕ) (x : J) : Level B n := (G.base x, fun i => G.input x i.val)

/-- Continuous finite prefixes generate the open tests used below. -/
theorem continuous_pref (n : ℕ) : Continuous (G.pref n) :=
  G.base_cont.prodMk (continuous_pi fun i => G.input_cont i.val)

/-- Total time derivative of a representative including the free next input. -/
def total {n : ℕ} (f : Level B n → ℝ) (q : Level B (n+1)) : ℝ :=
  fderiv ℝ f (q.1, fun i => q.2 i.castSucc) (G.field (q.1, q.2 0), fun i => q.2 i.succ)

/-- Prefix total differentiation agrees with differentiation along the physical probe. -/
theorem probe_hasDeriv {n : ℕ} {f : Level B n → ℝ} {x : J}
    (hf : DifferentiableAt ℝ f (G.pref n x)) :
    HasDerivAt (fun t => f (G.pref n (G.probe x t))) (G.total f (G.pref (n+1) x)) 0 := by
  have h := (G.base_deriv x).prodMk (hasDerivAt_pi.mpr fun i : Fin (n+1) => G.input_deriv x i.val)
  exact hf.hasFDerivAt.comp_hasDerivAt_of_eq 0 h (congrArg (G.pref n) (G.center x).symm)

/-- Cartan differentiation increases the finite order by one and preserves local smoothness. -/
theorem smooth_total {n : ℕ} {f : Level B n → ℝ} {x : J} (hf : ContDiffAt ℝ ∞ f (G.pref n x)) :
    ContDiffAt ℝ ∞ (G.total f) (G.pref (n+1) x) := by
  let cut : Level B (n+1) → Level B n := fun q => (q.1, fun i => q.2 i.castSucc)
  have hcut : ContDiff ℝ ∞ cut := by unfold cut; fun_prop
  have hfield : ContDiff ℝ ∞ (fun q : Level B (n+1) => G.field (q.1, q.2 0)) :=
    G.smooth_field.comp (by fun_prop)
  exact ((hf.fderiv_right (m := ∞) (by simp)).comp (f := cut) _ hcut.contDiffAt).clm_apply
    (hfield.contDiffAt.prodMk (by fun_prop))

/-- Germ of the real-valued function represented by a given finite prefix function. -/
def represented {n : ℕ} (f : Level B n → ℝ) : Germ (𝓝 j) ℝ := Germ.ofFun (f ∘ G.pref n)

/-- Smoothness at all nearby physical jets, with a single representative of the indicated order. -/
def HasLevel (g : Germ (𝓝 j) ℝ) (n : ℕ) : Prop :=
  ∃ f : Level B n → ℝ, (∀ᶠ x in 𝓝 j, ContDiffAt ℝ ∞ f (G.pref n x)) ∧ G.represented j f = g

/-- Smooth finite germs can be expressed at any larger common prefix. -/
theorem HasLevel.raise {x : Germ (𝓝 j) ℝ} {m n : ℕ} (h : G.HasLevel j x m) (hle : m ≤ n) :
    G.HasLevel j x n := by
  obtain ⟨f, hf, rfl⟩ := h
  let cut : Level B n → Level B m := fun z => (z.1, fun i => z.2 ⟨i, by omega⟩)
  have hc : ContDiff ℝ ∞ cut := by unfold cut; fun_prop
  exact ⟨f ∘ cut, hf.mono fun x hx => hx.comp (f := cut) (G.pref n x) hc.contDiffAt, rfl⟩

/-- The constant germ is smooth at order zero. -/
theorem hasLevel_const (a : ℝ) : G.HasLevel j (Germ.const a) 0 :=
  ⟨fun _ => a, .of_forall fun _ => contDiffAt_const, rfl⟩

/-- Pairwise composition with a smooth scalar operation uses a common finite prefix. -/
theorem closed_binary (a b : Germ (𝓝 j) ℝ) (ha : ∃ n, G.HasLevel j a n)
    (hb : ∃ n, G.HasLevel j b n) (op : ℝ × ℝ → ℝ) (hs : ContDiff ℝ ∞ op) :
    ∃ n, G.HasLevel j (Germ.map₂ (fun x y => op (x,y)) a b) n := by
  obtain ⟨n, hn⟩ := ha
  obtain ⟨m, hm⟩ := hb
  obtain ⟨f, hf, rfl⟩ := HasLevel.raise G j hn (Nat.le_max_left n m)
  obtain ⟨g, hg, rfl⟩ := HasLevel.raise G j hm (Nat.le_max_right n m)
  refine ⟨_, (fun z => op (f z, g z)), ?_, rfl⟩
  filter_upwards [hf, hg] with x hx hy
  exact hs.contDiffAt.comp _ (hx.prodMk hy)

/-- The ring of smooth local observables of finite differential order. -/
def observables : Subring (Germ (𝓝 j) ℝ) where
  carrier := {a | ∃ n, G.HasLevel j a n}
  zero_mem' := ⟨0, G.hasLevel_const j 0⟩
  one_mem' := ⟨0, G.hasLevel_const j 1⟩
  add_mem' := fun ha hb => G.closed_binary j _ _ ha hb (fun z => z.1 + z.2) (by fun_prop)
  mul_mem' := fun ha hb => G.closed_binary j _ _ ha hb (fun z => z.1 * z.2) (by fun_prop)
  neg_mem' := by
    rintro _ ⟨n, f, hf, rfl⟩
    exact ⟨n, fun z => -f z, hf.mono fun _ hx => hx.neg, rfl⟩

/-- Scalar algebra structure is given by constant real-valued observables. -/
instance observableAlgebra : Algebra ℝ (G.observables j) :=
  (((Germ.coeRingHom (𝓝 j)).comp (Pi.constRingHom J ℝ)).codRestrict (G.observables j)
    (by
      intro a
      change ∃ n, G.HasLevel j (Germ.const a) n
      exact ⟨0, G.hasLevel_const j a⟩)).toAlgebra

/-- Evaluate at the reference point; local equalities have the same reference value. -/
def eval : (G.observables j) →+* ℝ :=
  Germ.valueRingHom.comp (G.observables j).subtype

/-- Derivative along the probe is independent of the representative of a local germ. -/
def germD (g : Germ (𝓝 j) ℝ) : Germ (𝓝 j) ℝ :=
  g.liftOn (fun f => Germ.ofFun (fun x => deriv (f ∘ G.probe x) 0)) (by
    intro f g h
    apply Germ.coe_eq.mpr
    filter_upwards [h.eventuallyEq_nhds] with x hx
    exact (hx.comp_tendsto (G.tends x)).deriv_eq)

/-- Prefix differentiation computes the abstract derivative on every finite smooth representative. -/
theorem germD_rep {n : ℕ} (f : Level B n → ℝ)
    (hs : ∀ᶠ x in 𝓝 j, ContDiffAt ℝ ∞ f (G.pref n x)) :
    G.germD j (G.represented j f) = G.represented j (G.total f) := by
  apply Germ.coe_eq.mpr
  filter_upwards [hs] with x hx
  exact (G.probe_hasDeriv (hx.differentiableAt (by simp))).deriv

/-- The time derivative belongs to the same ring of finite smooth germs. -/
def observableD (a : G.observables j) : G.observables j :=
  ⟨G.germD j a.val, by
    obtain ⟨n, f, hf, he⟩ := a.property
    exact ⟨n+1, G.total f, hf.mono fun _ hx => G.smooth_total hx, he ▸ (G.germD_rep j f hf).symm⟩⟩

/-- Promote a specified smooth finite representative to the observable ring. -/
def ofRep {n : ℕ} (f : Level B n → ℝ)
    (hf : ∀ᶠ x in 𝓝 j, ContDiffAt ℝ ∞ f (G.pref n x)) : G.observables j :=
  ⟨G.represented j f, n, f, hf, rfl⟩

/-- Constant observables are represented at order zero. -/
theorem algebraMap_val (a : ℝ) :
    (algebraMap ℝ (G.observables j) a).val = Germ.const a := rfl

/-- A smooth germ with nonzero reference value has a smooth reciprocal on a neighborhood. -/
theorem unit_of_eval {a : G.observables j} (ha : G.eval j a ≠ 0) : IsUnit a := by
  obtain ⟨n, f, hf, he⟩ := a.property
  have hn : f (G.pref n j) ≠ 0 := by
    change Germ.value a.val ≠ 0 at ha
    rwa [← he] at ha
  have hnear : ∀ᶠ x in 𝓝 j, f (G.pref n x) ≠ 0 :=
    (hf.self_of_nhds.continuousAt.comp (G.continuous_pref n).continuousAt).eventually_ne hn
  let b := G.ofRep j (fun z => (f z)⁻¹) ((hf.and hnear).mono fun _ h => h.1.inv h.2)
  apply isUnit_iff_exists_inv.mpr
  refine ⟨b, Subtype.ext ?_⟩
  change a.val * b.val = 1
  rw [← he]
  exact Germ.coe_eq.mpr (hnear.mono fun x hx => mul_inv_cancel₀ hx)

/-- Cartan differentiation is additive even when representatives have different finite levels. -/
theorem observableD_add (a b : G.observables j) :
    G.observableD j (a+b) = G.observableD j a + G.observableD j b := by
  obtain ⟨n,f,hf,he⟩ := a.property
  obtain ⟨m,g,hg,he'⟩ := b.property
  apply Subtype.ext
  change G.germD j (a.val+b.val) = G.germD j a.val + G.germD j b.val
  rw [← he, ← he']
  apply Germ.coe_eq.mpr
  filter_upwards [hf,hg] with x hx hy
  have df := G.probe_hasDeriv (hx.differentiableAt (by simp))
  have dg := G.probe_hasDeriv (hy.differentiableAt (by simp))
  exact (df.add dg).deriv.trans (congrArg₂ (·+·) df.deriv dg.deriv).symm

/-- The product rule is the actual derivative rule on each Cartan probe. -/
theorem observableD_mul (a b : G.observables j) :
    G.observableD j (a*b) = a * G.observableD j b + b * G.observableD j a := by
  obtain ⟨n,f,hf,he⟩ := a.property
  obtain ⟨m,g,hg,he'⟩ := b.property
  apply Subtype.ext
  change G.germD j (a.val*b.val) = a.val * G.germD j b.val + b.val * G.germD j a.val
  rw [← he, ← he']
  apply Germ.coe_eq.mpr
  filter_upwards [hf,hg] with x hx hy
  have df := G.probe_hasDeriv (hx.differentiableAt (by simp))
  have dg := G.probe_hasDeriv (hy.differentiableAt (by simp))
  change deriv (fun t => f (G.pref n (G.probe x t)) * g (G.pref m (G.probe x t))) 0 =
    f (G.pref n x) * deriv (fun t => g (G.pref m (G.probe x t))) 0 +
    g (G.pref m x) * deriv (fun t => f (G.pref n (G.probe x t))) 0
  rw [(df.fun_mul dg).deriv, df.deriv, dg.deriv, G.center]
  ring

/-- Constant real functions have zero Cartan derivative. -/
theorem observableD_const (a : ℝ) : G.observableD j (algebraMap ℝ _ a) = 0 := by
  apply Subtype.ext
  exact Germ.coe_eq.mpr (.of_forall fun _ => deriv_const _ _)

/-- Physical time acts on the finite smooth germs as a derivation over the real constants. -/
def D : Derivation ℝ (G.observables j) (G.observables j) where
  toFun := G.observableD j
  map_add' := G.observableD_add j
  map_smul' c a := by
    simp only [Algebra.smul_def, RingHom.id_apply, G.observableD_mul, G.observableD_const,
      mul_zero, add_zero]
  map_one_eq_zero' := by simpa using G.observableD_const j 1
  leibniz' := G.observableD_mul j

/-- A finite family of observables admits one common order and a jointly smooth representative. -/
theorem joint_rep {ι : Type*} [Fintype ι] (a : ι → G.observables j) :
    ∃ (n : ℕ) (f : Level B n → ι → ℝ),
      (∀ᶠ x in 𝓝 j, ContDiffAt ℝ ∞ f (G.pref n x)) ∧
      ∀ i, G.represented j (fun z => f z i) = (a i).val := by
  classical
  choose m hm using fun i => (a i).property
  let n := Finset.univ.sup m
  choose f hf he using fun i => HasLevel.raise G j (hm i) (Finset.le_sup (Finset.mem_univ i) : m i ≤ n)
  refine ⟨n, fun z i => f i z, ?_, he⟩
  exact (eventually_all.mpr hf).mono fun x hx => contDiffAt_pi.mpr hx

end Geometry
end RigidBodyFlatness.M3
