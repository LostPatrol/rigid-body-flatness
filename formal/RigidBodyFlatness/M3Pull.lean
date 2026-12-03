/- Pull back finite smooth observables by an actual jet substitution preserving the Cartan tangent. -/
module
public import RigidBodyFlatness.M3Observable
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace RigidBodyFlatness.M3
open Filter Set
open scoped ContDiff Topology Matrix.Norms.Elementwise

variable {J B K C : Type*} [TopologicalSpace J] [NormedAddCommGroup B] [NormedSpace ℝ B]
  [TopologicalSpace K] [NormedAddCommGroup C] [NormedSpace ℝ C]
  {G : Geometry J B} {H : Geometry K C} {j : J} {y : K} {φ : J → K}

/-- A locally finite smooth substitution tested on the actual Cartan probes of its domain. -/
structure ContactMap (G : Geometry J B) (H : Geometry K C) (j : J) (y : K) (φ : J → K) : Prop where
  center : φ j = y
  tends : Tendsto φ (𝓝 j) (𝓝 y)
  finite : ∀ n, ∃ (m : ℕ) (q : Level B m → Level C n),
    (∀ᶠ x in 𝓝 j, ContDiffAt ℝ ∞ q (G.pref m x)) ∧
    (fun x => q (G.pref m x)) =ᶠ[𝓝 j] fun x => H.pref n (φ x)
  tangent : ∀ n, ∀ᶠ x in 𝓝 j, HasDerivAt (fun s => H.pref n (φ (G.probe x s)))
    (H.field (H.base (φ x), H.input (φ x) 0), fun i => H.input (φ x) (i.val+1)) 0

namespace ContactMap
variable (c : ContactMap G H j y φ)

/-- A finite representative composed with the substitution has a common locally smooth prefix. -/
theorem mem_pull (a : H.observables y) :
    a.val.compTendsto φ c.tends ∈ G.observables j := by
  obtain ⟨n,f,hf,he⟩ := a.property
  obtain ⟨m,q,hq,hφ⟩ := c.finite n
  refine ⟨m,f ∘ q,?_,?_⟩
  · filter_upwards [c.tends.eventually hf,hq,hφ] with x hx hqx hφx
    exact (hφx ▸ hx).comp _ hqx
  · rw [← he]
    exact Germ.coe_eq.mpr (hφ.mono fun x hx => congrArg f hx)

/-- Pullback is an algebra map on genuine finite smooth germs. -/
def pull : H.observables y →ₐ[ℝ] G.observables j where
  toFun a := ⟨a.val.compTendsto φ c.tends,c.mem_pull a⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' a b := by
    apply Subtype.ext
    change (a.val+b.val).compTendsto φ c.tends = a.val.compTendsto φ c.tends + b.val.compTendsto φ c.tends
    exact Germ.inductionOn₂ a.val b.val fun _ _ => rfl
  map_mul' a b := by
    apply Subtype.ext
    change (a.val*b.val).compTendsto φ c.tends = a.val.compTendsto φ c.tends * b.val.compTendsto φ c.tends
    exact Germ.inductionOn₂ a.val b.val fun _ _ => rfl
  commutes' _ := rfl

/-- Point evaluation after substitution is evaluation at the image reference jet. -/
theorem eval_pull (a : H.observables y) : G.eval j (c.pull a) = H.eval y a := by
  obtain ⟨n,f,_,he⟩ := a.property
  change Germ.value (a.val.compTendsto φ c.tends) = Germ.value a.val
  rw [← he]
  exact congrArg (f ∘ H.pref n) c.center

/-- Pullback commutes with the physical time derivative on every finite smooth observable. -/
theorem pull_D (a : H.observables y) : c.pull (H.D y a) = G.D j (c.pull a) := by
  obtain ⟨n,f,hf,he⟩ := a.property
  apply Subtype.ext
  change (H.germD y a.val).compTendsto φ c.tends = G.germD j (a.val.compTendsto φ c.tends)
  rw [← he, H.germD_rep y f hf]
  apply Germ.coe_eq.mpr
  filter_upwards [c.tends.eventually hf, c.tangent n] with x hs ht
  exact ((hs.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 0 ht
    (congrArg (H.pref n ∘ φ) (G.center x).symm)).deriv.symm

end ContactMap
end RigidBodyFlatness.M3
