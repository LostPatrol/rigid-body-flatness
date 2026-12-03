/- Vertical variational coefficients, Cartan commutation, and the weighted descent of §3.1. -/
module

public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Data.Nat.Choose.Basic

@[expose] public section
noncomputable section

open Filter
open scoped Topology ContDiff

namespace RigidBodyFlatness.WeightedObstruction

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A coefficient of a variation is the derivative in one constant jet direction. -/
def vertical (a : E) (f : E → F) (x : E) : F := fderiv ℝ f x a

/-- Physical-time differentiation along a Cartan field on finite-prefix coordinates. -/
def along (X : E → E) (f : E → F) (x : E) : F := fderiv ℝ f x (X x)

/-- Differentiating a Cartan derivative shifts one vertical index down. The second
derivatives cancel by symmetry; for the jet Cartan field `X' a` is the preceding slot. -/
theorem vertical_commute {X : E → E} {X' : E →L[ℝ] E} {f : E → F} {x : E}
    (hX : HasFDerivAt X X' x) (hf : ContDiffAt ℝ ∞ f x) (a : E) :
    vertical a (along X f) x = vertical (X' a) f x + along X (vertical a f) x := by
  have hs : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by simp)).differentiableAt (by simp)
  have comm := (hf.isSymmSndFDerivAt (by simp)).eq a (X x)
  change fderiv ℝ (fun z => fderiv ℝ f z (X z)) x a = fderiv ℝ f x (X' a) +
    fderiv ℝ (fun z => fderiv ℝ f z a) x (X x)
  rw [(hs.hasFDerivAt.clm_apply hX).fderiv,
    (hs.hasFDerivAt.clm_apply (hasFDerivAt_const a x)).fderiv]
  simp [comm]

/-- The shift survives differentiation of an equality on an open germ. -/
theorem coefficient_eq {X : E → E} {X' : E →L[ℝ] E} {f g : E → F} {x a b : E}
    (hX : HasFDerivAt X X' x) (hf : ContDiffAt ℝ ∞ f x) (hab : X' a = b)
    (dyn : along X f =ᶠ[𝓝 x] g) :
    vertical b f x + along X (vertical a f) x = vertical a g x := by
  rw [← hab, ← vertical_commute hX hf]
  exact congrArg (fun L : E →L[ℝ] F => L a) dyn.fderiv_eq

/-- Differentiating any locally vanishing coefficient gives zero along the reference. -/
theorem along_zero_of_germ (X : E → E) {f : E → F} {x : E}
    (hf : f =ᶠ[𝓝 x] fun _ => 0) : along X f x = 0 := by
  simp [along, hf.fderiv_eq]

/-- On an open germ, vanishing of one coefficient makes the preceding coefficient
equal to the vertical derivative of the right side of the dynamics. -/
theorem drop_coefficient {X : E → E} {X' : E →L[ℝ] E} {f g : E → F} {x a b : E}
    (hX : ∀ z, HasFDerivAt X X' z) (hf : ∀ᶠ z in 𝓝 x, ContDiffAt ℝ ∞ f z)
    (hab : X' a = b) (dyn : along X f =ᶠ[𝓝 x] g)
    (hz : vertical a f =ᶠ[𝓝 x] fun _ => 0) :
    vertical b f =ᶠ[𝓝 x] vertical a g := by
  filter_upwards [hf, dyn.eventuallyEq_nhds, hz.eventuallyEq_nhds] with z hs he h0
  simpa only [along_zero_of_germ X h0, add_zero] using coefficient_eq (hX z) hs hab he

/-- Leibniz rule on derivative-value jets, with the ordinary binomial multiplicities. -/
def weightedProduct (h : ℕ → ℝ) (m : ℕ → F) (k : ℕ) : F :=
  ∑ a ∈ Finset.range (k + 1), ((k.choose a : ℝ) * h a) • m (k - a)

/-- In `D P = Σ hᵢ Mᵢ`, a finite descending comparison kills every coefficient
of `P` at the center when each channel's order is at most its weight's vanishing order.
Here `p j k` is the k-th derivative of the j-th coefficient; the coefficient identities
are inputs for this operator lemma and must be derived from dynamics in an application. -/
theorem weighted_descent {ι : Type*} [Fintype ι] (ord : ι → ℕ)
    (h : ι → ℕ → ℝ) (m : ι → ℕ → ℕ → F) (p : ℕ → ℕ → F) (bound : ℕ)
    (hweight : ∀ i k, k < ord i → h i k = 0)
    (horder : ∀ i l, ord i < l → ∀ k, m i l k = 0)
    (hbound : ∀ j, bound ≤ j → ∀ k, p j k = 0)
    (hcoeff : ∀ j k, p j k + p (j + 1) (k + 1) =
      ∑ i, weightedProduct (h i) (m i (j + 1)) k) :
    ∀ j, p j 0 = 0 := by
  have vanish (j k : ℕ) (hk : k ≤ j) : p j k + p (j + 1) (k + 1) = 0 := by
    rw [hcoeff]
    refine Finset.sum_eq_zero fun i _ => ?_
    unfold weightedProduct
    refine Finset.sum_eq_zero fun a ha => ?_
    by_cases ho : ord i < j + 1
    · simp [horder i _ ho]
    · have ha' := Finset.mem_range.mp ha
      simp [hweight i a (by omega)]
  have down (d : ℕ) : ∀ j k, bound ≤ j + d → k ≤ j → p j k = 0 := by
    induction d with
    | zero => intro j k hj _; exact hbound j (by omega) k
    | succ d ih =>
      intro j k hj hk
      have hn := ih (j + 1) (k + 1) (by omega) (by omega)
      simpa only [hn, add_zero] using vanish j k hk
  exact fun j => down bound j 0 (by omega) (Nat.zero_le j)

end RigidBodyFlatness.WeightedObstruction
