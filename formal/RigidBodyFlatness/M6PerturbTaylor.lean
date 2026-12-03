/- Finite-order agreement under smooth reconstruction and ordinary normalized Taylor series
for the two signed slope perturbations of round9 §6.2. -/
module
public import RigidBodyFlatness.M3RankAxis
public import RigidBodyFlatness.Perturbation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace RigidBodyFlatness.M6
open Filter PowerSeries
open scoped Topology ContDiff Matrix.Norms.Elementwise

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Equality of ordinary physical-time derivatives at zero, including the value and the top order. -/
def JetEq (N : ℕ) (f g : ℝ → E) : Prop := ∀ k ≤ N, iteratedDeriv k f 0 = iteratedDeriv k g 0

namespace JetEq
variable {n : ℕ} {f g : ℝ → E}

/-- Order zero gives equality of the center values. -/
theorem value (h : JetEq n f g) : f 0=g 0 := by simpa using h 0 (Nat.zero_le _)

/-- A germ equality implies agreement of any finite jet. -/
theorem of_near (h : f =ᶠ[𝓝 0] g) (n : ℕ) : JetEq n f g := fun k _ => (h.iteratedDeriv k).self_of_nhds

/-- Forgetting higher orders preserves agreement. -/
theorem lower {m : ℕ} (h : JetEq n f g) (hm : m≤n) : JetEq m f g := fun k hk => h k (hk.trans hm)

/-- One actual time derivative consumes one of the shared derivatives. -/
theorem dt (h : JetEq (n+1) f g) : JetEq n (deriv f) (deriv g) := by
  intro k hk; simpa only [←iteratedDeriv_succ'] using h (k+1) (by omega)

/-- Faà di Bruno's formula preserves all shared coefficients of finite-order smooth data. -/
theorem map (h : JetEq n f g) (F₀ : E → F) (ha : ContDiffAt ℝ ∞ F₀ (f 0))
    (hf : ContDiffAt ℝ ∞ f 0) (hg : ContDiffAt ℝ ∞ g 0) : JetEq n (F₀ ∘ f) (F₀ ∘ g) := by
  intro k hk
  rw [iteratedDeriv_vcomp_eq_sum_orderedFinpartition ha hf (by simp),
    iteratedDeriv_vcomp_eq_sum_orderedFinpartition (h.value ▸ ha) hg (by simp),h.value]
  exact Finset.sum_congr rfl fun c _ => congrArg _ (funext fun i => h _ ((c.partSize_le i).trans hk))

/-- A pair of smooth time signals agrees through every jointly available order. -/
theorem pair {u v : ℝ → F} (h : JetEq n f g) (h' : JetEq n u v)
    (hf : ContDiffAt ℝ ∞ f 0) (hg : ContDiffAt ℝ ∞ g 0)
    (hu : ContDiffAt ℝ ∞ u 0) (hv : ContDiffAt ℝ ∞ v 0) :
    JetEq n (fun t => (f t,u t)) (fun t => (g t,v t)) := by
  intro k hk
  have read {a : ℝ → E} {b : ℝ → F} (ha : ContDiffAt ℝ ∞ a 0) (hb : ContDiffAt ℝ ∞ b 0) :
      iteratedDeriv k (fun t => (a t,b t)) 0=(iteratedDeriv k a 0,iteratedDeriv k b 0) := by
    simp only [iteratedDeriv,iteratedFDeriv_prodMk ha hb (show (k:WithTop ℕ∞)≤∞ by simp)]
    rfl
  rw [read hf hu,read hg hv,h _ hk,h' _ hk]

end JetEq

/-- The ordinary Taylor expansion at zero; it is defined for smooth, possibly nonanalytic curves. -/
def timeTaylor (f : ℝ → ℝ) : M3.Series := PowerSeries.mk fun k => iteratedDeriv k f 0/k.factorial

/-- A smooth germ equality suffices to identify the entire ordinary Taylor series. -/
theorem timeTaylor_congr {f g : ℝ → ℝ} (h : f =ᶠ[𝓝 0] g) : timeTaylor f=timeTaylor g :=
  PowerSeries.ext fun k => by simp only [timeTaylor,coeff_mk,(h.iteratedDeriv k).self_of_nhds]

/-- Taylor substitution respects multiplication, including for nonanalytic smooth coefficients. -/
theorem timeTaylor_mul {f g : ℝ → ℝ} (hf : ContDiffAt ℝ ∞ f 0) (hg : ContDiffAt ℝ ∞ g 0) :
    timeTaylor (fun t => f t*g t) = timeTaylor f*timeTaylor g := by
  ext n
  simp only [timeTaylor,coeff_mk,iteratedDeriv_fun_mul (hf.of_le (by simp)) (hg.of_le (by simp)),
    Finset.sum_div,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Nat.cast_choose _ (by simpa using hi : i≤n)]
  field_simp

/-- Adding exactly one time monomial changes just the corresponding normalized Taylor coefficient. -/
theorem coeff_add_power {f : ℝ → ℝ} (hf : ContDiffAt ℝ ∞ f 0) (m : ℕ) (ε : ℝ) (k : ℕ) :
    coeff k (timeTaylor (fun t => f t+ε*t^m)) =
      Perturbation.addMonomial (fun l => coeff l (timeTaylor f)) m ε k := by
  rw [timeTaylor,coeff_mk,iteratedDeriv_fun_add (hf.of_le (by simp)) (by fun_prop)]
  simp only [iteratedDeriv_const_mul_field,iteratedDeriv_fun_pow_zero,Perturbation.addMonomial,timeTaylor,coeff_mk]
  split_ifs with h
  · subst k; field_simp
  · simp

end RigidBodyFlatness.M6
