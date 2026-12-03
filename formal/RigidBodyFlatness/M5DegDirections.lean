/- Exact signed choices for the affine and constant-direction solutions of the degenerate action. -/
module
public import RigidBodyFlatness.M5DegPolynomials
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace RigidBodyFlatness.M5.Degenerate
open Filter
open scoped Topology

/-- Positive actions can be rescaled to any prescribed positive multiplier. -/
theorem rescale_positive {c μ : ℝ} (hc : 0<c) (hm : 0<μ) : ∃ x : ℝ, x≠0 ∧ x^2*c=μ := by
  refine ⟨Real.sqrt (μ/c),ne_of_gt (Real.sqrt_pos.2 (div_pos hm hc)),?_⟩
  rw [Real.sq_sqrt (div_nonneg hm.le hc.le),div_mul_cancel₀ _ hc.ne']

/-- Oppositely signed constant and quadratic terms give a simple real root. -/
private theorem quadratic_root {a b c : ℝ} (hac : a*c < 0) :
    ∃ s : ℝ, a*s^2+b*s+c=0 ∧ 2*a*s+b ≠ 0 := by
  have ha : a ≠ 0 := left_ne_zero_of_mul (ne_of_lt hac)
  have hd : 0 < discrim a b c := by dsimp [discrim]; nlinarith [sq_nonneg b]
  obtain ⟨s,hs⟩ := exists_quadratic_eq_zero ha ⟨Real.sqrt (discrim a b c),
    (Real.mul_self_sqrt hd.le).symm⟩
  refine ⟨s,by simpa [pow_two] using hs,?_⟩
  intro e
  have : (2*a*s+b)^2 = discrim a b c := by unfold discrim; linear_combination 4*a*hs
  rw [e,zero_pow (by decide : 2 ≠ 0)] at this
  linarith

/-- A nonconstant traceless symmetric angular coefficient always has a simple zero in the
slope chart `(1,s)`, which by choice of axes avoids both zeros of the thrust-coupling projection. -/
theorem symmetric_root {b a : ℝ} (h : b ≠ 0 ∨ a ≠ 0) :
    ∃ s : ℝ, b*(1-s^2)+a*s=0 ∧ a-2*b*s ≠ 0 := by
  by_cases hb : b=0
  · obtain ha := h.resolve_left (not_not.mpr hb)
    exact ⟨0,by simp [hb],by simpa using ha⟩
  · obtain ⟨s,hs,hd⟩ := quadratic_root (a := -b) (b := a) (c := b)
      (by nlinarith [sq_pos_of_ne_zero hb])
    exact ⟨s,by linarith,by convert hd using 1; ring⟩

/-- At a simple zero of the angular denominator an affine slope always yields a positive
multiplier. The derivative test at a local maximum handles both sides of the zero. -/
theorem simple_pole_positive {H T S : ℝ → ℝ} {c s d : ℝ} (hc : c ≠ 0) (hs : S s=0)
    (hd : d≠0) (hS : HasDerivAt S d s) (hH : DifferentiableAt ℝ H s)
    (hT : DifferentiableAt ℝ T s) : ∃ z h : ℝ, h*S z=T z ∧ 0<H z+c*h := by
  by_contra! bad
  let K (z : ℝ) := H z * S z^2+c*T z*S z
  have neg (z : ℝ) : K z ≤ 0 := by
    by_cases hz : S z=0
    · simp [K,hz]
    · have b := bad z (T z/S z) (div_mul_cancel₀ _ hz)
      have he : K z=(H z+c*(T z/S z))*S z^2 := by dsimp [K]; field_simp
      rw [he]; exact mul_nonpos_of_nonpos_of_nonneg b (sq_nonneg _)
  have M : IsLocalMax K s := Filter.Eventually.of_forall fun z => by simpa [K,hs] using neg z
  have der : deriv K s = c*T s*d := by
    have e := (hH.hasDerivAt.mul (hS.pow 2)).add ((hT.hasDerivAt.const_mul c).mul hS)
    have he : H * S^2 + (fun z => c*T z) * S = K := by funext z; simp [K]
    rw [he] at e
    simpa [hs] using e.deriv
  rw [M.deriv_eq_zero] at der
  have hz : T s = 0 := (mul_eq_zero.mp ((mul_eq_zero.mp der.symm).resolve_right hd)).resolve_left hc
  have e := bad s ((1-H s)/c) (by simp [hs,hz])
  have he : H s + c*((1-H s)/c)=1 := by field_simp; ring
  linarith

/-- Angular numerator in the chart `n=(1,s)`, obtained by differentiating `D(n)ℓ(n)^2`
in the quarter-turn direction. -/
def cubicRate (d e l m s : ℝ) : ℝ :=
  (l+m*s)*(2*(d+e*s)*(m-l*s)+(l+m*s)*(e-d*s))

/-- Even for a scalar transverse symmetric block the cubic has a stationary direction with
nonzero first coordinate, hence also with nonzero projection along an aligned nonzero `c`. -/
theorem cubic_stationary (d e l m : ℝ) : ∃ s, cubicRate d e l m s=0 := by
  by_cases hm : m=0
  · subst m
    by_cases he : e=0
    · exact ⟨0,by simp [cubicRate,he]⟩
    · obtain ⟨s,hs,_⟩ := quadratic_root (a := -2*e) (b := -3*d) (c := e)
        (by nlinarith [sq_pos_of_ne_zero he])
      exact ⟨s,by unfold cubicRate; linear_combination l^2*hs⟩
  · exact ⟨-l/m,by unfold cubicRate; field_simp; ring⟩

/-- For every nonzero transverse coupling `c`, the two affine-adjoint equations admit a
positive multiplier. The case of either zero coordinate of `ℓ` is included. -/
theorem affine_directions {c : ℝ} (hc : c≠0) (a b d e l m : ℝ) (H : ℝ → ℝ)
    (hH : Differentiable ℝ H) : ∃ s h : ℝ,
      h*(b*(1-s^2)+a*s)=cubicRate d e l m s ∧ 0 < H s+c*h := by
  by_cases hab : b=0 ∧ a=0
  · obtain ⟨s,hs⟩ := cubic_stationary d e l m
    refine ⟨s,(1-H s)/c,by simp [hab.1,hab.2,hs],?_⟩
    have he : H s+c*((1-H s)/c)=1 := by field_simp; ring
    rw [he]; norm_num
  · obtain ⟨s,hs,hd⟩ := symmetric_root (not_and_or.mp hab)
    apply simple_pole_positive (S := fun z => b*(1-z^2)+a*z) hc hs hd _ (hH s)
      (show DifferentiableAt ℝ (cubicRate d e l m) s by unfold cubicRate; fun_prop)
    convert ((((hasDerivAt_const s (1:ℝ)).sub ((hasDerivAt_id s).pow 2)).const_mul b).add
      ((hasDerivAt_id s).const_mul a)) using 1
    · funext z; simp
    · simp; ring

/-- The final zero-column case has an explicit pair of circle coordinates with the required
square ratio and either prescribed sign of the mixed velocity coefficient. -/
theorem last_direction {k : ℝ} (hk : k ≠ 0) : ∃ x y : ℝ,
    x^2+y^2=1 ∧ x^2=2*y^2 ∧ 0 < k*x*y := by
  let x := Real.sqrt (2/3)
  let y := Real.sqrt (1/3)
  have hx : 0 < x := Real.sqrt_pos.2 (by norm_num)
  have hy : 0 < y := Real.sqrt_pos.2 (by norm_num)
  have x2 : x^2 = 2/3 := Real.sq_sqrt (by norm_num)
  have y2 : y^2 = 1/3 := Real.sq_sqrt (by norm_num)
  rcases lt_or_gt_of_ne hk with h|h
  · exact ⟨x,-y,by nlinarith,by nlinarith,mul_pos_of_neg_of_neg (mul_neg_of_neg_of_pos h hx) (neg_lt_zero.mpr hy)⟩
  · exact ⟨x,y,by nlinarith,by nlinarith,mul_pos (mul_pos h hx) hy⟩

end RigidBodyFlatness.M5.Degenerate
