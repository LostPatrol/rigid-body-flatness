/- Matrix kinematics and signed acceleration coordinates for the order-four reconstruction. -/
module
public import RigidBodyFlatness.M2Allocation
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic

@[expose] public section
noncomputable section

open Filter Matrix
open scoped Topology ContDiff Matrix.Norms.Elementwise

namespace RigidBodyFlatness.M2

/-- Three independent entries of a skew matrix, in the convention of the raw angular equation. -/
def vee (A : Mat3) : V3 := ![A 2 1, A 0 2, A 1 0]

/-- Extracting the independent entries inverts the physical hat map. -/
theorem vee_hat (w : V3) : vee (hat w) = w := by
  funext i; fin_cases i <;> rfl

/-- Reinsertion of the three entries recovers every skew matrix. -/
theorem hat_vee {A : Mat3} (h : A.transpose = -A) : hat (vee A) = A := by
  have he (i j : Fin 3) : A j i = -A i j := congrFun (congrFun h i) j
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hat, vee] <;> linarith [he 0 0, he 1 1, he 2 2, he 0 1, he 1 2, he 2 0]

/-- Transposition commutes with a one-dimensional derivative in ambient matrix coordinates. -/
theorem derivAt_transpose {f : ℝ → Mat3} {x : ℝ} {v : Mat3} (h : HasDerivAt f v x) :
    HasDerivAt (fun s => (f s).transpose) v.transpose x := by
  apply hasDerivAt_pi.mpr; intro i
  apply hasDerivAt_pi.mpr; intro j
  exact hasDerivAt_pi.mp (hasDerivAt_pi.mp h j) i

/-- Entrywise finite sums prove the matrix product rule with the elementwise matrix norm. -/
theorem derivAt_matMul {f g : ℝ → Mat3} {x : ℝ} {df dg : Mat3}
    (hf : HasDerivAt f df x) (hg : HasDerivAt g dg x) :
    HasDerivAt (fun s => f s * g s) (df * g x + f x * dg) x := by
  apply hasDerivAt_pi.mpr; intro i
  apply hasDerivAt_pi.mpr; intro j
  change HasDerivAt (fun s => ∑ k, f s i k * g s k j) _ x
  convert HasDerivAt.fun_sum (u := Finset.univ) (fun k _ =>
    (hasDerivAt_pi.mp (hasDerivAt_pi.mp hf i) k).mul (hasDerivAt_pi.mp (hasDerivAt_pi.mp hg k) j)) using 1
  simp [Matrix.mul_apply, Finset.sum_add_distrib]

/-- The tangent to a smooth rotation curve has the form R hat(ω), with ω recovered by vee. -/
theorem rotation_tangent {f : ℝ → Mat3} {v : Mat3} {t : ℝ} (hd : HasDerivAt f v t)
    (h : ∀ᶠ s in 𝓝 t, ProperRotation (f s)) :
    v = f t * hat (vee ((f t).transpose * v)) := by
  have orth : (fun s => (f s).transpose * f s) =ᶠ[𝓝 t] (fun _ => 1) := h.mono fun _ hs => hs.1
  have hzero := (derivAt_matMul (derivAt_transpose hd) hd).unique
    ((hasDerivAt_const t (1 : Mat3)).congr_of_eventuallyEq orth)
  have hskew : ((f t).transpose * v).transpose = -((f t).transpose * v) := by
    rw [transpose_mul, transpose_transpose]
    exact eq_neg_of_add_eq_zero_left hzero
  have hone : f t * (f t).transpose = 1 := mul_eq_one_comm.mp h.self_of_nhds.1
  rw [hat_vee hskew, ← Matrix.mul_assoc, hone, Matrix.one_mul]

/-- The signed scalar coordinate uses the same local sign for a whole chart. -/
def signedLength (positive : Bool) (f : V3) : ℝ := if positive then length3 f else -length3 f

/-- The domain of the chosen signed branch in the original rotor variables. -/
def OnSide (positive : Bool) (μ : ℝ) : Prop := if positive then 0 < μ else μ < 0

/-- Acceleration determines the thrust axis on its signed branch. -/
def axisOfForce (positive : Bool) (f : V3) : V3 := (signedLength positive f)⁻¹ • f

/-- The signed norm stays on its branch away from zero. -/
theorem signedLength_side (p : Bool) {f : V3} (hf : f ≠ 0) : OnSide p (signedLength p f) := by
  cases p <;> simp [OnSide, signedLength, length3_pos hf]

/-- Both branches have the same force normalization and produce a physical unit axis. -/
theorem axisOfForce_unit (p : Bool) {f : V3} (hf : f ≠ 0) :
    dotProduct (axisOfForce p f) (axisOfForce p f) = 1 := by
  cases p <;> simpa [axisOfForce, signedLength, neg_smul] using normalize_unit hf

/-- The signed thrust and recovered axis reproduce the original force. -/
theorem signed_smul_axis (p : Bool) {f : V3} (hf : f ≠ 0) : signedLength p f • axisOfForce p f = f := by
  have hne : signedLength p f ≠ 0 := by cases p <;> simp [signedLength, (length3_pos hf).ne']
  simp [axisOfForce, smul_smul, hne]

/-- The two radial coordinates invert in the other direction on either thrust side. -/
theorem signed_recover {b : V3} (hb : dotProduct b b = 1) {p : Bool} {μ : ℝ} (hμ : OnSide p μ) :
    signedLength p (μ • b) = μ ∧ axisOfForce p (μ • b) = b := by
  have hlen : length3 (μ • b) = |μ| := by
    simp [length3, smul_dotProduct, dotProduct_smul, hb, smul_eq_mul, ← sq, Real.sqrt_sq_eq_abs]
  have hm : signedLength p (μ • b) = μ := by
    cases p <;> simp_all [OnSide, signedLength, abs_of_pos, abs_of_neg]
  have hn : μ ≠ 0 := by cases p <;> simp [OnSide] at hμ <;> grind
  exact ⟨hm, by simp [axisOfForce, hm, smul_smul, hn]⟩

/-- Signed radial coordinates are smooth on the punctured physical force space. -/
theorem smooth_signed (p : Bool) {f : V3} (hf : f ≠ 0) :
    ContDiffAt ℝ ∞ (signedLength p) f ∧ ContDiffAt ℝ ∞ (axisOfForce p) f := by
  have hsq : dotProduct f f ≠ 0 := mt dotProduct_self_eq_zero.mp hf
  have hdot : ContDiffAt ℝ ∞ (fun v : V3 => dotProduct v v) f := by unfold dotProduct; fun_prop
  have hl : ContDiffAt ℝ ∞ length3 f := hdot.sqrt hsq
  have hm : ContDiffAt ℝ ∞ (signedLength p) f := by cases p; exact hl.neg; exact hl
  have hn : signedLength p f ≠ 0 := by cases p <;> simp [signedLength, (length3_pos hf).ne']
  exact ⟨hm, (hm.inv hn).smul contDiffAt_id⟩

end RigidBodyFlatness.M2
