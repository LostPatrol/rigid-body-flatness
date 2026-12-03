/- Invertibility of the constrained acceleration and multiplier block at the actual initial frame. -/
module
public import RigidBodyFlatness.M5Hessian
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace RigidBodyFlatness.M5
open Matrix
open scoped Matrix.Norms.Elementwise

/-- If the cross-axis component vanishes, the vector is the sum of its two tangent projections. -/
theorem tangent_resolve {a n v : V3} (ha : a ⬝ᵥ a = 1) (hn : n ⬝ᵥ n = 1)
    (h : n ⬝ᵥ a = 0) (hv : (a ⨯₃ n) ⬝ᵥ v = 0) :
    v = (a ⬝ᵥ v) • a + (n ⬝ᵥ v) • n := by
  let b := a ⨯₃ n
  have hh : a ⬝ᵥ n = 0 := (dotProduct_comm _ _).trans h
  have hb : b ⬝ᵥ b = 1 := by rw [cross_dot_cross,ha,hn,h]; ring
  have hbn : b ⨯₃ n = -a := by simp [b,cross_cross_eq_smul_sub_smul,hh,hn]
  have hba : b ⨯₃ a = n := by simp [b,cross_cross_eq_smul_sub_smul,h,ha]
  have hx : b ⨯₃ (b ⨯₃ v) = -v := by
    rw [cross_cross_eq_smul_sub_smul',hv,hb,zero_smul,one_smul,zero_sub]
  have hhx : b ⨯₃ v = (a ⬝ᵥ v) • n - (n ⬝ᵥ v) • a := cross_cross_eq_smul_sub_smul _ _ _
  rw [hhx,map_sub,map_smul,map_smul,hbn,hba,smul_neg] at hx
  linear_combination (norm := abel) hx

/-- The bordered Hessian has trivial kernel whenever the two-direction tangent minor is nonzero. -/
theorem bordered_kernel (P : Plant) {n v : V3} {m : ℝ} (hn : n ⬝ᵥ n=1)
    (h : n ⬝ᵥ P.axis=0) (hd : detK P n ≠ 0)
    (hv : hess P n *ᵥ v - m • (P.axis ⨯₃ n) = 0) (ht : (P.axis ⨯₃ n) ⬝ᵥ v = 0) :
    v = 0 ∧ m = 0 := by
  have ha := M2.axis_unit P
  have e := tangent_resolve ha hn h ht
  have hsym : P.axis ⬝ᵥ (hess P n *ᵥ n) = n ⬝ᵥ (hess P n *ᵥ P.axis) := by
    rw [hess_pair,hess_pair,polar_swap P P.axis n]
  have pr (x : V3) (hx : x ⬝ᵥ (P.axis ⨯₃ n)=0) :
      (P.axis ⬝ᵥ v)*(x ⬝ᵥ (hess P n *ᵥ P.axis)) + (n ⬝ᵥ v)*(x ⬝ᵥ (hess P n *ᵥ n))=0 := by
    have eq := congrArg (x ⬝ᵥ ·) (sub_eq_zero.mp hv)
    rw [e,mulVec_add,mulVec_smul,mulVec_smul,dotProduct_add] at eq
    simpa only [dotProduct_smul,hx,smul_eq_mul,mul_zero] using eq
  have pa := pr P.axis (dot_self_cross _ _)
  have pn := pr n (dot_cross_self _ _)
  rw [hsym] at pa
  have ea : (P.axis ⬝ᵥ v)*detK P n = 0 := by
    unfold detK
    linear_combination (n ⬝ᵥ (hess P n *ᵥ n))*pa - (n ⬝ᵥ (hess P n *ᵥ P.axis))*pn
  have en : (n ⬝ᵥ v)*detK P n = 0 := by
    unfold detK
    linear_combination (P.axis ⬝ᵥ (hess P n *ᵥ P.axis))*pn - (n ⬝ᵥ (hess P n *ᵥ P.axis))*pa
  have ev : v = 0 := by simpa [(mul_eq_zero.mp ea).resolve_right hd,(mul_eq_zero.mp en).resolve_right hd] using e
  have eq : m • (P.axis ⨯₃ n) = 0 := by simpa [ev] using (sub_eq_zero.mp hv).symm
  have hb : (P.axis ⨯₃ n) ⬝ᵥ (P.axis ⨯₃ n) = 1 := by rw [cross_dot_cross,ha,hn,h]; ring
  refine ⟨ev,(smul_eq_zero.mp eq).resolve_right ?_⟩
  intro he
  simp [he] at hb

end RigidBodyFlatness.M5
