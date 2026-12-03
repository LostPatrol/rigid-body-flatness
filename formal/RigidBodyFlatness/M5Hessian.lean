/- The Hessians and their time derivatives are computed from the original quadratic force. -/
module
public import RigidBodyFlatness.M5Base
public import RigidBodyFlatness.M3Linearization
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace RigidBodyFlatness.M5
open Matrix Filter
open scoped Topology ContDiff Matrix.Norms.Elementwise

/-- The body Euler quadratic drift. -/
def gyro (P : Plant) (w : V3) : V3 := P.inertia⁻¹ *ᵥ (w ⨯₃ (P.inertia *ᵥ w))

/-- Bilinear polarization computes the two mixed Euler and two mixed gyroscopic terms. -/
theorem polar_formula (P : Plant) (u v : V3) :
    polar P u v = Mc P *ᵥ (P.inertia⁻¹ *ᵥ (u ⨯₃ (P.inertia *ᵥ v) + v ⨯₃ (P.inertia *ᵥ u))) -
      (u ⨯₃ (Mc P *ᵥ v) + v ⨯₃ (Mc P *ᵥ u)) := by
  simp only [polar,M4.Q,Mc,mulVec_add,map_add,LinearMap.add_apply]; abel

/-- Polarization is symmetric in its two velocity arguments. -/
theorem polar_swap (P : Plant) (u v : V3) : polar P u v = polar P v u := by
  rw [polar_formula,polar_formula,add_comm (u ⨯₃ _) (v ⨯₃ _),add_comm (u ⨯₃ _) (v ⨯₃ _)]

/-- Fixing one velocity gives a linear readout of the other. -/
def polarMap (P : Plant) (u : V3) : V3 →ₗ[ℝ] V3 where
  toFun := polar P u
  map_add' v w := by simp only [polar_formula,map_add,LinearMap.add_apply,mulVec_add]; abel
  map_smul' c v := by
    simp only [polar_formula,mulVec_smul,map_smul,LinearMap.smul_apply,RingHom.id_apply,← smul_add,← smul_sub]

/-- A body vector is the linear combination of its three ordinary coordinate vectors. -/
theorem sum_basis (v : V3) : ∑ i, v i • (Pi.single i 1 : V3) = v := by
  conv_rhs => rw [← Finset.univ_sum_single v]
  exact Finset.sum_congr rfl fun i _ => by ext k; by_cases h : k = i <;> simp [h]

/-- The finite Hessian matrix represents the actual mixed force readout in every pair of directions. -/
theorem hess_pair (P : Plant) (n u v : V3) :
    u ⬝ᵥ (hess P n *ᵥ v) = n ⬝ᵥ polar P u v := by
  let b (i : Fin 3) : V3 := Pi.single i 1
  have atBasis (i : Fin 3) : b i ⬝ᵥ (hess P n *ᵥ v) = n ⬝ᵥ polar P (b i) v := by
    have vv : polar P (b i) v = ∑ k, v k • polar P (b i) (b k) := by
      have h := congrArg (polarMap P (b i)) (sum_basis v)
      simpa only [map_sum,map_smul,RingHom.id_apply,polarMap,LinearMap.coe_mk,AddHom.coe_mk,b] using h.symm
    rw [vv,dotProduct_sum]
    rw [show b i ⬝ᵥ (hess P n *ᵥ v) = (hess P n *ᵥ v) i from by simp [b]]
    change (∑ k, (n ⬝ᵥ polar P (b i) (b k))*v k) = _
    simp only [dotProduct_smul,smul_eq_mul,mul_comm]
  have uu : polar P u v = ∑ i, u i • polar P (b i) v := by
    rw [polar_swap]
    have h := congrArg (polarMap P v) (sum_basis u)
    simpa only [map_sum,map_smul,RingHom.id_apply,polarMap,LinearMap.coe_mk,AddHom.coe_mk,
      polar_swap P v] using h.symm
  calc
    u ⬝ᵥ _ = (∑ i, u i • b i) ⬝ᵥ (hess P n *ᵥ v) := congrArg (· ⬝ᵥ _) (sum_basis u).symm
    _ = _ := by rw [uu,sum_dotProduct,dotProduct_sum]; simp only [smul_dotProduct,dotProduct_smul,atBasis]

/-- Symmetry of the true quadratic angular Hessian. -/
theorem hess_symm (P : Plant) (n : V3) : (hess P n)ᵀ = hess P n := by
  ext i k; exact congrArg (n ⬝ᵥ ·) (polar_swap P _ _)

/-- The Hessian depends linearly on the adjoint direction. -/
theorem hess_add (P : Plant) (a b : V3) : hess P (a+b) = hess P a + hess P b := by
  ext i k; exact add_dotProduct a b (polar P _ _)

/-- Scaling the adjoint scales the entire Hessian. -/
theorem hess_smul (P : Plant) (t : ℝ) (n : V3) : hess P (t • n) = t • hess P n := by
  ext i k; exact smul_dotProduct t n (polar P _ _)

/-- The physical transverse coupling annihilates the thrust axis under transposition. -/
theorem Mc_transpose_axis (P : Plant) : (Mc P)ᵀ *ᵥ P.axis = 0 := by
  simp only [Mc,Plant.coupling,transpose_smul,transpose_mul,transpose_transpose,transpose_sub,
    transpose_one,transpose_vecMulVec,smul_mulVec,← mulVec_mulVec,sub_mulVec,one_mulVec,vecMulVec_mulVec,
    M2.axis_unit,MulOpposite.op_one,one_smul,sub_self,mulVec_zero,smul_zero]

/-- The raw quadratic force has degree two in angular velocity for all inertias. -/
theorem Q_smul (P : Plant) (t : ℝ) (w : V3) : M4.Q P (t • w) = t^2 • M4.Q P w := by
  simp only [M4.Q,mulVec_smul,map_smul,LinearMap.smul_apply,← smul_sub,smul_smul,pow_two]

/-- Expansion along two prescribed angular directions, including the mixed coefficient. -/
theorem Q_add_smul (P : Plant) (x z : ℝ) (u v : V3) :
    M4.Q P (x • u + z • v) = x^2 • M4.Q P u + (x*z) • polar P u v + z^2 • M4.Q P v := by
  have hz : polar P (x • u) (z • v) = (x*z) • polar P u v := by
    calc
      _ = z • polar P (x • u) v := (polarMap P _).map_smul _ _
      _ = z • (x • polar P v u) := by rw [polar_swap P (x • u) v]; exact congrArg (z • ·) ((polarMap P v).map_smul _ _)
      _ = _ := by rw [polar_swap P v u,smul_smul,mul_comm]
  change M4.Q P (x • u + z • v) - M4.Q P (x • u) - M4.Q P (z • v) = _ at hz
  rw [Q_smul,Q_smul] at hz
  linear_combination (norm := abel) hz

/-- Differentiation of the Hessian in its adjoint parameter uses the same linear map. -/
def hessMap (P : Plant) : V3 →L[ℝ] Mat3 := LinearMap.toContinuousLinearMap
  { toFun := hess P, map_add' := hess_add P, map_smul' := hess_smul P }

/-- Product rule on the momentum when all three body-coordinate inputs vary. -/
theorem momentum_deriv {P : Plant} {n r w : ℝ → V3} {t : ℝ} {dn dr dw : V3}
    (hn : HasDerivAt n dn t) (hr : HasDerivAt r dr t) (hw : HasDerivAt w dw t) :
    HasDerivAt (fun s => momentum P (n s) (r s) (w s))
      (hess P dn *ᵥ w t + hess P (n t) *ᵥ dw - (Mc P)ᵀ *ᵥ dr) t :=
  (M3.deriv_mulVec ((hessMap P).hasFDerivAt.comp_hasDerivAt t hn) hw).sub
    ((Mc P)ᵀ.mulVecLin.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hr)

end RigidBodyFlatness.M5
