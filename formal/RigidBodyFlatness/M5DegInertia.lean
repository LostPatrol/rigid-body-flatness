/- The sharp physical-inertia equality forced by the axial intertwiner in degenerate Case II. -/
module
public import RigidBodyFlatness.M5DegReduction
public import RigidBodyFlatness.M5NondegInertia
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace RigidBodyFlatness.M5.Degenerate
open Matrix
open scoped Matrix.Norms.Elementwise

/-- The second characteristic coefficient is the sum of the principal two-by-two minors. -/
def secondMinor (D : Mat3) : ℝ := D 0 0*D 1 1-D 0 1*D 1 0 + D 1 1*D 2 2-D 1 2*D 2 1 +
  D 2 2*D 0 0-D 2 0*D 0 2

/-- The characteristic equation in the three-dimensional vector representation. -/
theorem cubic_characteristic (D : Mat3) (v : V3) :
    D *ᵥ (D *ᵥ (D *ᵥ v)) - D.trace • (D *ᵥ (D *ᵥ v)) + secondMinor D • (D *ᵥ v) - D.det • v=0 := by
  funext i; fin_cases i <;>
    simp [secondMinor,Matrix.trace,Matrix.det_fin_three,Matrix.mul_apply,mulVec,dotProduct,Fin.sum_univ_three] <;> ring

/-- A genuine nonzero rotating output forces a conjugate unit-eigenvalue pair on the quotient;
the real characteristic equation alone already fixes the second characteristic coefficient. -/
theorem second_of_intertwine (D M : Mat3) (a : V3) (hu : a ⬝ᵥ a=1) (hm : M≠0)
    (hp : ∀ v, a ⬝ᵥ (M *ᵥ v)=0) (h : ∀ v, M *ᵥ (D *ᵥ v) = a ⨯₃ (M *ᵥ v)) :
    secondMinor D=1 := by
  obtain ⟨v,hv⟩ : ∃ v : V3, M *ᵥ v ≠ 0 := by
    by_contra! z
    exact hm (by ext i j; simpa using congrFun (z (Pi.single j 1)) i)
  let w := M *ᵥ v
  let t := a ⨯₃ w
  have tt : a ⨯₃ t = -w := by
    change a ⨯₃ (a ⨯₃ (M *ᵥ v))= _; rw [cross_cross_eq_smul_sub_smul',hp,hu]; simp [w]
  have tw : t ⬝ᵥ w=0 := (dotProduct_comm _ _).trans (dot_cross_self a w)
  have len : t ⬝ᵥ t ≠ 0 := by
    change a ⨯₃ w ⬝ᵥ a ⨯₃ w ≠ _
    rw [cross_dot_cross,hu,show a ⬝ᵥ w=0 from hp v,zero_mul,sub_zero,one_mul]
    exact mt dotProduct_self_eq_zero.mp hv
  have e := congrArg M.mulVec (cubic_characteristic D v)
  simp only [mulVec_sub,mulVec_add,mulVec_smul,mulVec_zero,h] at e
  change a ⨯₃ (a ⨯₃ t) - D.trace • (a ⨯₃ t) + secondMinor D • t - D.det • w=0 at e
  rw [tt,map_neg] at e
  apply mul_right_cancel₀ len
  have eq := congrArg (t ⬝ᵥ ·) e
  change _ * (t ⬝ᵥ t) = 1 * (t ⬝ᵥ t)
  change t ⬝ᵥ (-t-D.trace • (-w)+secondMinor D • t-D.det • w) = _ at eq
  simp only [dotProduct_sub,dotProduct_add,dotProduct_neg,dotProduct_smul,smul_eq_mul,tw,
    neg_zero,mul_zero,dotProduct_zero,sub_zero] at eq
  linarith

/-- Principal coordinates of Euler's quadratic for a normalized diagonal inertia. -/
def eulerValue (k a : V3) : V3 := ![k 0*a 1*a 2,k 1*a 2*a 0,k 2*a 0*a 1]

/-- Principal coordinates of the unmodified Euler velocity derivative. -/
def eulerMatrix (k a : V3) : Mat3 := !![0,k 0*a 2,k 0*a 1;
  k 1*a 2,0,k 1*a 0;k 2*a 1,k 2*a 0,0]

/-- The axial derivative followed by `(I+aaᵀ)⁻¹` in an oriented principal basis. -/
def axialMatrix (k a : V3) : Mat3 := eulerMatrix k a - vecMulVec (eulerValue k a) a

/-- An explicit identity behind the sharp equality test, avoiding complex Schur decomposition. -/
theorem second_axialMatrix (k a : V3) (hu : a ⬝ᵥ a=1) :
    secondMinor (axialMatrix k a) = -(k 1*k 2)*(a 0)^4-(k 2*k 0)*(a 1)^4-(k 0*k 1)*(a 2)^4 := by
  simp [dotProduct,Fin.sum_univ_three] at hu
  simp [secondMinor,axialMatrix,eulerMatrix,eulerValue,vecMulVec]
  linear_combination (k 1*k 2*(a 0)^2+k 2*k 0*(a 1)^2+k 0*k 1*(a 2)^2)*hu

/-- The physical Euler bounds squeeze the second characteristic coefficient to equality only
at a principal axis, with both complementary coefficient magnitudes equal to one. -/
theorem equality_axis (k a : V3) (hk : ∀ i, |k i|≤1) (hu : a ⬝ᵥ a=1)
    (he : secondMinor (axialMatrix k a)=1) : ∃ i : Fin 3,
    (a i)^2=1 ∧ a (i+1)=0 ∧ a (i+2)=0 ∧ k (i+1)*k (i+2) = -1 := by
  rw [second_axialMatrix k a hu] at he
  simp [dotProduct,Fin.sum_univ_three] at hu
  have low (i j : Fin 3) : 0 ≤ 1+k i*k j := by
    have H : |k i*k j| ≤ 1 := by rw [abs_mul]; nlinarith [mul_le_mul (hk i) (hk j) (abs_nonneg _) zero_le_one]
    linarith [(abs_le.mp H).1]
  have n01 := mul_nonneg (sq_nonneg (a 0)) (sq_nonneg (a 1))
  have n12 := mul_nonneg (sq_nonneg (a 1)) (sq_nonneg (a 2))
  have n20 := mul_nonneg (sq_nonneg (a 2)) (sq_nonneg (a 0))
  have allsq := congrArg (fun z : ℝ => z^2) hu
  have zeros : (a 0)^2*(a 1)^2 + (a 1)^2*(a 2)^2 + (a 2)^2*(a 0)^2=0 := by
    nlinarith [mul_nonneg (low 1 2) (pow_nonneg (sq_nonneg (a 0)) 2),
      mul_nonneg (low 2 0) (pow_nonneg (sq_nonneg (a 1)) 2),mul_nonneg (low 0 1) (pow_nonneg (sq_nonneg (a 2)) 2)]
  have z01 : a 0=0 ∨ a 1=0 := by
    have e : (a 0)^2*(a 1)^2=0 := by linarith
    simpa using e
  have z12 : a 1=0 ∨ a 2=0 := by
    have e : (a 1)^2*(a 2)^2=0 := by linarith
    simpa using e
  have z20 : a 2=0 ∨ a 0=0 := by
    have e : (a 2)^2*(a 0)^2=0 := by linarith
    simpa using e
  by_cases e0 : a 0=0
  · by_cases e1 : a 1=0
    · have h2 : (a 2)^2=1 := by nlinarith [e0,e1]
      refine ⟨2,h2,e0,e1,?_⟩; change k 0*k 1 = -1
      rw [e0,e1,show (a 2)^4=1 by nlinarith [sq_nonneg ((a 2)^2-1)]] at he; linarith
    · have e2 := z12.resolve_left e1
      have h1 : (a 1)^2=1 := by rw [e0,e2] at hu; nlinarith
      refine ⟨1,h1,e2,e0,?_⟩; change k 2*k 0 = -1
      rw [e0,e2,show (a 1)^4=1 by nlinarith [sq_nonneg ((a 1)^2-1)]] at he; linarith
  · have e1 := z01.resolve_left e0; have e2 := z20.resolve_right e0
    have h0 : (a 0)^2=1 := by rw [e1,e2] at hu; nlinarith
    refine ⟨0,h0,e1,e2,?_⟩; change k 1*k 2 = -1
    rw [e1,e2,show (a 0)^4=1 by nlinarith [sq_nonneg ((a 0)^2-1)]] at he; linarith

end RigidBodyFlatness.M5.Degenerate
