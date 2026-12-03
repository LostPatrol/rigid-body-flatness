/- The actual tangent null vector, its normal Hessian component and the corresponding quadratic force. -/
module
public import RigidBodyFlatness.M5DegC
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace RigidBodyFlatness.M5.Degenerate
open Matrix
open scoped Matrix.Norms.Elementwise

/-- Null velocity of the restricted physical Hessian. -/
def nullVec (L n a : V3) : V3 := n-(L ⬝ᵥ n) • a

/-- Remaining normal component of the original body Hessian on its tangent null line. -/
def rho (P : Plant) (L n : V3) : ℝ := (P.axis ⨯₃ n) ⬝ᵥ (hess P n *ᵥ nullVec L n P.axis)

/-- The true axial quadratic and its mixed coefficient are both fixed by the restricted square. -/
theorem square_coeff {P : Plant} {L n : V3} (S : SquareAt P L) (hn : n ⬝ᵥ P.axis=0) :
    n ⬝ᵥ M4.Q P n=(n ⬝ᵥ M4.Q P P.axis)*(L ⬝ᵥ n)^2 ∧
    n ⬝ᵥ polar P n P.axis=2*(n ⬝ᵥ M4.Q P P.axis)*(L ⬝ᵥ n) := by
  have q := S n hn 1 0
  simp at q
  have e := S n hn 1 1
  rw [Q_add_smul] at e
  simp only [one_pow,one_smul,one_mul,dotProduct_add] at e
  exact ⟨q,by linear_combination e-q⟩

/-- The entire physical Hessian action is its normal component on the computed null velocity. -/
theorem square_null_force {P : Plant} {L n : V3} (S : SquareAt P L) (hu : n ⬝ᵥ n=1)
    (hn : n ⬝ᵥ P.axis=0) : hess P n *ᵥ nullVec L n P.axis = rho P L n • (P.axis ⨯₃ n) := by
  obtain ⟨q,b⟩ := square_coeff S hn
  have self (v : V3) : polar P v v=(2:ℝ) • M4.Q P v := by rw [polar,← two_smul ℝ v,Q_smul]; module
  have h0 : n ⬝ᵥ (hess P n *ᵥ nullVec L n P.axis)=0 := by
    rw [nullVec,mulVec_sub,mulVec_smul,dotProduct_sub,dotProduct_smul,hess_pair,hess_pair,self,
      dotProduct_smul,smul_eq_mul,smul_eq_mul,q,b]; ring
  have h2 : P.axis ⬝ᵥ (hess P n *ᵥ nullVec L n P.axis)=0 := by
    rw [nullVec,mulVec_sub,mulVec_smul,dotProduct_sub,dotProduct_smul,hess_pair,hess_pair,
      polar_swap P P.axis n,self,dotProduct_smul,smul_eq_mul,smul_eq_mul,b]; ring
  simpa only [h0,h2,zero_smul,zero_add,add_zero,rho] using
    plane_components P.axis n (hess P n *ᵥ nullVec L n P.axis) (M2.axis_unit P) hu hn

/-- The null cubic vanishes on every horizontal velocity, independently of normalization. -/
theorem null_cubic {P : Plant} {L n : V3} (S : SquareAt P L) (hn : n ⬝ᵥ P.axis=0) :
    n ⬝ᵥ M4.Q P (nullVec L n P.axis)=0 := by
  simpa [nullVec,sub_eq_add_neg] using S n hn 1 (-(L ⬝ᵥ n))

/-- Differentiating the identically zero null cubic in any other horizontal direction. -/
theorem null_cubic_rate {P : Plant} {L n t : V3} (S : SquareAt P L) (hn : n ⬝ᵥ P.axis=0)
    (ht : t ⬝ᵥ P.axis=0) : t ⬝ᵥ M4.Q P (nullVec L n P.axis) +
      nullVec L t P.axis ⬝ᵥ (hess P n *ᵥ nullVec L n P.axis)=0 := by
  have hQ (s : ℝ) : M4.Q P (nullVec L (n+s • t) P.axis) = M4.Q P (nullVec L n P.axis) +
      s • polar P (nullVec L n P.axis) (nullVec L t P.axis) + s^2 • M4.Q P (nullVec L t P.axis) := by
    have en : nullVec L (n+s • t) P.axis=(1:ℝ) • nullVec L n P.axis+s • nullVec L t P.axis := by
      simp only [nullVec,dotProduct_add,dotProduct_smul,smul_eq_mul]; module
    rw [en,Q_add_smul]; simp
  have inc (s : ℝ) := null_cubic S (n := n+s • t) (by simp [add_dotProduct,smul_dotProduct,hn,ht])
  have e := inc 1; have f := inc (-1); have qt := null_cubic S ht
  rw [hQ] at e f
  simp only [add_dotProduct,dotProduct_add,dotProduct_smul,smul_dotProduct,smul_eq_mul] at e f
  rw [hess_pair,polar_swap P (nullVec L t P.axis)]
  linear_combination e/2-f/2-qt

/-- The quadratic on the null velocity has only the prescribed normal and axial components. -/
theorem null_quadratic {P : Plant} {L n : V3} (S : SquareAt P L) (hu : n ⬝ᵥ n=1)
    (hn : n ⬝ᵥ P.axis=0) : M4.Q P (nullVec L n P.axis) =
    (-rho P L n) • (P.axis ⨯₃ n) + (P.axis ⬝ᵥ M4.Q P (nullVec L n P.axis)) • P.axis := by
  let t := P.axis ⨯₃ n
  have th : t ⬝ᵥ P.axis=0 := (dotProduct_comm _ _).trans (dot_self_cross _ _)
  have tu : t ⬝ᵥ t=1 := by rw [show t=P.axis ⨯₃ n from rfl,cross_dot_cross,M2.axis_unit,hu,hn]; ring
  have c := null_cubic_rate S hn th
  rw [square_null_force S hu hn] at c
  change t ⬝ᵥ _ + nullVec L t P.axis ⬝ᵥ (rho P L n • t)=0 at c
  simp only [nullVec,dotProduct_smul,sub_dotProduct,smul_dotProduct,smul_eq_mul,dotProduct_comm P.axis t,
    th,mul_zero,sub_zero,tu,mul_one] at c
  have hq : t ⬝ᵥ M4.Q P (nullVec L n P.axis) = -rho P L n := by exact eq_neg_of_add_eq_zero_left c
  simpa only [null_cubic S hn,zero_smul,zero_add,show (P.axis ⨯₃ n) ⬝ᵥ _ = -rho P L n from hq]
    using plane_components P.axis n (M4.Q P (nullVec L n P.axis)) (M2.axis_unit P) hu hn

/-- The physical axial projection along the null direction is minus the transverse coupling readout. -/
theorem null_axial (P : Plant) (L n : V3) : P.axis ⬝ᵥ M4.Q P (nullVec L n P.axis) =
    -((P.axis ⨯₃ n) ⬝ᵥ (Mc P *ᵥ nullVec L n P.axis)) := by
  rw [longitudinal,triple_product_permutation P.axis,triple_product_permutation (nullVec _ _ _)]
  simp only [nullVec,map_sub,map_smul,cross_self,smul_zero,sub_zero,dotProduct_comm (Mc P *ᵥ _)]

end RigidBodyFlatness.M5.Degenerate
