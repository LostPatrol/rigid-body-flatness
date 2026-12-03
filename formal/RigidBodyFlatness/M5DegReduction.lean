/- Intrinsic reduction of the physical tangent Hessian, including directions orthogonal to Q(a). -/
module
public import RigidBodyFlatness.M5DegAffine
public import RigidBodyFlatness.M5DegPolynomials
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace RigidBodyFlatness.M5.Degenerate
open Matrix
open scoped Matrix.Norms.Elementwise

/-- Physical transverse force moments have zero thrust-axis projection. -/
theorem axis_Mc (P : Plant) (v : V3) : P.axis ⬝ᵥ (Mc P *ᵥ v) = 0 := by
  rw [← transpose_transpose (Mc P),dotProduct_transpose_mulVec,Mc_transpose_axis,dotProduct_zero]

/-- The longitudinal component of the true quadratic contains precisely the gyroscopic cross term. -/
theorem longitudinal (P : Plant) (v : V3) : P.axis ⬝ᵥ M4.Q P v = -(P.axis ⬝ᵥ (v ⨯₃ (Mc P *ᵥ v))) := by
  change P.axis ⬝ᵥ (Mc P *ᵥ _ - _) = _
  rw [dotProduct_sub,axis_Mc,zero_sub]
  rfl

/-- A horizontal oriented orthonormal coordinate system, with the original axis as its third direction. -/
structure Plane (P : Plant) where
  /-- First horizontal unit vector. -/
  i : V3
  /-- Normalization in physical coordinates. -/
  unit : i ⬝ᵥ i = 1
  /-- Orthogonality to the raw plant axis. -/
  horizontal : i ⬝ᵥ P.axis=0

namespace Plane
variable {P : Plant} (F : Plane P)

/-- The quarter-turn of the first coordinate fixes the orientation. -/
def j := P.axis ⨯₃ F.i

/-- Physical vector in the horizontal plane. -/
def dir (x y : ℝ) : V3 := x • F.i + y • F.j

/-- The second horizontal vector is unit as well. -/
theorem j_unit : F.j ⬝ᵥ F.j = 1 := by
  rw [j,cross_dot_cross,M2.axis_unit,F.unit,F.horizontal,mul_zero]; norm_num

/-- The two horizontal coordinates determine every body-vector orthogonal to the thrust axis. -/
theorem expand (n : V3) (hn : n ⬝ᵥ P.axis = 0) : n = F.dir (F.i ⬝ᵥ n) (F.j ⬝ᵥ n) := by
  simpa [dir,j,dotProduct_comm P.axis n,hn] using plane_components P.axis F.i n (M2.axis_unit P) F.unit F.horizontal

/-- Every horizontal linear combination is orthogonal to the original thrust axis. -/
theorem dir_horizontal (x y : ℝ) : F.dir x y ⬝ᵥ P.axis=0 := by
  simp only [dir,add_dotProduct,smul_dotProduct,F.horizontal,smul_zero,zero_add]
  rw [j,dotProduct_comm,dot_self_cross,smul_zero]

/-- The plane and its coordinates come directly from a nonzero physical horizontal vector. -/
def aligned (v : V3) (hv : v≠0) (hp : v ⬝ᵥ P.axis=0) : Plane P :=
  ⟨(M2.length3 v)⁻¹ • v,M2.normalize_unit hv,by simp [smul_dotProduct,hp]⟩

/-- The chosen coordinate is the original horizontal vector up to its positive norm. -/
theorem aligned_value {v : V3} (hv : v≠0) (hp : v ⬝ᵥ P.axis=0) :
    M2.length3 v • (aligned v hv hp).i = v := by
  change M2.length3 v • ((M2.length3 v)⁻¹ • v) = v
  rw [smul_smul,mul_inv_cancel₀ (M2.length3_pos hv).ne',one_smul]

/-- Scalar product with the first frame vector recovers the first horizontal coordinate. -/
theorem first (x y : ℝ) : F.dir x y ⬝ᵥ F.i=x := by
  simp [dir,j,F.unit,dotProduct_comm _ F.i]

/-- The mixed coefficient of the restricted true quadratic is a homogeneous binary quadratic. -/
theorem mixed (x y : ℝ) :
    F.dir x y ⬝ᵥ polar P (F.dir x y) P.axis =
    (F.i ⬝ᵥ polar P F.i P.axis)*x^2 +
    (F.i ⬝ᵥ polar P F.j P.axis + F.j ⬝ᵥ polar P F.i P.axis)*x*y +
    (F.j ⬝ᵥ polar P F.j P.axis)*y^2 := by
  have e : polar P (F.dir x y) P.axis = x • polar P F.i P.axis + y • polar P F.j P.axis := by
    rw [polar_swap P _ P.axis]
    change polarMap P P.axis (x • F.i+y • F.j) = _
    rw [map_add,map_smul,map_smul]; change _ • polar P P.axis F.i + _ • polar P P.axis F.j = _
    rw [polar_swap P P.axis F.i,polar_swap P P.axis F.j]
  rw [e]; simp only [dir,add_dotProduct,dotProduct_add,smul_dotProduct,dotProduct_smul,smul_eq_mul]; ring

end Plane

/-- Homogeneity extends the actual determinant identity from the unit circle to the full horizontal plane. -/
theorem degenerate_discriminant (P : Plant) (deg : TangentDegenerate P) (n : V3) (hn : n ⬝ᵥ P.axis = 0) :
    4*(n ⬝ᵥ M4.Q P n)*(n ⬝ᵥ M4.Q P P.axis) = (n ⬝ᵥ polar P n P.axis)^2 := by
  have self (v : V3) : polar P v v = (2:ℝ) • M4.Q P v := by
    rw [polar,← two_smul ℝ v,Q_smul]
    module
  have hdet : detK P n=0 := by
    by_cases hz : n=0
    · simp [detK,hz]
    · let t := (M2.length3 n)⁻¹
      have ht : t≠0 := inv_ne_zero (M2.length3_pos hz).ne'
      have h := deg (t • n) (M2.normalize_unit hz) (by simp [smul_dotProduct,hn])
      have e : detK P (t • n)=t^4*detK P n := by
        simp only [detK,hess_smul,smul_mulVec,mulVec_smul,smul_dotProduct,dotProduct_smul,smul_eq_mul]; ring
      exact (mul_eq_zero.mp (e.symm.trans h)).resolve_left (pow_ne_zero _ ht)
  simp only [detK,hess_pair,self,dotProduct_smul,smul_eq_mul] at hdet
  linarith

/-- A nonzero true axial value and an everywhere singular tangent Hessian determine the
perfect square of the manuscript on all horizontal vectors, including `n·Q(a)=0`. -/
theorem square_from_plant (P : Plant) (deg : TangentDegenerate P) (hne : M4.Q P P.axis ≠ 0) :
    ∃ L : V3, L ⬝ᵥ P.axis = 0 ∧ ∀ (n : V3), n ⬝ᵥ P.axis = 0 → ∀ s z : ℝ,
      n ⬝ᵥ M4.Q P (s • n+z • P.axis) = (n ⬝ᵥ M4.Q P P.axis)*(z+s*(L ⬝ᵥ n))^2 := by
  let d := M4.Q P P.axis
  have dh : d ⬝ᵥ P.axis = 0 := by rw [dotProduct_comm]; simp [d,longitudinal]
  let F := Plane.aligned d hne dh
  let r := M2.length3 d
  have rv : r • F.i = d := Plane.aligned_value hne dh
  have rd (u v : ℝ) : F.dir u v ⬝ᵥ d = r*u := by rw [←rv,dotProduct_smul,F.first]; rfl
  let A (u v : ℝ) := F.dir u v ⬝ᵥ M4.Q P (F.dir u v)
  have hA (v : ℝ) : Continuous fun u => A u v := by
    dsimp only [A,Plane.dir]
    simp only [Q_add_smul,add_dotProduct,dotProduct_add,smul_dotProduct,dotProduct_smul,smul_eq_mul]
    fun_prop
  have disc (u v : ℝ) := degenerate_discriminant P deg (F.dir u v) (F.dir_horizontal u v)
  have E := perfect_square (A := A) hA (M2.length3_pos hne).ne' (fun u v => by
    have e := disc u v
    change 4*A u v*(F.dir u v ⬝ᵥ d) = _ at e
    rw [rd,F.mixed] at e
    exact e)
  obtain ⟨_,l,m,square⟩ := E
  refine ⟨F.dir l m,F.dir_horizontal l m,fun n hn s z => ?_⟩
  let x := F.i ⬝ᵥ n
  let y := F.j ⬝ᵥ n
  have en : F.dir x y = n := (F.expand n hn).symm
  have lp : F.dir l m ⬝ᵥ n = l*x+m*y := by simp [Plane.dir,add_dotProduct,smul_dotProduct,x,y]
  have mix := F.mixed x y
  have ax := rd x y
  rw [en] at mix ax
  rw [Q_add_smul,dotProduct_add,dotProduct_add,dotProduct_smul,dotProduct_smul,dotProduct_smul,
    smul_eq_mul,smul_eq_mul,smul_eq_mul,lp,ax,mix]
  have es := square x y z s
  dsimp only [A] at es; rw [en] at es
  linear_combination es

end RigidBodyFlatness.M5.Degenerate
