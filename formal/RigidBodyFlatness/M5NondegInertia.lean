/- Principal coordinates of the original physical inertia, including sharp bounds for Euler's quadratic. -/
module
public import RigidBodyFlatness.M4PlanarCoordinates
public import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Tactic

@[expose] public section
noncomputable section
open Matrix
open scoped Matrix.Norms.Elementwise
namespace RigidBodyFlatness.M5

/-- An oriented orthonormal principal frame for the raw positive-definite inertia. -/
structure PrincipalFrame (P : Plant) where
  /-- The columns are body principal directions. -/
  E : Mat3
  /-- The selected orientation preserves the physical cross product. -/
  proper : ProperRotation E
  /-- Principal inertias in the order of the frame columns. -/
  J : V3
  /-- The selected frame diagonalizes the original inertia. -/
  diag : Eᵀ * P.inertia * E = diagonal J
  /-- Every principal inertia is strictly positive. -/
  pos : ∀ i, 0 < J i

/-- The real spectral theorem gives an orthogonal frame; a global sign orients its columns in odd dimension. -/
theorem principal_frame (P : Plant) : Nonempty (PrincipalFrame P) := by
  let S := P.inertia_pos.isHermitian
  let U : Mat3 := S.eigenvectorUnitary
  let J := S.eigenvalues
  have orth : Uᵀ * U = 1 := by
    simpa [U,Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self S.eigenvectorUnitary
  have diag : Uᵀ * P.inertia * U = diagonal J := by
    simpa [U,J,Unitary.conjStarAlgAut_star_apply,Matrix.star_eq_conjTranspose] using
      S.conjStarAlgAut_star_eigenvectorUnitary
  have pos : ∀ i, 0 < J i := P.inertia_pos.eigenvalues_pos
  by_cases h : U.det = 1
  · exact ⟨⟨U,⟨orth,h⟩,J,diag,pos⟩⟩
  · have d := congrArg Matrix.det orth
    rw [det_mul,det_transpose,det_one] at d
    have neg : U.det = -1 := by rcases mul_self_eq_one_iff.mp d with h1|h1; contradiction; exact h1
    exact ⟨⟨-U,⟨by simpa using orth,by norm_num [det_neg,neg]⟩,J,by simpa using diag,pos⟩⟩

namespace PrincipalFrame
variable {P : Plant} (F : PrincipalFrame P)

/-- Inertia acts diagonally on principal components. -/
theorem inertia_action (v : V3) : P.inertia *ᵥ (F.E *ᵥ v) = F.E *ᵥ ((diagonal F.J) *ᵥ v) := by
  rw [←F.diag,←mulVec_mulVec,←mulVec_mulVec,mulVec_mulVec _ F.E F.Eᵀ,
    show F.E * F.Eᵀ = 1 from (M2.rotation_transpose F.proper).1,one_mulVec]

/-- Each column is an explicit eigenvector of the unmodified physical inertia. -/
theorem eigen (i : Fin 3) : P.inertia *ᵥ F.E.col i = F.J i • F.E.col i := by
  rw [←mulVec_single_one F.E i,F.inertia_action,diagonal_mulVec_single,mul_one,mulVec_single,mulVec_single_one]
  funext j
  exact mul_comm _ _

/-- The mass second moment along a physical principal axis. -/
def second (i : Fin 3) : ℝ := (F.J 0+F.J 1+F.J 2)/2 - F.J i

/-- The trace is invariant under the oriented change to the principal frame. -/
theorem trace : P.inertia.trace = F.J 0+F.J 1+F.J 2 := by
  have ht := congrArg Matrix.trace F.diag
  rw [Matrix.trace_mul_comm,←Matrix.mul_assoc,show F.E * F.Eᵀ = 1 from (M2.rotation_transpose F.proper).1,one_mul,trace_diagonal,
    Fin.sum_univ_three] at ht
  exact ht

/-- The physical mass second moment is diagonalized by the same frame. -/
theorem second_eigen (i : Fin 3) : P.massMoment *ᵥ F.E.col i = F.second i • F.E.col i := by
  rw [Plant.massMoment,sub_mulVec,smul_mulVec,one_mulVec,F.eigen,F.trace,second,sub_smul]

/-- Nonnegative second moments, including equality for a planar mass distribution. -/
theorem second_nonneg (hp : P.massMoment.PosSemidef) (i : Fin 3) : 0 ≤ F.second i := by
  have h := hp.dotProduct_mulVec_nonneg (F.E.col i)
  have unit := congrFun (congrFun F.proper.1 i) i
  change F.E.col i ⬝ᵥ F.E.col i = (1 : Mat3) i i at unit
  simpa only [star_trivial,F.second_eigen,dotProduct_smul,unit,one_apply_eq,smul_eq_mul,mul_one] using h

/-- A strictly positive mass second moment gives strict principal-axis bounds. -/
theorem second_pos (hp : P.massMoment.PosDef) (i : Fin 3) : 0 < F.second i := by
  have unit := congrFun (congrFun F.proper.1 i) i
  change F.E.col i ⬝ᵥ F.E.col i = (1 : Mat3) i i at unit
  have hn : F.E.col i ≠ 0 := by intro he; simp [he] at unit
  have h := hp.dotProduct_mulVec_pos hn
  simpa only [star_trivial,F.second_eigen,dotProduct_smul,unit,one_apply_eq,smul_eq_mul,mul_one] using h

/-- Cyclic coefficients of the actual unforced Euler acceleration. -/
def k (i : Fin 3) : ℝ := (F.J (i+2)-F.J (i+1))/F.J i

/-- The physical inertia inequalities give the sharp weak Euler-coefficient bound. -/
theorem abs_k_le (hp : P.massMoment.PosSemidef) (i : Fin 3) : |F.k i| ≤ 1 := by
  rw [k,abs_div,abs_of_pos (F.pos i),div_le_one₀ (F.pos i),abs_le]
  have h0 := F.second_nonneg hp 0
  have h1 := F.second_nonneg hp 1
  have h2 := F.second_nonneg hp 2
  dsimp only [second] at h0 h1 h2
  fin_cases i <;> norm_num <;> constructor <;> linarith

/-- In the positive-definite three-dimensional mass case every Euler coefficient is strictly bounded. -/
theorem abs_k_lt (hp : P.massMoment.PosDef) (i : Fin 3) : |F.k i| < 1 := by
  rw [k,abs_div,abs_of_pos (F.pos i),div_lt_one₀ (F.pos i),abs_lt]
  have h0 := F.second_pos hp 0
  have h1 := F.second_pos hp 1
  have h2 := F.second_pos hp 2
  dsimp only [second] at h0 h1 h2
  fin_cases i <;> norm_num <;> constructor <;> linarith

/-- Euler drift written in principal coordinates, with the same cyclic signs as the body cross product. -/
theorem euler (x : V3) : P.inertia⁻¹ *ᵥ ((F.E *ᵥ x) ⨯₃ (P.inertia *ᵥ (F.E *ᵥ x))) =
    F.E *ᵥ (fun i => F.k i * x (i+1) * x (i+2)) := by
  have eq : (diagonal F.J) *ᵥ (fun i => F.k i * x (i+1) * x (i+2)) = x ⨯₃ (diagonal F.J *ᵥ x) := by
    funext i
    fin_cases i <;> norm_num [mulVec_diagonal,k,cross_apply] <;> field_simp [ne_of_gt (F.pos _)]
  have e := F.inertia_action (fun i => F.k i * x (i+1) * x (i+2))
  rw [eq,M4.rotation_cross F.proper,←F.inertia_action] at e
  rw [←e,mulVec_mulVec,nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp P.inertia_pos.isUnit),one_mulVec]

end PrincipalFrame
end RigidBodyFlatness.M5
