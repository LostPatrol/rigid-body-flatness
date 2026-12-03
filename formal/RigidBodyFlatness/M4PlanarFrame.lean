/- A proper body frame for a rank-two mass second moment with its prescribed axis in the plane. -/
module
public import RigidBodyFlatness.M3Physical
public import RigidBodyFlatness.Statements
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic

@[expose] public section
noncomputable section
open Matrix
open scoped Matrix.Norms.Elementwise
namespace RigidBodyFlatness.M4

/-- First standard body-coordinate unit vector. -/
def e1 : V3 := Pi.single 0 1
/-- Second standard body-coordinate unit vector. -/
def e2 : V3 := Pi.single 1 1
/-- Third standard body-coordinate unit vector. -/
def e3 : V3 := Pi.single 2 1

/-- The exact inertia tensor in a right-handed frame whose third axis is the thrust axis. -/
def normalInertia (jx jz jxz : ℝ) : Mat3 := !![jx,0,jxz;0,jx+jz,0;jxz,0,jz]

/-- Body coordinates adapted to the mass plane and oriented thrust axis. -/
structure PlanarFrame (P : Plant) where
  /-- Maps the adapted coordinate system into original body coordinates. -/
  E : Mat3
  /-- The change of coordinates preserves handedness and length. -/
  proper : ProperRotation E
  /-- The third frame column is the original physical axis. -/
  axis : E *ᵥ e3 = P.axis
  /-- The second column is a normal of the actual mass second moment. -/
  normal : P.massMoment *ᵥ (E *ᵥ e2) = 0
  /-- Moment about the in-plane transverse direction. -/
  jx : ℝ
  /-- Moment about the thrust axis. -/
  jz : ℝ
  /-- In-plane product of inertia. -/
  jxz : ℝ
  /-- The entire original inertia tensor transforms into the specified planar normal form. -/
  inertia : Eᵀ * P.inertia * E = normalInertia jx jz jxz
  /-- Strict positivity of the thrust-axis moment. -/
  jz_pos : 0 < jz
  /-- Strict positivity of the mass-normal moment. -/
  sum_pos : 0 < jx+jz

/-- Dimensionless planar coefficient multiplying the mixed angular term. -/
def PlanarFrame.δ {P : Plant} (F : PlanarFrame P) : ℝ := 2*F.jz/(F.jx+F.jz)
/-- Dimensionless planar product of inertia. -/
def PlanarFrame.ε {P : Plant} (F : PlanarFrame P) : ℝ := F.jxz/(F.jx+F.jz)
/-- Every physical planar frame has positive delta even when the signed-side bound is absent. -/
theorem PlanarFrame.δ_pos {P : Plant} (F : PlanarFrame P) : 0 < F.δ :=
  div_pos (mul_pos (by norm_num) F.jz_pos) F.sum_pos

/-- The trace-axis columns of the adapted basis, before any inertia diagonalization. -/
def fromNormal (a n : V3) : Mat3 := !![(n ⨯₃ a) 0,n 0,a 0;(n ⨯₃ a) 1,n 1,a 1;(n ⨯₃ a) 2,n 2,a 2]

/-- Coordinate columns of the chosen body frame. -/
theorem fromNormal_col (a n : V3) :
    (fromNormal a n).col 0 = n ⨯₃ a ∧ (fromNormal a n).col 1 = n ∧ (fromNormal a n).col 2 = a := by
  refine ⟨?_,?_,?_⟩ <;> funext i <;> fin_cases i <;> rfl

/-- The three columns of the adapted frame form an oriented orthonormal basis. -/
theorem fromNormal_proper (a n : V3) (ha : a ⬝ᵥ a = 1) (hn : n ⬝ᵥ n = 1)
    (hp : n ⬝ᵥ a = 0) : ProperRotation (fromNormal a n) := by
  let F := fromNormal a n
  have eq := fromNormal_col a n
  have hq := dotProduct_comm a n
  have hh : (n ⨯₃ a) ⬝ᵥ (n ⨯₃ a) = 1 := by rw [cross_dot_cross,hn,ha,hp]; ring
  constructor
  · ext i j
    change F.col i ⬝ᵥ F.col j = (1 : Mat3) i j
    fin_cases i <;> fin_cases j <;> simp [F,eq.1,eq.2.1,eq.2.2,ha,hn,hp,hq,
      dotProduct_comm (n ⨯₃ a), hh]
  · rw [← det_transpose]
    have h : (fromNormal a n)ᵀ = ![n ⨯₃ a,n,a] := by ext i j; fin_cases i <;> fin_cases j <;> rfl
    rw [h,← triple_product_eq_det]; exact hh

end RigidBodyFlatness.M4
