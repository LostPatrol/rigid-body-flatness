/- Both directions of the three force projections for the original rotated planar inertia. -/
module
public import RigidBodyFlatness.M4ChartAngle
public import RigidBodyFlatness.M4PlanarRegular
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace RigidBodyFlatness.M4.Chart
open Matrix
open scoped Matrix.Norms.Elementwise
variable {P : Plant}

/-- Multiplication by one fixed coordinate vector extracts the actual frame column. -/
theorem col_single (S : Mat3) (i : Fin 3) : S *ᵥ (Pi.single i 1) = col S i := by
  funext j; simp [col,mulVec_single]

/-- A spatial force evaluated against any adapted column returns its corresponding body coordinate. -/
theorem column_projection (S : Mat3) (hS : ProperRotation S) (v : V3) (i : Fin 3) :
    (S *ᵥ v) ⬝ᵥ col S i = v i := by
  rw [← col_single,M2.rotation_dot hS,dotProduct_single,mul_one]

/-- The three orthonormal projections determine a spatial vector. -/
theorem eq_of_projections (S : Mat3) (hS : ProperRotation S) (u v : V3)
    (eq : ∀ i, u ⬝ᵥ col S i = v ⬝ᵥ col S i) : u = v := by
  have hr : Sᵀ *ᵥ u = Sᵀ *ᵥ v := funext fun i =>
    (dotProduct_comm _ u).trans ((eq i).trans (dotProduct_comm _ v).symm)
  have he := congrArg S.mulVec hr
  simpa only [mulVec_mulVec,show S*Sᵀ = 1 from (M2.rotation_transpose hS).1,one_mulVec] using he

/-- First projection data in original physical coordinates. -/
def physicalForce (K : PlanarFrame P) (β : ℝ) (x : MotionData) : V3 :=
  (x.state.2.1*K.E) *ᵥ bodyForce K β (P.thrust (x.rotor 0)) (K.Eᵀ *ᵥ x.state.2.2)

/-- Physical normal velocity supplied by the original angular kinematics. -/
def normalRate (K : PlanarFrame P) (x : State) : V3 :=
  x.2.1 *ᵥ (x.2.2 ⨯₃ (K.E *ᵥ e2))

/-- Dot products with the observed normal velocity recover the two transverse angular components. -/
theorem rate_coordinates (K : PlanarFrame P) (x : State) (hx : ProperRotation x.2.1) :
    col (x.2.1*K.E) 2 ⬝ᵥ normalRate K x = (K.Eᵀ *ᵥ x.2.2) 0 ∧
      -(col (x.2.1*K.E) 0 ⬝ᵥ normalRate K x) = (K.Eᵀ *ᵥ x.2.2) 2 := by
  simpa only [normalRate,e1,e3,col_single] using K.normal_rate_components hx x.2.2

/-- The original body-force formula generates both implicit equations and the manuscript Jacobian. -/
theorem physical_equations (K : PlanarFrame P) (β : ℝ) (x : MotionJet) :
    let S := x.val.state.2.1*K.E
    let v := K.Eᵀ *ᵥ x.val.state.2.2
    let μ := P.thrust (x.val.rotor 0)
    let F := physicalForce K β x.val
    F ⬝ᵥ col S 1 = 0 ∧ spinEquation β K.δ K.ε F (normalRate K x.val.state) S = 0 ∧
      angleGradient β K.δ K.ε F (normalRate K x.val.state) S = angularJac K β μ v ∧
      F ⬝ᵥ col S 2 + β*((v 0)^2+(v 1)^2) = μ := by
  dsimp only
  let S := x.val.state.2.1*K.E
  let f := bodyForce K β (P.thrust (x.val.rotor 0)) (K.Eᵀ *ᵥ x.val.state.2.2)
  have proj (i : Fin 3) : physicalForce K β x.val ⬝ᵥ col S i = f i :=
    column_projection S (M2.rotation_mul x.property K.proper) f i
  have w := rate_coordinates K x.val.state x.property
  refine ⟨proj 1,?_,?_,?_⟩
  · unfold spinEquation
    rw [w.1,w.2,proj 0]
    exact sub_self _
  · unfold angleGradient
    rw [w.1,w.2,proj 2]
    change -(_-_) - _ = _
    unfold angularJac; ring
  · rw [proj 2]; exact sub_add_cancel _ _

/-- Solving the normal and scalar angle equations, then setting thrust by its axial
projection, recovers every component of the original force balance. -/
theorem reconstruct_force (K : PlanarFrame P) (β : ℝ) (x : State) (F : V3)
    (hx : ProperRotation x.2.1) (hn : F ⬝ᵥ col (x.2.1*K.E) 1 = 0)
    (hs : spinEquation β K.δ K.ε F (normalRate K x) (x.2.1*K.E) = 0) :
    let v := K.Eᵀ *ᵥ x.2.2
    let μ := F ⬝ᵥ (x.2.1 *ᵥ P.axis) + β*((v 0)^2+(v 1)^2)
    F = (x.2.1*K.E) *ᵥ bodyForce K β μ v := by
  dsimp only
  let S := x.2.1*K.E
  have proper := M2.rotation_mul hx K.proper
  have w := rate_coordinates K x hx
  have hb : x.2.1 *ᵥ P.axis = col S 2 := by rw [← K.axis,mulVec_mulVec]; exact col_single _ _
  apply eq_of_projections S proper
  intro i
  rw [column_projection S proper]
  fin_cases i
  · unfold spinEquation at hs; rw [w.1,w.2] at hs
    exact sub_eq_zero.mp hs
  · exact hn
  · change F ⬝ᵥ col S 2 = (_ + _) - _
    rw [hb,add_sub_cancel_right]

end RigidBodyFlatness.M4.Chart
