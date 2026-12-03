/- Inertia-normal coordinates of the true quadratic force and the physical mass-normal velocity. -/
module
public import RigidBodyFlatness.M4PlanarForce
import Mathlib.Tactic

@[expose] public section
noncomputable section
open Matrix
open scoped Matrix.Norms.Elementwise
namespace RigidBodyFlatness.M4
variable {P : Plant}

/-- Euler's unforced gyroscopic term in the oriented mass frame. -/
def PlanarFrame.eulerCoordinates (F : PlanarFrame P) (v : V3) : V3 :=
  ![-v 1*v 2, ((F.jx-F.jz)*v 0*v 2 + F.jxz*((v 2)^2-(v 0)^2))/(F.jx+F.jz),v 0*v 1]

/-- This vector solves the unmodified inertia equation along all three frame axes. -/
theorem PlanarFrame.euler_solve (F : PlanarFrame P) (v : V3) :
    (normalInertia F.jx F.jz F.jxz) *ᵥ F.eulerCoordinates v =
    v ⨯₃ (normalInertia F.jx F.jz F.jxz *ᵥ v) := by
  have hn := F.sum_pos.ne'
  ext i; fin_cases i <;> simp [eulerCoordinates,normalInertia,mulVec,dotProduct,Fin.sum_univ_three,
    cross_apply] <;> field_simp [hn] <;> ring

/-- The two coordinate descriptions of the physical inertia action commute. -/
theorem PlanarFrame.inertia_action (F : PlanarFrame P) (w : V3) :
    F.Eᵀ *ᵥ (P.inertia *ᵥ w) = normalInertia F.jx F.jz F.jxz *ᵥ (F.Eᵀ *ᵥ w) := by
  rw [← F.inertia,← mulVec_mulVec,← mulVec_mulVec,mulVec_mulVec _ F.E F.Eᵀ,
    show F.E*F.Eᵀ=1 from (M2.rotation_transpose F.proper).1,one_mulVec]

/-- The physical inverse-inertia drift transforms into the explicit Euler expression. -/
theorem PlanarFrame.euler_coordinates (F : PlanarFrame P) (w : V3) :
    F.Eᵀ *ᵥ (P.inertia⁻¹ *ᵥ (w ⨯₃ (P.inertia *ᵥ w))) =
      F.eulerCoordinates (F.Eᵀ *ᵥ w) := by
  let d := F.eulerCoordinates (F.Eᵀ *ᵥ w)
  have eu : F.Eᵀ *ᵥ (w ⨯₃ (P.inertia *ᵥ w)) =
      (F.Eᵀ * P.inertia * F.E) *ᵥ d := by
    rw [rotation_cross (M2.rotation_transpose F.proper),F.inertia,F.inertia_action,
      show d = F.eulerCoordinates (F.Eᵀ *ᵥ w) from rfl,F.euler_solve]
  have recover (v : V3) : F.E *ᵥ (F.Eᵀ *ᵥ v) = v := by
    rw [mulVec_mulVec,show F.E*F.Eᵀ=1 from (M2.rotation_transpose F.proper).1,one_mulVec]
  have hs : w ⨯₃ (P.inertia *ᵥ w) = P.inertia *ᵥ (F.E *ᵥ d) := by
    rw [← mulVec_mulVec,← mulVec_mulVec] at eu
    exact (recover _).symm.trans ((congrArg (F.E *ᵥ ·) eu).trans (recover _))
  rw [hs,mulVec_mulVec _ P.inertia⁻¹ P.inertia,nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp
    P.inertia_pos.isUnit),one_mulVec,mulVec_mulVec,F.proper.1,one_mulVec]

/-- The actual quadratic force in the frame chosen from the mass plane. -/
theorem PlanarFrame.Q_coordinates (F : PlanarFrame P) (β : ℝ)
    (hMc : P.mass⁻¹ • (P.coupling * P.inertia) = β • hat P.axis) (w : V3) :
    let v := F.Eᵀ *ᵥ w
    F.Eᵀ *ᵥ Q P w =
      ![β*(F.δ*v 0*v 2 + F.ε*((v 0)^2-(v 2)^2)),0,-β*((v 0)^2+(v 1)^2)] := by
  dsimp only
  have ha : F.Eᵀ *ᵥ P.axis = e3 := by rw [←F.axis,mulVec_mulVec,F.proper.1,one_mulVec]
  rw [Q_skew P β hMc,mulVec_smul,mulVec_add,rotation_cross (M2.rotation_transpose F.proper),
    F.euler_coordinates,rotation_cross (M2.rotation_transpose F.proper),
    rotation_cross (M2.rotation_transpose F.proper),ha]
  generalize F.Eᵀ *ᵥ w = v
  have hn := F.sum_pos.ne'
  ext i; fin_cases i <;> simp [PlanarFrame.δ,PlanarFrame.ε,eulerCoordinates,e3,
    cross_apply] <;> field_simp [hn] <;> ring_nf <;> simp

/-- The shifted force in the body frame, including the scalar allocated thrust. -/
def bodyForce (F : PlanarFrame P) (β μ : ℝ) (v : V3) : V3 :=
  ![β*(F.δ*v 0*v 2 + F.ε*((v 0)^2-(v 2)^2)),0,μ-β*((v 0)^2+(v 1)^2)]

/-- A physical state and its raw rotor input obey the complete adapted shifted force equation. -/
theorem PlanarFrame.shifted_force (F : PlanarFrame P) (β : ℝ)
    (hMc : P.mass⁻¹ • (P.coupling * P.inertia) = β • hat P.axis) (x : State) (u : Four) :
    (P.rhs x u).1.2 - P.gravity + β • (x.2.1 *ᵥ
      (x.2.2 ⨯₃ (x.2.2 ⨯₃ P.axis) + (P.rhs x u).2.2 ⨯₃ P.axis)) =
    (x.2.1 * F.E) *ᵥ bodyForce F β (P.thrust u) (F.Eᵀ *ᵥ x.2.2) := by
  rw [shifted_force_Q P β hMc]
  have vec : P.thrust u • e3 + F.Eᵀ *ᵥ Q P x.2.2 =
      bodyForce F β (P.thrust u) (F.Eᵀ *ᵥ x.2.2) := by
    rw [F.Q_coordinates β hMc]; ext i; fin_cases i <;> simp [e3,bodyForce]; ring
  rw [← vec,← mulVec_mulVec,mulVec_add,mulVec_add,mulVec_smul,F.axis,mulVec_smul,
    mulVec_mulVec _ F.E F.Eᵀ,show F.E*F.Eᵀ=1 from (M2.rotation_transpose F.proper).1,one_mulVec]

/-- The normal velocity determines the transverse and thrust-axis angular components. -/
theorem PlanarFrame.normal_rate_components (F : PlanarFrame P) {R : Mat3} (hR : ProperRotation R) (w : V3) :
    let n' := R *ᵥ (w ⨯₃ (F.E *ᵥ e2))
    ((R*F.E) *ᵥ e3) ⬝ᵥ n' = (F.Eᵀ *ᵥ w) 0 ∧
      -(((R*F.E) *ᵥ e1) ⬝ᵥ n') = (F.Eᵀ *ᵥ w) 2 := by
  dsimp only
  have h : w ⨯₃ (F.E *ᵥ e2) = F.E *ᵥ ((F.Eᵀ *ᵥ w) ⨯₃ e2) := by
    rw [rotation_cross F.proper,mulVec_mulVec,show F.E*F.Eᵀ=1 from (M2.rotation_transpose F.proper).1,
      one_mulVec]
  rw [h,←mulVec_mulVec,←mulVec_mulVec,M2.rotation_dot hR,M2.rotation_dot hR,
    M2.rotation_dot F.proper,M2.rotation_dot F.proper]
  simp [e1,e2,e3,cross_apply]

end RigidBodyFlatness.M4
