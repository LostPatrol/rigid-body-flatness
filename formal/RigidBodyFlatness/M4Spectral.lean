/- Derive the signed-side inertia inequality in an adapted frame from the two physical in-plane moments. -/
module
public import RigidBodyFlatness.M4PlanarFrame
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace RigidBodyFlatness.M4
open Matrix
open scoped Matrix.Norms.Elementwise

/-- Trace and determinant of the symmetric two-dimensional block in an orthonormal eigenbasis. -/
private theorem binary_spectrum {A C D l h x y s t : ℝ} (hv : x^2+y^2=1)
    (hw : s^2+t^2=1) (hp : x*s+y*t=0)
    (v₁ : A*x+C*y=l*x) (v₂ : C*x+D*y=l*y)
    (w₁ : A*s+C*t=h*s) (w₂ : C*s+D*t=h*t) :
    A+D=l+h ∧ A*D-C^2=l*h := by
  have hu : x*t-y*s ≠ 0 := by
    have hd : (x*t-y*s)^2 = (x^2+y^2)*(s^2+t^2)-(x*s+y*t)^2 := by ring
    rw [hv,hw,hp] at hd
    intro hz
    norm_num [hz] at hd
  have htrace : (x*t-y*s)*(A+D-l-h)=0 := by linear_combination t*v₁-s*v₂-y*w₁+x*w₂
  have ht := (mul_eq_zero.mp htrace).resolve_left hu
  have e₁ : x*(A*D-C^2-l*(A+D)+l^2)=0 := by linear_combination (D-l)*v₁-C*v₂
  have e₂ : y*(A*D-C^2-l*(A+D)+l^2)=0 := by linear_combination (A-l)*v₂-C*v₁
  have e : A*D-C^2-l*(A+D)+l^2=0 := by
    by_cases hx : x = 0
    · exact (mul_eq_zero.mp e₂).resolve_left (by intro hy; norm_num [hx,hy] at hv)
    · exact (mul_eq_zero.mp e₁).resolve_left hx
  constructor
  · linarith
  · linear_combination e + l*ht

namespace PlanarFrame
variable {P : Plant} (F : PlanarFrame P)

/-- Orthogonal change of frame resolves the body mass plane as the first and third coordinate axes. -/
private theorem plane_middle {w : V3} (hw : w ∈ Set.range P.massMoment.mulVec) :
    (F.Eᵀ *ᵥ w) 1 = 0 := by
  obtain ⟨v,rfl⟩ := hw
  have hSt : P.massMomentᵀ = P.massMoment := by
    simp [Plant.massMoment, P.inertia_pos.isHermitian.isSymm.eq]
  have hz : e2 ⬝ᵥ (F.Eᵀ *ᵥ (P.massMoment *ᵥ v)) = 0 := by
    rw [dotProduct_transpose_mulVec, dotProduct_comm]
    conv_lhs => rhs; rw [← hSt]
    rw [dotProduct_transpose_mulVec, F.normal,dotProduct_zero]
  simpa [e2] using hz

/-- Orthogonality, the two eigenvalue equations, and the normal form determine both spectral invariants. -/
theorem spectral_invariants {lo hi : ℝ} (hm : P.PlaneMoments lo hi) :
    F.jx + F.jz = lo + hi ∧ F.jx * F.jz - F.jxz^2 = lo * hi := by
  obtain ⟨_,_,v,w,hv,hw,vv,ww,vw,ev,ew⟩ := hm
  let x := F.Eᵀ *ᵥ v
  let s := F.Eᵀ *ᵥ w
  have unit := mul_eq_one_comm.mp F.proper.1
  have hrot : ProperRotation F.Eᵀ := ⟨by simpa using unit,by rw [det_transpose,F.proper.2]⟩
  have hx : x 1=0 := F.plane_middle hv
  have hs : s 1=0 := F.plane_middle hw
  have pair (u z : V3) : (F.Eᵀ *ᵥ u) ⬝ᵥ (F.Eᵀ *ᵥ z) = u ⬝ᵥ z := M2.rotation_dot hrot _ _
  have evec {u : V3} {m : ℝ} (he : P.inertia *ᵥ u = m • u) :
      normalInertia F.jx F.jz F.jxz *ᵥ (F.Eᵀ *ᵥ u) = m • (F.Eᵀ *ᵥ u) := by
    rw [← F.inertia, ← mulVec_mulVec, ← mulVec_mulVec, mulVec_mulVec u F.E F.Eᵀ, unit, one_mulVec,he,mulVec_smul]
  have hvv : x ⬝ᵥ x = 1 := (pair v v).trans vv
  have hww : s ⬝ᵥ s = 1 := (pair w w).trans ww
  have hvw : x ⬝ᵥ s = 0 := (pair v w).trans vw
  have eqv : normalInertia F.jx F.jz F.jxz *ᵥ x = lo • x := evec ev
  have eqw : normalInertia F.jx F.jz F.jxz *ᵥ s = hi • s := evec ew
  apply binary_spectrum (x := x 0) (y := x 2) (s := s 0) (t := s 2)
  · simpa [dotProduct,Fin.sum_univ_three,hx,pow_two] using hvv
  · simpa [dotProduct,Fin.sum_univ_three,hs,pow_two] using hww
  · simpa [dotProduct,Fin.sum_univ_three,hx] using hvw
  · simpa [normalInertia,mulVec,dotProduct,Fin.sum_univ_three] using congrFun eqv 0
  · simpa [normalInertia,mulVec,dotProduct,Fin.sum_univ_three] using congrFun eqv 2
  · simpa [normalInertia,mulVec,dotProduct,Fin.sum_univ_three] using congrFun eqw 0
  · simpa [normalInertia,mulVec,dotProduct,Fin.sum_univ_three] using congrFun eqw 2

/-- The original axial inertia is the third diagonal entry of the physical normal form. -/
theorem axial_inertia : P.axis ⬝ᵥ (P.inertia *ᵥ P.axis) = F.jz := by
  rw [← F.axis]
  have e : e3 ⬝ᵥ (F.Eᵀ *ᵥ (P.inertia *ᵥ (F.E *ᵥ e3))) = F.jz := by
    rw [mulVec_mulVec,mulVec_mulVec,F.inertia]
    simp [e3,normalInertia]
  rw [dotProduct_transpose_mulVec,dotProduct_comm] at e
  exact e

/-- The invariant harmonic-mean inequality supplies exactly the body-coordinate determinant sign. -/
theorem spectral_ineq {lo hi : ℝ} (hm : P.PlaneMoments lo hi)
    (ha : P.axis ⬝ᵥ (P.inertia *ᵥ P.axis) ≤ 2 * lo * hi / (lo+hi)) :
    2*F.jxz^2 ≤ F.jz*(F.jx-F.jz) := by
  obtain ⟨ht,hp⟩ := F.spectral_invariants hm
  rw [F.axial_inertia,← ht,le_div_iff₀ F.sum_pos] at ha
  nlinarith

end PlanarFrame
end RigidBodyFlatness.M4
