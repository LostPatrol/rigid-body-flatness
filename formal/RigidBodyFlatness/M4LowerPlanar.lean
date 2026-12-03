/- The actual transverse coefficient identities force the planar cubic and its three fixed body planes. -/
module
public import RigidBodyFlatness.M4LowerCoefficients
public import RigidBodyFlatness.M4PlanarCoordinates
import Mathlib.Tactic

@[expose] public section
noncomputable section
open Matrix
open scoped Matrix.Norms.Elementwise
namespace RigidBodyFlatness.M4.Lower

/-- Pairing a moved vector is equivalent to reading the dual vector in the transposed frame. -/
theorem frame_dot (S : Mat3) (a v : V3) : (S *ᵥ a) ⬝ᵥ v = a ⬝ᵥ (S.transpose *ᵥ v) :=
  (dotProduct_comm _ _).trans (dotProduct_transpose_mulVec S a v).symm

/-- Combine the fourth- and squared-third-layer coefficients on the two plane-adapted rows. -/
theorem cubic_of_coefficients {P : Plant} (F : PlanarFrame P) (β : ℝ) (R : Mat3) (d v : V3)
    (p₁ : (R *ᵥ (F.E *ᵥ e1)) ⬝ᵥ v = 0)
    (p₂ : (R *ᵥ (F.E *ᵥ e2)) ⬝ᵥ v = 0)
    (k₁ : (R *ᵥ (d ⨯₃ (F.E *ᵥ e1))) ⬝ᵥ v =
      -binary (β*F.δ) (β*F.ε) ((F.E.transpose *ᵥ d) 0) ((F.E.transpose *ᵥ d) 2))
    (k₂ : (R *ᵥ (d ⨯₃ (F.E *ᵥ e2))) ⬝ᵥ v = 0) :
    let w := F.E.transpose *ᵥ d
    β*w 0 * (F.δ*w 0*w 2 + F.ε*((w 0)^2-(w 2)^2))=0 := by
  let w := F.E.transpose *ᵥ d
  let z := (R*F.E).transpose *ᵥ v
  have hh (e : V3) : d ⨯₃ (F.E *ᵥ e) = F.E *ᵥ (w ⨯₃ e) := by
    rw [rotation_cross F.proper,show F.E *ᵥ w = d from by
      dsimp [w]; rw [mulVec_mulVec,show F.E * F.Eᵀ = 1 from (M2.rotation_transpose F.proper).1,one_mulVec]]
  rw [mulVec_mulVec,frame_dot] at p₁ p₂
  rw [hh,mulVec_mulVec,frame_dot] at k₁ k₂
  have hz₀ : z 0 = 0 := by simpa [z,e1] using p₁
  have hz₁ : z 1 = 0 := by simpa [z,e2] using p₂
  change (w ⨯₃ e1) ⬝ᵥ z = -binary (β*F.δ) (β*F.ε) (w 0) (w 2) at k₁
  change (w ⨯₃ e2) ⬝ᵥ z = 0 at k₂
  simp [cross_apply,e1,e2,dotProduct,Fin.sum_univ_three,hz₀,hz₁,binary] at k₁ k₂
  have k₂' : w 0 * z 2 = 0 := mul_eq_zero.mpr k₂
  change β*w 0*(F.δ*w 0*w 2+F.ε*(w 0 ^2 - w 2 ^2))=0
  linear_combination (w 0)*k₁ + (w 1)*k₂'

/-- A positive pivot factorizes the real binary quadratic without dividing by epsilon. -/
def rootScale {P : Plant} (F : PlanarFrame P) : ℝ := F.δ + Real.sqrt (F.δ^2+4*F.ε^2)

/-- The positive root scale also covers a zero product of inertia. -/
theorem rootScale_pos {P : Plant} (F : PlanarFrame P) : 0 < rootScale F :=
  add_pos_of_pos_of_nonneg F.δ_pos (Real.sqrt_nonneg _)

/-- Each alternative body plane is prescribed once and is independent of the output jet. -/
def normals {P : Plant} (F : PlanarFrame P) : Fin 3 → V3 :=
  fun i => F.E *ᵥ (![e1, ![2*F.ε,0,rootScale F], ![rootScale F,0,-2*F.ε]] : Fin 3 → V3) i

/-- Each factor of the planar cubic has a nonzero body normal. -/
theorem normals_ne {P : Plant} (F : PlanarFrame P) (i : Fin 3) : normals F i ≠ 0 := by
  intro h
  have hh := congrArg (F.E.transpose.mulVec) h
  unfold normals at hh
  rw [mulVec_mulVec,F.proper.1,one_mulVec,mulVec_zero] at hh
  fin_cases i
  · have hx := congrFun hh 0; norm_num [e1] at hx
  · exact (rootScale_pos F).ne' (congrFun hh 2)
  · exact (rootScale_pos F).ne' (congrFun hh 0)

/-- The full real cubic zero set is contained in these three explicitly constructed planes,
including the epsilon-zero design and either sign of the nonzero coupling. -/
theorem plane_of_cubic {P : Plant} (F : PlanarFrame P) {β : ℝ} (hβ : β ≠ 0) (d : V3)
    (hc : let w := F.E.transpose *ᵥ d
          β*w 0*(F.δ*w 0*w 2 + F.ε*((w 0)^2-(w 2)^2))=0) :
    ∃ i, normals F i ⬝ᵥ d=0 := by
  let w := F.E.transpose *ᵥ d
  let A := rootScale F
  have hdisc : 0 ≤ F.δ^2+4*F.ε^2 := by positivity
  have disc := Real.sq_sqrt hdisc
  have hA : A*A-4*F.ε^2=2*F.δ*A := by dsimp [A,rootScale]; nlinarith
  change β*w 0*(F.δ*w 0*w 2+F.ε*((w 0)^2-(w 2)^2))=0 at hc
  rcases mul_eq_zero.mp hc with h | h
  · refine ⟨0,?_⟩
    change (F.E *ᵥ e1) ⬝ᵥ d=0
    rw [frame_dot]; simpa [w,e1] using (mul_eq_zero.mp h).resolve_left hβ
  have hf : (2*F.ε*w 0+A*w 2)*(A*w 0-2*F.ε*w 2)=0 := by
    linear_combination 2*A*h + w 0*w 2*hA
  rcases mul_eq_zero.mp hf with h | h
  · refine ⟨1,?_⟩; unfold normals; rw [frame_dot]
    change ![2*F.ε,0,A] ⬝ᵥ w=0
    simpa [dotProduct,Fin.sum_univ_three] using h
  · refine ⟨2,?_⟩; unfold normals; rw [frame_dot]
    change ![A,0,-2*F.ε] ⬝ᵥ w=0
    simpa [dotProduct,Fin.sum_univ_three,sub_eq_add_neg] using h

end RigidBodyFlatness.M4.Lower
