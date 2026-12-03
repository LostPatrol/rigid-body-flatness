/- Both degenerate zero-axial cases construct an analytic body solution for the prescribed positive thrust. -/
module
public import RigidBodyFlatness.M5DegBoundary
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace RigidBodyFlatness.M5.Degenerate
open Matrix
open scoped Matrix.Norms.Elementwise

/-- Any nonzero raw transverse coupling supplies an actual horizontal frame. -/
theorem plane_of_coupling (P : Plant) (hM : Mc P≠0) : Nonempty (Plane P) := by
  obtain ⟨v,hv⟩ : ∃ v : V3, Mc P *ᵥ v ≠ 0 := by
    by_contra! z; exact hM (by ext i j; simpa using congrFun (z (Pi.single j 1)) i)
  exact ⟨Plane.aligned (Mc P *ᵥ v) hv ((dotProduct_comm _ _).trans (axis_Mc P _))⟩

/-- Nonzero raw coupling stays nonzero after multiplying by the positive inertia and dividing by mass. -/
theorem Mc_ne_zero {P : Plant} (hc : P.coupling≠0) : Mc P≠0 := by
  intro e
  have h : P.coupling * P.inertia=0 := (smul_eq_zero.mp e).resolve_left (inv_ne_zero P.mass_pos.ne')
  have z := congrArg (· * P.inertia⁻¹) h
  exact hc (by simpa [Matrix.mul_assoc,mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp P.inertia_pos.isUnit)] using z)

/-- At the sharp physical inertia boundary the computed symmetric traceless transverse map has a positive
signed force and the constant-angular-velocity affine-axis construction realizes the desired multiplier. -/
theorem zero_mixed_arc (P : Plant) (hp : P.massMoment.PosSemidef) (hM : Mc P≠0)
    (hz : M4.Q P P.axis=0) (hm : ∀ n : V3, n ⬝ᵥ P.axis=0 → hess P n *ᵥ P.axis=0)
    {μ : ℝ} (hμ : 0<μ) : Nonempty (BodyArc P μ) := by
  obtain ⟨F⟩ := plane_of_coupling P hM
  obtain ⟨ma,anti,sq⟩ := boundary_action P hp hM hz hm
  obtain ⟨n,hn,pos⟩ := positive_turn P F hM ma anti
  have non : n≠0 := by intro e; simp [e] at pos
  have th : (P.axis ⨯₃ n) ⬝ᵥ P.axis=0 := (dotProduct_comm _ _).trans (dot_self_cross _ _)
  apply affine_positive_arc P hμ non hn (h:=0)
  · simp [affineVector,cubic_rate sq hn th,hz]
  · simpa [affineVector,axial_rate sq hn,hz] using pos

/-- Case II from its original degenerate Hessian, physical inertia, and raw plant parameters. -/
theorem caseII (P : Plant) (hp : P.massMoment.PosSemidef) (hc : P.coupling≠0)
    (deg : TangentDegenerate P) (hz : M4.Q P P.axis=0) {μ : ℝ} (hμ : 0<μ) : Nonempty (BodyArc P μ) := by
  have hM := Mc_ne_zero hc
  obtain ⟨F⟩ := plane_of_coupling P hM
  obtain ⟨k,mix⟩ := caseII_mixed P F deg hz
  by_cases h : k=0
  · exact zero_mixed_arc P hp hM hz (fun n hn => by simpa [h] using mix n hn) hμ
  · exact axis_slope_arc P F h hz mix μ

end RigidBodyFlatness.M5.Degenerate
