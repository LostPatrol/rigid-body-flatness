/- Analytic physical body arcs for the zero-column, zero-null-force branch of round9 §5.2. -/
module
public import RigidBodyFlatness.M5AnalyticCircleInertia
import RigidBodyFlatness.M5DegCircle
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace RigidBodyFlatness.M5.Degenerate
open Matrix
open scoped Matrix.Norms.Elementwise

/-- Even the last semidefinite horizontal branch attains every prescribed positive thrust. -/
theorem caseIII_zero_rho_column (P : Plant) (L : V3) (S : SquareAt P L) (hL : L ⬝ᵥ P.axis=0)
    (hd : M4.Q P P.axis≠0) (hc : Mc P *ᵥ P.axis=0)
    (hn : ∀ n : V3, n ⬝ᵥ n=1 → n ⬝ᵥ P.axis=0 → hess P n *ᵥ (n-(L ⬝ᵥ n) • P.axis)=0)
    (neg : ∀ n : V3, n ⬝ᵥ n=1 → n ⬝ᵥ P.axis=0 → (P.axis ⨯₃ n) ⬝ᵥ (Mc P *ᵥ n)≤0)
    {μ : ℝ} (hμ : 0<μ) : Nonempty (BodyArc P μ) := by
  obtain ⟨F,l,align⟩ : ∃ (F : Plane P) (l : ℝ), l • F.i=L := by
    by_cases hz : L=0
    · have dh : M4.Q P P.axis ⬝ᵥ P.axis=0 := by rw [dotProduct_comm,longitudinal,dot_self_cross,neg_zero]
      exact ⟨Plane.aligned _ hd dh,0,by rw [zero_smul,hz]⟩
    · exact ⟨Plane.aligned _ hz hL,M2.length3 L,Plane.aligned_value hz hL⟩
  subst L
  obtain ⟨d,hdn,hln,da,ia,ja,ma⟩ := F.exceptional_samples l S hd hc hn
  obtain ⟨mij,mji⟩ := F.exceptional_columns hdn hd hc ia ja ma
  obtain ⟨x,y,hu,hr,hp⟩ := last_direction (mul_ne_zero (neg_ne_zero.mpr hdn) hln)
  have ji : F.j ⬝ᵥ F.i=0 := (dotProduct_comm _ _).trans F.ij_zero
  have unit (x y : ℝ) : F.dir x y ⬝ᵥ F.dir x y=x^2+y^2 := by
    simp only [Plane.dir,add_dotProduct,smul_dotProduct,dotProduct_add,dotProduct_smul,smul_eq_mul,
      F.unit,F.j_unit,F.ij_zero,ji,mul_zero,mul_one,add_zero,zero_add]; ring
  have ddir (x y : ℝ) : F.dir x y ⬝ᵥ M4.Q P P.axis=d*y := by
    simp only [da,Plane.dir,dotProduct_smul,add_dotProduct,smul_dotProduct,smul_eq_mul,F.ij_zero,
      F.j_unit,mul_zero,mul_one,zero_add]
  have ldir (x y : ℝ) : (l • F.i) ⬝ᵥ F.dir x y=l*x := by
    simp only [Plane.dir,smul_dotProduct,dotProduct_add,dotProduct_smul,smul_eq_mul,F.unit,
      F.ij_zero,mul_one,mul_zero,add_zero]
    exact mul_comm _ _
  have moment (x y : ℝ) : (P.axis ⨯₃ F.dir x y) ⬝ᵥ (Mc P *ᵥ F.dir x y)=
      x*y*(F.j ⬝ᵥ (Mc P *ᵥ F.j)-F.i ⬝ᵥ (Mc P *ᵥ F.i)) := by
    rw [F.turn_dir]
    simp only [Plane.dir,mulVec_add,mulVec_smul,add_dotProduct,smul_dotProduct,dotProduct_add,
      dotProduct_smul,smul_eq_mul,mij,mji,mul_zero,zero_add,add_zero]; ring
  have up : F.dir x y ⬝ᵥ F.dir x y=1 := (unit x y).trans hu
  have um : F.dir x (-y) ⬝ᵥ F.dir x (-y)=1 := by rw [unit,neg_sq,hu]
  have bound := neg _ up (F.dir_horizontal x y)
  have opposite := neg _ um (F.dir_horizontal x (-y))
  rw [moment] at bound opposite
  have m0 : (P.axis ⨯₃ F.dir x y) ⬝ᵥ (Mc P *ᵥ F.dir x y)=0 := by rw [moment]; linarith
  have nz : F.dir x y≠0 := by intro eqn; simp [eqn] at up
  apply affine_positive_arc P hμ nz (F.dir_horizontal x y) (h:=0)
  · simp only [affineVector,one_pow,one_smul,zero_mul,zero_smul,sub_zero]
    rw [cubic_rate S (F.dir_horizontal _ _) (by rw [F.turn_dir]; exact F.dir_horizontal _ _),
      F.turn_dir,ddir,ldir,ddir,ldir]
    linear_combination d*l^2*x*hr
  · simp only [affineVector,one_pow,one_smul,zero_mul,zero_smul,sub_zero]
    rw [axial_rate S (F.dir_horizontal _ _),m0,ddir,ldir]
    nlinarith only [hp]

end RigidBodyFlatness.M5.Degenerate
