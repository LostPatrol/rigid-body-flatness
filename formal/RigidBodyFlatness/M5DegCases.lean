/- Exhaustive physical stationarity witnesses at everywhere-degenerate tangent Hessians. -/
module
public import RigidBodyFlatness.M5DegCaseII
public import RigidBodyFlatness.M5DegEllZero
public import RigidBodyFlatness.M5AnalyticCircle
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace RigidBodyFlatness.M5.Degenerate
open Matrix
open scoped Matrix.Norms.Elementwise

/-- Each everywhere-degenerate physical Hessian with nonzero axial quadratic has an analytic
constrained motion of any prescribed positive thrust, including the zero axial-coupling column. -/
theorem caseIII (P : Plant) (deg : TangentDegenerate P) (hd : M4.Q P P.axis≠0) {μ : ℝ} (hμ : 0<μ) :
    Nonempty (BodyArc P μ) := by
  obtain ⟨L,hL,S⟩ := square_from_plant P deg hd
  by_cases hρ : ∀ n : V3, n ⬝ᵥ n=1 → n ⬝ᵥ P.axis=0 → rho P L n=0
  · by_cases Lz : L=0
    · subst L
      exact zero_shift_original_arc S hd hρ hμ
    by_cases pos : ∃ n : V3, n ⬝ᵥ n=1 ∧ n ⬝ᵥ P.axis=0 ∧
        0 < (P.axis ⨯₃ n) ⬝ᵥ (Mc P *ᵥ nullVec L n P.axis)
    · obtain ⟨n,nu,nh,hn⟩ := pos
      exact positive_null_arc P S nu nh hρ hn hμ
    · by_cases hc : Mc P *ᵥ P.axis=0
      · apply caseIII_zero_rho_column P L S hL hd hc _ _ hμ
        · intro n nu nh; rw [← show nullVec L n P.axis=n-(L ⬝ᵥ n) • P.axis from rfl,
            square_null_force S nu nh,hρ n nu nh,zero_smul]
        · intro n nu nh; apply le_of_not_gt; intro hg
          exact pos ⟨n,nu,nh,by simpa [nullVec,mulVec_sub,mulVec_smul,hc] using hg⟩
      · exact axial_coupling_arc S hc hμ
  · push Not at hρ
    obtain ⟨n,nu,nh,hr⟩ := hρ
    exact nonzero_rho_arc P S nu nh hr μ

end RigidBodyFlatness.M5.Degenerate
