/- Kernel-checked all-orders rank deficiency and intrinsic singularity of the original analytic plant jet. -/
module
public import RigidBodyFlatness.M5AdjointMotion
public import RigidBodyFlatness.M5ChartRank
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace RigidBodyFlatness.M5
open Matrix Filter M3
open scoped Topology ContDiff Matrix.Norms.Elementwise

/-- A nonzero covector on the twelve physical variation coordinates annihilates every true raw input column. -/
def RankCertificate (P : Plant) (j : MotionJet) : Prop := ∃ A : Variation →ₗ[ℝ] ℝ,
  A ≠ 0 ∧ ∀ i k, A (varColumn P i k (motionPrefix k j.val))=0

/-- A column-annihilating covector obstructs the actual infinite span, without a truncation. -/
theorem RankCertificate.deficient {P : Plant} {j : MotionJet} (h : RankCertificate P j) : ¬ FullFormalRank P j := by
  obtain ⟨A,hn,ha⟩ := h
  intro full
  have hs : Submodule.span ℝ (Set.range fun p : ℕ × Fin 4 => varColumn P p.2 p.1 (motionPrefix p.1 j.val)) ≤ A.ker := by
    apply Submodule.span_le.mpr; rintro _ ⟨p,rfl⟩; exact ha _ _
  rw [show Submodule.span ℝ _ = ⊤ from full] at hs
  apply hn
  apply LinearMap.ext
  intro v
  exact hs (show v ∈ (⊤ : Submodule ℝ Variation) from Submodule.mem_top)

namespace Lift
variable {P : Plant} {μ : ℝ} {B : BodyArc P μ} (L : Lift B)

/-- The true time-dependent original jet, using derivatives of all four raw rotor histories. -/
def data (t : ℝ) : MotionData := ⟨t,L.x t,fun k => iteratedDeriv k L.u t⟩

/-- Differentiating any finite smooth raw observation along the analytic lift gives its original plantD. -/
theorem along_column : ∀ᶠ t in 𝓝 0, ∀ i k, HasDerivAt
    (fun s => varColumn P i k (motionPrefix k (L.data s)))
    (plantD P k (varColumn P i k) (motionPrefix (k+1) (L.data t))) t := by
  filter_upwards [L.regular,L.dynamics] with t ha hd
  have hu (k : ℕ) : AnalyticAt ℝ (iteratedDeriv k L.u) t := by
    induction k with
    | zero => simpa using ha.2
    | succ k ih => rw [iteratedDeriv_succ]; exact ih.deriv
  intro i k
  have hp : HasDerivAt (fun s => motionPrefix k (L.data s))
      ((1,P.rhs (L.x t) (L.u t)),fun j => iteratedDeriv (j.val+1) L.u t) t := by
    refine ((hasDerivAt_id t).prodMk hd.2).prodMk (hasDerivAt_pi.mpr fun j => ?_)
    rw [iteratedDeriv_succ]; exact (hu j.val).differentiableAt.hasDerivAt
  have h := ((smooth_varColumn P i k (L.data t)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t hp
  simpa only [plantD,motionPrefix,data,iteratedDeriv_zero,Function.comp_def] using! h

/-- Induction using the product rule annihilates every raw column, as an identity near the center at each order. -/
theorem all_columns (i : Fin 4) (k : ℕ) :
    ∀ᶠ t in 𝓝 0, L.row t (varColumn P i k (motionPrefix k (L.data t)))=0 := by
  induction k with
  | zero => filter_upwards [L.row_input] with t h; exact h (Pi.single i 1)
  | succ k ih =>
    filter_upwards [eventually_eventually_nhds.mpr ih,L.along_column,L.row_deriv] with t vanish hd hrow
    have hh := hrow _ _ (hd i k)
    have he : (fun s => L.row s (varColumn P i k (motionPrefix k (L.data s)))) =ᶠ[𝓝 t] fun _ => 0 := vanish
    have hz := (hh.congr_of_eventuallyEq he.symm).unique
      (hasDerivAt_const t (0 : ℝ))
    change L.row t (_ - P.varDrift (L.x t) (L.u t) _) = 0 at hz
    change L.row t (P.varDrift (L.x t) ((L.data t).rotor 0) (varColumn P i k (motionPrefix k (L.data t))) -
      plantD P k (varColumn P i k) (motionPrefix (k+1) (L.data t))) = 0
    rw [show (L.data t).rotor 0 = L.u t by simp [data],map_sub]
    exact sub_eq_zero.mpr (sub_eq_zero.mp ((map_sub _ _ _).symm.trans hz)).symm

/-- The survivor is the actual initial row of the constructed motion, with all four infinite column sequences. -/
theorem rank_certificate : RankCertificate P L.jet :=
  ⟨L.row 0,L.row_nonzero,fun i k => (L.all_columns i k).self_of_nhds⟩

end Lift

/-- The common physical construction realizes the prescribed signed thrust and supplies a reusable rank certificate. -/
theorem BodyArc.singular_witness {P : Plant} {μ : ℝ} (B : BodyArc P μ) :
    ∃ j : MotionJet, centerThrust P j=μ ∧ AnalyticAtJet P j ∧ RankCertificate P j ∧ ¬ FlatAt P j := by
  obtain ⟨L⟩ := B.lift
  exact ⟨L.jet,L.thrust_zero,L.analytic,L.rank_certificate,
    fun hf => L.rank_certificate.deficient (flat_fullFormalRank P L.jet hf)⟩

end RigidBodyFlatness.M5
