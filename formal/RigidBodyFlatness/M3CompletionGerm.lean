/- Specialization of S1 to finite smooth physical and free jet observables. -/
module
public import RigidBodyFlatness.M3Completion
public import RigidBodyFlatness.M3Spaces
import Mathlib.Tactic

@[expose] public section
noncomputable section
open Matrix Filter
open scoped ContDiff Topology
namespace RigidBodyFlatness.M3Completion

variable {J E n μ : Type*} [TopologicalSpace J] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Fintype n] [Fintype μ] [DecidableEq n] [DecidableEq μ]
variable (G : M3.Geometry J E) (j : J)

/-- Evaluation of a finite smooth germ is an algebra homomorphism fixing real constants. -/
def germCenter : G.observables j →ₐ[ℝ] ℝ where
  toRingHom := G.eval j
  commutes' _ := rfl

/-- The physical time coordinate is centered once, at the supplied reference. -/
def germTime (c : E →L[ℝ] ℝ) : G.observables j :=
  G.ofRep j (n:=0) (fun z => c z.1 - c (G.base j)) (.of_forall fun _ => by fun_prop)

/-- The centered time observable has zero reference value. -/
theorem germTime_zero (c : E →L[ℝ] ℝ) : germCenter G j (germTime G j c) = 0 := by
  change c (G.base j) - c (G.base j) = 0
  exact sub_self _

/-- The actual probe differentiates the chosen physical clock with unit speed. -/
theorem germTime_one (c : E →L[ℝ] ℝ) (hc : ∀ (z : E × Four), c (G.field z) = 1) :
    G.D j (germTime G j c) = 1 := by
  apply Subtype.ext
  apply Germ.coe_eq.mpr
  refine .of_forall fun x => ?_
  change deriv (fun t => c (G.base (G.probe x t)) - c (G.base j)) 0 = 1
  rw [← hc (G.base x, G.input x 0)]
  exact ((c.hasFDerivAt.comp_hasDerivAt 0 (G.base_deriv x)).sub_const _).deriv

/-- On either actual jet geometry, a full finite minor at the center gives both directions
of the completed reduced subsystem on finite smooth germs. -/
def completionGerm (c : E →L[ℝ] ℝ) (hc : ∀ (z : E × Four), c (G.field z) = 1)
    (A : Matrix n n (G.observables j)) (B : Matrix n μ (G.observables j))
    (K : ℕ) (s : n ↪ Slot K μ)
    (hs : G.eval j ((chainMatrix (G.D j) A B K).submatrix id s).det ≠ 0)
    (f : G.observables j → n → G.observables j) :
    {p : ((n → G.observables j) × (μ → G.observables j)) × G.observables j //
      plantOperator (G.D j) A B p.1 = f p.2} ≃ (μ → G.observables j) × G.observables j :=
  completionAt (G.D j) A B (germCenter G j) (germTime G j c) (germTime_zero G j c)
    (germTime_one G j c hc) (fun _ h => G.unit_of_eval j h) K s hs f

end RigidBodyFlatness.M3Completion
