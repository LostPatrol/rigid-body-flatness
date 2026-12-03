/- Physical planar couplings, constant-attitude motion jets, and a witness on every signed thrust slice. -/
module
public import RigidBodyFlatness.ParallelOrder
public import RigidBodyFlatness.M2Allocation
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace RigidBodyFlatness.M4
open Matrix
open scoped Matrix.Norms.Elementwise

/-- Local design for a planar mass distribution with the specified nonzero antisymmetric coupling. -/
def Planar (P : Plant) (β : ℝ) : Prop :=
  P.massMoment.rank = 2 ∧ P.axis ∈ Set.range P.massMoment.mulVec ∧
    P.mass⁻¹ • (P.coupling * P.inertia) = β • hat P.axis ∧ β ≠ 0

/-- At a constant-attitude jet the angular velocity and the entire torque jet vanish.
The thrust history is arbitrary in the torque kernel. -/
def ConstantAttitude (P : Plant) (j : MotionJet) : Prop :=
  j.val.state.2.2 = 0 ∧ ∀ k, P.moment.mulVec (j.val.rotor k) = 0

/-- Realize a signed center thrust by raw torque-free rotors, with identity attitude. -/
def constantWitness (P : Plant) (μ : ℝ) : MotionJet :=
  ⟨⟨0, ((0,0),(1,0)), fun k => if k = 0 then (M2.controlEquiv P).symm (μ,0) else 0⟩,
   by simp [ProperRotation]⟩

/-- The slice witness uses the prescribed signed thrust and satisfies constant attitude to all orders. -/
theorem constantWitness_spec (P : Plant) (μ : ℝ) :
    centerThrust P (constantWitness P μ) = μ ∧ ConstantAttitude P (constantWitness P μ) := by
  have ha := (M2.controlEquiv P).apply_symm_apply (μ,0)
  have ht : P.thrust ((M2.controlEquiv P).symm (μ,0)) = μ := congrArg Prod.fst ha
  have hm : P.moment.mulVec ((M2.controlEquiv P).symm (μ,0)) = 0 := congrArg Prod.snd ha
  refine ⟨?_,rfl,fun k => ?_⟩
  · simpa [centerThrust,constantWitness] using ht
  · by_cases h : k = 0
    · simpa [constantWitness,h] using hm
    · simp [constantWitness,h]

/-- A geometric design supplies a nonzero local planar coupling for any signed guaranteed side. -/
theorem geometric_planar {P : Plant} {μ : ℝ} (h : Geometric P μ) :
    ∃ β : ℝ, Planar P β ∧ β * μ < 0 := by
  obtain ⟨hr,ha,_,β,hM,hs⟩ := h
  exact ⟨β,⟨hr,ha,hM,left_ne_zero_of_mul (ne_of_lt hs)⟩,hs⟩

end RigidBodyFlatness.M4
