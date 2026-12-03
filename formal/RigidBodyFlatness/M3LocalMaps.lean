/- Finite dependence and continuity of the prolonged raw maps before their domains are restricted. -/
module
public import RigidBodyFlatness.M3Spaces
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace RigidBodyFlatness.M3
open Filter Set Prolongation Topology
open scoped Topology ContDiff Matrix.Norms.Elementwise

/-- At one point the complete finite inverse must satisfy the original state equation and both
zeroth-order substitutions are tested on their respective sides. -/
def SourceCheck (M : ChartMaps) (P : Plant) (z : MotionJet) : Prop :=
  ContDiffAt ℝ ∞ M.forward (motionPrefix M.forwardLevel z.val) ∧
  M.inverse (freePrefix M.inverseLevel (M.toOutput P z.val)) = (z.val.state,z.val.rotor 0)

/-- Local target checks before a common pair of invariant open cylinders has been chosen. -/
def TargetCheck (M : ChartMaps) (P : Plant) (y : OutputJet) : Prop :=
  ContDiffAt ℝ ∞ M.inverse (freePrefix M.inverseLevel y) ∧ ProperRotation (M.toMotion y).state.2.1 ∧
  freeD M.inverseLevel (fun z => (M.inverse z).1) (freePrefix (M.inverseLevel+1) y) =
    P.rhs (M.toMotion y).state ((M.toMotion y).rotor 0) ∧
  M.forward (motionPrefix M.forwardLevel (M.toMotion y)) = y.2 0

/-- Equality at a higher raw prefix implies equality of every smaller prefix. -/
theorem motionPrefix_eq_of_le {m n : ℕ} (h : m ≤ n) {z w : MotionData}
    (eq : motionPrefix n z = motionPrefix n w) : motionPrefix m z = motionPrefix m w := by
  exact congrArg (fun q : MotionLevel n => (q.1, fun i : Fin (m+1) => q.2 ⟨i,by omega⟩)) eq

/-- Equality at a higher free prefix implies equality of every smaller prefix. -/
theorem freePrefix_eq_of_le {m n : ℕ} (h : m ≤ n) {z w : OutputJet}
    (eq : freePrefix n z = freePrefix n w) : freePrefix m z = freePrefix m w := by
  exact congrArg (fun q : FreeLevel n => (q.1, fun i : Fin (m+1) => q.2 ⟨i,by omega⟩)) eq

/-- The first k output derivatives depend only on the forward order plus k raw derivatives. -/
theorem forward_prefix_congr (M : ChartMaps) (P : Plant) (k : ℕ) {z w : MotionData}
    (h : motionPrefix (M.forwardLevel+k) z = motionPrefix (M.forwardLevel+k) w) :
    freePrefix k (M.toOutput P z) = freePrefix k (M.toOutput P w) := by
  refine Prod.ext (congrArg (fun q => q.1.1) h) (funext fun i => ?_)
  exact congrArg (plantIter P M.forwardLevel M.forward i.val)
    (motionPrefix_eq_of_le (by omega) h)

/-- The first k reconstructed raw derivatives depend only on the inverse order plus k output derivatives. -/
theorem inverse_prefix_congr (M : ChartMaps) (k : ℕ) {z w : OutputJet}
    (h : freePrefix (M.inverseLevel+k) z = freePrefix (M.inverseLevel+k) w) :
    motionPrefix k (M.toMotion z) = motionPrefix k (M.toMotion w) := by
  have ht : z.1 = w.1 := congrArg (fun q : FreeLevel (M.inverseLevel+k) => q.1) h
  refine Prod.ext (Prod.ext ht ?_) (funext fun i => ?_)
  · exact congrArg (fun q => (M.inverse q).1) (freePrefix_eq_of_le (by omega) h)
  · exact congrArg (freeIter M.inverseLevel (fun q => (M.inverse q).2) i.val)
      (freePrefix_eq_of_le (by omega) h)

/-- The prolonged output varies continuously in the physical product topology at a smooth point. -/
theorem forward_continuousAt (M : ChartMaps) (P : Plant) (z : MotionJet)
    (h : ContDiffAt ℝ ∞ M.forward (motionPrefix M.forwardLevel z.val)) :
    ContinuousAt (fun w : MotionJet => M.toOutput P w.val) z := by
  have hb := (plantGeometry P).base_cont.fst
  apply hb.continuousAt.prodMk
  apply continuousAt_pi.mpr
  intro k
  change ContinuousAt (plantIter P M.forwardLevel M.forward k ∘ (plantGeometry P).pref (M.forwardLevel+k)) z
  exact ContinuousAt.comp (f := (plantGeometry P).pref (M.forwardLevel+k)) (x := z)
    (smooth_plantIter P _ _ z.val h k).continuousAt ((plantGeometry P).continuous_pref _).continuousAt

/-- While all reconstructed jets are ambient data, their prolongation is continuous at every smooth inverse point. -/
theorem inverse_continuousAt (M : ChartMaps) (y : OutputJet)
    (h : ContDiffAt ℝ ∞ M.inverse (freePrefix M.inverseLevel y)) : ContinuousAt M.toMotion y := by
  apply coordinates_inducing.continuousAt_iff.mpr
  have hx := h.fst.continuousAt.comp (freeGeometry.continuous_pref _).continuousAt
  apply (continuous_fst.continuousAt.prodMk hx).prodMk
  exact continuousAt_pi.mpr fun k => ((smooth_freeIter _ _ y h.snd k).continuousAt.comp
    (freeGeometry.continuous_pref _).continuousAt)

/-- In any raw neighborhood where reconstruction is physical, it defines the continuous subtype map. -/
theorem physicalize_tends {M : ChartMaps} {y : OutputJet} {j : MotionJet}
    (hs : ContDiffAt ℝ ∞ M.inverse (freePrefix M.inverseLevel y))
    (hp : ∀ᶠ z in 𝓝 y, ProperRotation (M.toMotion z).state.2.1) :
    Tendsto (fun z => physicalize j (M.toMotion z)) (𝓝 y) (𝓝 (physicalize j (M.toMotion y))) := by
  apply tendsto_subtype_rng.mpr
  rw [physicalize_val j hp.self_of_nhds]
  exact (inverse_continuousAt M y hs).tendsto.congr' (hp.mono fun z hz => (physicalize_val j hz).symm)

/-- Replace only the two domains, retaining both representatives and their physical prolongations. -/
def localMaps (M : ChartMaps) (U : Cylinder MotionLevel) (V : Cylinder FreeLevel) : ChartMaps :=
  {M with source := U, target := V}

end RigidBodyFlatness.M3
