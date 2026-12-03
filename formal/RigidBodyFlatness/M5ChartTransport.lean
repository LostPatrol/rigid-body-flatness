/- Transport of the raw time-varying controllability columns through any genuine local flat chart. -/
module
public import RigidBodyFlatness.M5ChartColumns
public import RigidBodyFlatness.M3RankColumns
public import RigidBodyFlatness.M4RestEquation
import all RigidBodyFlatness.M3Linearization
import all RigidBodyFlatness.AttitudePatch
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace RigidBodyFlatness.M5
open Matrix Filter M3 M3.Necessary
open scoped Topology ContDiff Matrix.Norms.Elementwise

/-- Complete original Jacobian with the ambient state and four unmodified raw inputs. -/
def rawJac (P : Plant) (z : State × Four) : (State × Four) →L[ℝ] State :=
  fderiv ℝ (fun t : State × Four => P.rhs t.1 t.2) z

/-- Partial Jacobian of the original plant with all four inputs held fixed. -/
def driftJac (P : Plant) (z : State × Four) : State →L[ℝ] State :=
  (rawJac P z).comp (ContinuousLinearMap.inl ℝ State Four)

/-- Differentiating a smooth finite-dimensional map in an observable direction preserves finite arity. -/
theorem jac_observable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {y : OutputJet} {s v : OutputJet → E}
    {f : E → F} (hf : ContDiff ℝ ∞ f) (hs : Observable y s) (hv : Observable y v) :
    Observable y (fun z => fderiv ℝ f (s z) (v z)) :=
  ((hs.map _ (hf.fderiv_right (m := ∞) (by simp))).pair hv).map
    (fun t => t.1 t.2) (contDiff_fst.clm_apply contDiff_snd)

/-- Hat takes the zero body direction to the zero ambient matrix. -/
theorem hat_zero : hat 0 = 0 := by ext i k; fin_cases i <;> fin_cases k <;> simp [hat]

/-- The ambient raw Jacobian on an arbitrary input equals the embedded body input column. -/
theorem inputJac_action (P : Plant) (x : State) (u du : Four) :
    rawJac P (x,u) (0,du) = tangentState x (P.varInput x du) := by
  have h := variational_rhs_fderiv P x u 0 du
  have hz : tangentState x 0 = 0 := by simp [tangentState,hat_zero]
  rw [hz] at h
  simpa [rawJac,tangentState,tangentRate,Plant.varDrift,Plant.varInput,hat_zero] using h

/-- The embedded column at a free output of the actual inverse chart. -/
def chartCol {P : Plant} {j : MotionJet} (C : FlatChart P j) (k : ℕ) (i : Fin 4) (y : OutputJet) :=
  let m := C.toChartMaps.toMotion y
  tangentState m.state (varColumn P i k (motionPrefix k m))

/-- The correction from differentiating the moving attitude frame cancels against that in the ambient drift. -/
theorem chartCol_shift {P : Plant} {j : MotionJet} (C : FlatChart P j) {y : OutputJet}
    (hy : C.target.onOutput y) (k : ℕ) (i : Fin 4) :
    (fun z => driftJac P ((C.toChartMaps.toMotion z).state,(C.toChartMaps.toMotion z).rotor 0)
      (chartCol C k i z) - total (chartCol C k i) z) =ᶠ[𝓝 y] chartCol C (k+1) i := by
  filter_upwards [M4.Lower.target_mem C hy] with z hz
  let m := C.toChartMaps.toMotion z
  let v := varColumn P i k (motionPrefix k m)
  let dv := plantD P k (varColumn P i k) (motionPrefix (k+1) m)
  have γ := (timeLine_curve z).toMotion P C.toChartMaps (C.inverse_smooth z hz) (C.dynamics z hz)
  have hv := γ.deriv k (varColumn P i k) ((smooth_varColumn P i k _).differentiableAt (by simp))
  have hR := γ.state.snd.fst
  have hrot := M2.derivAt_matMul hR (M3.deriv_hat hv.snd.fst)
  have ht : total (chartCol C k i) z = tangentRate P m.state (m.rotor 0) v dv := by
    rw [γ.center] at hrot
    have hh : HasDerivAt (fun t => chartCol C k i (timeLine z t))
        (tangentRate P m.state (m.rotor 0) v dv) 0 := hv.fst.prodMk (hrot.prodMk hv.snd.snd)
    exact hh.deriv
  change rawJac P (m.state,m.rotor 0) (tangentState m.state v,0) - _ =
    tangentState m.state (P.varDrift m.state (m.rotor 0) v - dv)
  rw [ht]
  unfold rawJac
  rw [variational_rhs_fderiv]
  have hi : P.varInput m.state 0 = 0 := by simp [Plant.varInput]
  rw [hi,add_zero]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · rfl
  rotate_left
  · rfl
  change (_ + m.state.2.1 * hat _) - (_ + m.state.2.1 * hat _) = m.state.2.1 * hat (_ - _)
  rw [M3.hat_sub,mul_sub]; abel

/-- All true embedded columns are finite smooth observables on the inverse chart. -/
theorem chartCol_observable {P : Plant} {j : MotionJet} (C : FlatChart P j) {y : OutputJet}
    (hy : C.target.onOutput y) (k : ℕ) (i : Fin 4) : Observable y (chartCol C k i) := by
  let z := fun t => ((C.toChartMaps.toMotion t).state,(C.toChartMaps.toMotion t).rotor 0)
  have ho := M4.Lower.raw_obs C hy
  induction k with
  | zero =>
    apply Observable.congr (hf := jac_observable P.contDiff_rhs ho
      (observable_const y ((0 : State),(Pi.single i 1 : Four))))
    exact .of_forall fun t => (inputJac_action P _ _ _).symm
  | succ k ih =>
    apply Observable.congr (he := (chartCol_shift C hy k i).symm)
    have hj := jac_observable P.contDiff_rhs ho (ih.pair (observable_const y (0 : Four)))
    change Observable y (fun z => fderiv ℝ (fun p : State × Four => P.rhs p.1 p.2)
      ((C.toChartMaps.toMotion z).state,(C.toChartMaps.toMotion z).rotor 0) (chartCol C k i z,0) -
      total (chartCol C k i) z)
    apply (hj.add ih.total.neg).congr
    exact .of_forall fun z => sub_eq_add_neg _ _

end RigidBodyFlatness.M5
