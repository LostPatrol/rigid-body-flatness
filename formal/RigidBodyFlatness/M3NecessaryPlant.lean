/- Instantiate the all-order variational expansion with the original rotor chart and axis columns. -/
module
public import RigidBodyFlatness.M3NecessarySpan
public import RigidBodyFlatness.M2Allocation
public import RigidBodyFlatness.M3RankAxis

@[expose] public section
noncomputable section
open Filter
open scoped Topology ContDiff Matrix.Norms.Elementwise

namespace RigidBodyFlatness.M3.Necessary

/-- The constant translation drift of the manuscript's position-velocity system. -/
def translationDrift : (V3 × V3) →L[ℝ] (V3 × V3) :=
  (ContinuousLinearMap.snd ℝ V3 V3).prod 0

/-- Read signed thrust per mass from the actual four rotors by a fixed continuous linear map. -/
private def thrustLinear (P : Plant) : Four →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ V3).comp (M2.controlEquiv P).toContinuousLinearMap

/-- The chart domain is a genuine open neighborhood for the full product of free outputs. -/
private theorem near_target {P : Plant} {j : MotionJet} (C : FlatChart P j) {y : OutputJet}
    (hy : C.target.onOutput y) : ∀ᶠ z in 𝓝 y, C.target.onOutput z := by
  have hc : Continuous (freePrefix C.target.depth) := by unfold freePrefix; fun_prop
  exact (C.target.isOpen_base.preimage hc).mem_nhds hy

/-- At a free output of a real flat chart, the variation of every reconstructed translation
coordinate is a finite expansion in the true `axisColumn`s and thrust-derivative remainders. -/
theorem actual_expansion {P : Plant} {j : MotionJet} (C : FlatChart P j) (hC : P.coupling = 0)
    (y : OutputJet) (hy : C.target.onOutput y) (u : Four) (k : Fin (C.inverseLevel+1)) :
    Expansion y (fun n z => axisColumn P n (motionPrefix n (C.toChartMaps.toMotion z)))
      (fun n z => P.thrust ((C.toChartMaps.toMotion z).rotor n))
      (vert k.val u fun z => (C.toChartMaps.toMotion z).state.1) := by
  let q := C.inverseLevel
  let s := fun z => (C.toChartMaps.toMotion z).state.1
  let c := fun n z => axisColumn P n (motionPrefix n (C.toChartMaps.toMotion z))
  let m := fun n z => P.thrust ((C.toChartMaps.toMotion z).rotor n)
  have dom := near_target C hy
  have hs : Observable y s := ⟨q, fun a => (C.inverse a).1.1,
    dom.mono fun z hz => (C.inverse_smooth z hz).fst.fst, .rfl⟩
  have curve (z : OutputJet) (hz : C.target.onOutput z) := (timeLine_curve z).toMotion P C.toChartMaps
    (C.inverse_smooth z hz) (C.dynamics z hz)
  have hm (n : ℕ) : Observable y (m n) := by
    refine ⟨q+n, fun a => thrustLinear P (freeIter q (fun z => (C.inverse z).2) n a), ?_, .rfl⟩
    filter_upwards [dom] with z hz
    exact (thrustLinear P).contDiff.contDiffAt.comp _
      (Prolongation.smooth_freeIter q _ z (C.inverse_smooth z hz).snd n)
  have weights (n : ℕ) : total (m n) =ᶠ[𝓝 y] m (n+1) := by
    filter_upwards [dom] with z hz
    exact ((thrustLinear P).hasFDerivAt.comp_hasDerivAt 0 ((curve z hz).rotor n)).deriv
  have columns (n : ℕ) : transport translationDrift (c n) =ᶠ[𝓝 y] c (n+1) := by
    filter_upwards [dom] with z hz
    have h := ((curve z hz).deriv n (axisColumn P n)
      ((smooth_axisColumn P n _).differentiableAt (by simp))).deriv
    change translationDrift (c n z) - total (c n) z = _
    exact congrArg (fun v => translationDrift (c n z) - v) h
  have hc (n : ℕ) : Observable y (c n) := by
    induction n with
    | zero =>
      refine ⟨q, fun a => ((0 : V3), (C.inverse a).1.2.1.mulVec P.axis), ?_, .rfl⟩
      filter_upwards [dom] with z hz
      have hR := (C.inverse_smooth z hz).fst.snd.fst
      have ha : ContDiff ℝ ∞ (fun R : Mat3 => R.mulVec P.axis) := by unfold Matrix.mulVec dotProduct; fun_prop
      exact contDiffAt_const.prodMk (ha.contDiffAt.comp _ hR)
    | succ n ih =>
      apply Observable.congr (he := (columns n).symm)
      change Observable y (fun z => translationDrift (c n z) - total (c n) z)
      simpa only [sub_eq_add_neg] using (ih.map translationDrift translationDrift.contDiff).add ih.total.neg
  have dyn : total s =ᶠ[𝓝 y] fun z => translationDrift (s z) + (0, P.gravity) + m 0 z • c 0 z := by
    filter_upwards [dom] with z hz
    apply ((ContinuousLinearMap.fst ℝ (V3 × V3) (Mat3 × V3)).hasFDerivAt.comp_hasDerivAt 0
      (curve z hz).state).deriv.trans
    let x := (C.toChartMaps.toMotion z).state
    let raw := (C.toChartMaps.toMotion z).rotor 0
    change (P.rhs x raw).1 = (x.1.2, 0) + (0, P.gravity) + P.thrust raw • ((0 : V3), x.2.1.mulVec P.axis)
    refine Prod.ext (by simp [Plant.rhs]) ?_
    simpa using M2.parallel_acceleration P hC x raw
  have htop : vert (q+1) u s =ᶠ[𝓝 y] fun _ => 0 := by
    filter_upwards [dom] with z hz
    have hslot : slot q (q+1) u = 0 := by
      refine Prod.ext rfl ?_; funext i; simp [slot, ne_of_lt i.isLt]
    have h := vert_rep q (q+1) u (fun a => (C.inverse a).1.1) z
      ((C.inverse_smooth z hz).fst.fst.differentiableAt (by simp))
    exact h.trans (by simp [hslot])
  exact expansion_vertical translationDrift (0,P.gravity) hs hc hm columns weights dyn q u htop k.val k.isLt.le

end RigidBodyFlatness.M3.Necessary
