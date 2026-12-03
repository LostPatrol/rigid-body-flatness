/- A finite smooth pair of substitutions retains its inverse order when restricted to open cylinders. -/
module
public import RigidBodyFlatness.M3SignalChart
public import RigidBodyFlatness.ParallelOrder

@[expose] public section
noncomputable section
namespace RigidBodyFlatness.M4
open Filter M3
open scoped Topology ContDiff Matrix.Norms.Elementwise
variable {P : Plant} {j : MotionJet}

/-- Check the given finite representatives on both sides and bound the order of the resulting full chart. -/
theorem flatOrderLE_of_signals (F : Signal (plantGeometry P) j Four)
    (X : Signal freeGeometry (outputSignalJet F j) (State × Four))
    (hs : ∀ᶠ z : MotionJet in 𝓝 j, X.val (outputSignalJet F z) = (z.val.state,z.val.rotor 0))
    (hp : ∀ᶠ y in 𝓝 (outputSignalJet F j), ProperRotation (X.val y).1.2.1)
    (hd : ∀ᶠ y in 𝓝 (outputSignalJet F j), (X.dt.val y).1 = P.rhs (X.val y).1 (X.val y).2)
    (ht : ∀ᶠ y in 𝓝 (outputSignalJet F j),
      F.val (physicalize j ((signalMaps F X).toMotion y)) = y.2 0)
    {n : ℕ} (hn : X.level ≤ n) : ∃ C : FlatChart P j, C.CompleteOrderLE n := by
  have htarget : ∀ᶠ y in 𝓝 (outputSignalJet F j), TargetCheck (signalMaps F X) P y := by
    filter_upwards [X.smooth,hp,signal_stateD F X,hd,ht] with y hx hy hder hode hty
    refine ⟨hx,hy,hder.trans hode,?_⟩
    change F.rep (motionPrefix F.level (physicalize j ((signalMaps F X).toMotion y)).val) = y.2 0 at hty
    rwa [physicalize_val j (z := (signalMaps F X).toMotion y) hy] at hty
  obtain ⟨C,hC⟩ := exists_chart_of_local_maps (signalMaps F X) P j (F.smooth.and hs) htarget
  exact ⟨C,C.completeOrderLE_inverseLevel.mono (hC ▸ hn)⟩

end RigidBodyFlatness.M4
