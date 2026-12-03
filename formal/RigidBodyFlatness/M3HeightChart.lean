/- The finite-height chart: original signed thrust of any finite order yields a two-sided physical flat chart. -/
module
public import RigidBodyFlatness.M3HeightChartBackward
public import RigidBodyFlatness.M3StateRaw
import Mathlib.Tactic

@[expose] public section
noncomputable section
open Filter Matrix
open scoped Topology ContDiff Matrix.Norms.Elementwise

namespace RigidBodyFlatness.M3
open HeightChart

/-- In the parallel-thrust plant, any finite order of the actual signed thrust (including
a finite-order zero) admits a complete chart on open cylinders around the specified motion. -/
theorem height_flat (P : Plant) (j : MotionJet) (hC : P.coupling = 0) (hμ : FiniteThrustOrder P j) :
    FlatAt P j := by
  obtain ⟨i,k,hi,_,_,ok⟩ := source_pivot P j hC hμ
  obtain ⟨side,hs⟩ : ∃ side, M2.OnSide side ((j.val.state.2.1 *ᵥ P.axis) i) := by
    rcases lt_or_gt_of_ne hi with h | h
    · exact ⟨false,h⟩
    · exact ⟨true,h⟩
  let A := M2.attitudePatch P.axis j.val.state.2.1 (M2.axis_unit P) j.property
  let F := forward P j i hi k A
  let φ := outputSignalJet F
  let t := φ j
  let p := position P i k t
  let f := slopesOut P i k t
  let χ := spinOut P i k t
  let m := thrustOut P i k side t
  have V : ForwardValues P j i k A t φ := forward_values P j hC i hi k ok A
  have unit_axis (x : MotionJet) : (x.val.state.2.1 *ᵥ P.axis) ⬝ᵥ (x.val.state.2.1 *ᵥ P.axis) = 1 :=
    (M2.rotation_dot x.property _ _).trans (M2.axis_unit P)
  have hpatch : (slopeAxis i side (f.val t),χ.val t) ∈ A.target := by
    rw [show f.val t = _ from V.slopes.self_of_nhds,show χ.val t = _ from V.spin.self_of_nhds,
      slopeAxis_slopes i (unit_axis j) hs]
    exact A.forward_into _ A.reference_mem j.property
  let r := AttitudeObs.rotation P A i side f χ hpatch
  let X := stateRaw P p r m
  have hnear := AttitudeObs.source_near P j A i side A.reference_mem hs
  have hr : (fun x => r.val (φ x)) =ᶠ[𝓝 j] fun x => x.val.state.2.1 := by
    filter_upwards [V.slopes,V.spin,hnear] with x hf hχ hn
    change A.decode (slopeAxis i side (f.val (φ x)),χ.val (φ x)) = _
    rw [hf,hχ,slopeAxis_slopes i (unit_axis x) hn.2]
    exact A.decode_encode _ hn.1 x.property
  have hm : (fun x => m.val (φ x)) =ᶠ[𝓝 j] fun x => P.thrust (x.val.rotor 0) := by
    filter_upwards [V.height,V.slopes,hnear,source_axis_near P j i hi] with x hh hf hn hne
    change rawThrust i side ((Signal.ofObs (freeHeight P i t)).val (φ x)) (f.val (φ x)) = _
    rw [hh,hf,(height_equations P hC x.val.state (x.val.rotor 0) i hne).1]
    exact rawThrust_source i side (unit_axis x) hn.2 _
  have source : ∀ᶠ x in 𝓝 j, X.val (φ x) = (x.val.state,x.val.rotor 0) :=
    stateRaw_recover P (outputSignalContact F) p r m V.position hr hm
  have freePose := AttitudeObs.rotation_free P A i side f χ hpatch
  have rot : ∀ᶠ y in 𝓝 t, ProperRotation (r.val y) := freePose.mono fun _ h => h.1
  have phys : ∀ᶠ y in 𝓝 t, ProperRotation (X.val y).1.2.1 := rot
  have dynamics : ∀ᶠ y in 𝓝 t, (X.dt.val y).1 = P.rhs (X.val y).1 (X.val y).2 := by
    apply stateRaw_dynamics P p r m rot
    filter_upwards [position_accel P i k t V.pivot_unit,freePose] with y hp hR
    change p.dt.dt.val y = (P.rhs (X.val y).1 (X.val y).2).1.2
    rw [M2.parallel_acceleration P hC]
    have hu : P.thrust (X.val y).2 = m.val y :=
      congrArg Prod.fst (AttitudeObs.allocation P m (AttitudeObs.torque P (AttitudeObs.angular r)) y)
    have hb : (X.val y).1.2.1 *ᵥ P.axis = slopeAxis i side (f.val y) := hR.2.2.1
    rw [hu,hb]
    change p.dt.dt.val y = P.gravity + rawThrust i side ((Signal.ofObs (freeHeight P i t)).val y)
      (f.val y) • slopeAxis i side (f.val y)
    exact hp.trans (congrArg (P.gravity + ·) (rawThrust_axis i side _ (f.val y)).symm)
  let ψ := fun y => physicalize j ((signalMaps F X).toMotion y)
  have C : ContactMap freeGeometry (plantGeometry P) t j ψ := inverseSignalContact F X source phys dynamics
  have xval : ∀ᶠ y in 𝓝 t, ((ψ y).val.state,(ψ y).val.rotor 0) = X.val y := inverseSignal_value F X phys
  have pback : (fun y => (ψ y).val.state.1.1) =ᶠ[𝓝 t] p.val :=
    xval.mono fun _ h => congrArg (fun u : State × Four => u.1.1.1) h
  have rback : (fun y => (ψ y).val.state.2.1) =ᶠ[𝓝 t] r.val :=
    xval.mono fun _ h => congrArg (fun u : State × Four => u.1.2.1) h
  have fback : (fun y => slopes i ((ψ y).val.state.2.1 *ᵥ P.axis)) =ᶠ[𝓝 t] f.val := by
    filter_upwards [rback,freePose] with y h hR
    rw [h]; exact hR.2.2.2.1
  have χback : (fun y => A.spin (ψ y).val.state.2.1) =ᶠ[𝓝 t] χ.val := by
    filter_upwards [rback,freePose] with y h hR
    rw [h]; exact hR.2.2.2.2
  exact flat_of_signals F X source phys dynamics
    (output_recovery P j i hi k ok A t ψ C pback fback χback)

end RigidBodyFlatness.M3
