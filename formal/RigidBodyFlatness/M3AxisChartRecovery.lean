/- Reconstruction of the true source state/rotors and the full free Newton--Euler equations. -/
module
public import RigidBodyFlatness.M3AxisChartForward
import all RigidBodyFlatness.AttitudePatch
import Mathlib.Tactic

@[expose] public section
noncomputable section
open Filter Matrix
open scoped Topology ContDiff Matrix.Norms.Elementwise
namespace RigidBodyFlatness.M3.AxisChart

/-- Put the true affine part of the original Newton equation before its signed scalar input. -/
theorem acceleration_offset (P : Plant) (x : State) (u : Four) :
    (P.rhs x u).1.2 = offset P x.2.1 (P.moment *ᵥ u) + P.thrust u • (x.2.1 *ᵥ P.axis) := by
  rw [acceleration_split]; unfold offset; abel

/-- The actual physical source thrust, measured on its original four raw coordinates. -/
def sourceThrust (P : Plant) (j : MotionJet) : Signal (plantGeometry P) j ℝ :=
  (currentInput (plantGeometry P) j).map P.thrust (.of_forall fun _ => by
    change ContDiffAt ℝ ∞ (fun u : Four => (∑ i, P.axis i * (∑ k, P.force i k * u k)) / P.mass) _
    fun_prop)

/-- The second derivative of the true physical position is the acceleration in the original RHS. -/
theorem source_accel (P : Plant) (j : MotionJet) :
    (sourcePosition P j).dt.dt.val =ᶠ[𝓝 j] fun z => (P.rhs z.val.state (z.val.rotor 0)).1.2 := by
  have h (k : Fin 3) :
      (fun z => (sourcePosition P j).dt.dt.val z k) =ᶠ[𝓝 j] fun z => (P.rhs z.val.state (z.val.rotor 0)).1.2 k := by
    have e : (sourcePosition P j).dt.dt.coord k =
        HeightChart.sourceForce P j k + algebraMap ℝ _ (P.gravity k) := by
      rw [coord_dt,coord_dt,show (sourcePosition P j).coord k = HeightChart.sourcePos P j k from rfl,
        HeightChart.D_sourcePos,HeightChart.D_sourceVel]
    have he := Germ.coe_eq.mp (congrArg Subtype.val e)
    filter_upwards [he] with z hz
    exact hz.trans (sub_add_cancel _ _)
  exact (eventually_all.mpr h).mono fun _ hs => funext hs

namespace Center
variable {P : Plant} {j : MotionJet} (K : Center P j)

/-- The Euler moment is determined by the recovered rotation and its first two derivatives. -/
abbrev τ := AttitudeObs.torque P (AttitudeObs.angular K.rot)

/-- Along the original source the reconstructed torque is precisely the raw actuator moment. -/
theorem torque_values : (fun z => K.τ.val (outputSignalJet K.out z)) =ᶠ[𝓝 j]
    fun z => P.moment *ᵥ z.val.rotor 0 := by
  have hr : (AttitudeObs.plantRotation P j).val =ᶠ[𝓝 j] fun z => K.rot.val (outputSignalJet K.out z) :=
    K.rot_values.symm
  have ht := AttitudeObs.torque_pull K.C P (AttitudeObs.angular_pull K.C hr)
  have hs := AttitudeObs.from_rotation P j (AttitudeObs.plantRotation P j) (sourceThrust P j)
    (.of_forall fun _ => rfl) (.of_forall fun _ => rfl)
  exact ht.symm.trans hs.2.1

/-- The previously decoded rotation/spin produces this affine acceleration before computing position. -/
abbrev aff := offsetSignal P K.rot K.τ

/-- The affine acceleration contains the source moment even when the force/torque coupling is nonzero. -/
theorem offset_values : (fun z => K.aff.val (outputSignalJet K.out z)) =ᶠ[𝓝 j] (sourceOffset P j).val := by
  filter_upwards [K.rot_values,K.torque_values] with z hr ht
  exact congrArg₂ (offset P) hr ht

/-- Coordinate pullback of this actual affine acceleration. -/
theorem pull_offset : K.C.pull.toRingHom ∘ K.aff.coord = (sourceOffset P j).coord := by
  funext k
  exact (Signal.coord_pull K.C K.offset_values.symm k).symm

/-- Output-dependent position after the true moment acceleration has been restored. -/
abbrev pos := Signal.ofTuple (posG K.i K.side K.s K.y K.aff.coord)

/-- The position observable recovered by the source-side differential substitution is the physical position. -/
theorem pull_pos : K.C.pull.toRingHom ∘ posG K.i K.side K.s K.y K.aff.coord =
    HeightChart.sourcePos P j := by
  let D := freeGeometry.D K.Y
  let E := (plantGeometry P).D j
  let φ := K.C.pull.toRingHom
  let f := visible K.y
  let b := axisG K.i K.side f
  let g := horizontal K.i f K.aff.coord
  have h := congrArg Prod.fst (decode_map D E φ K.C.pull_D b K.s K.i K.free_unit f g (hidden K.y))
  have hg : onPair φ g = horizontal K.i (HeightChart.sourceSlope P j K.i K.hi) (sourceOffset P j).coord := by
    dsimp only [g,f,φ]; rw [horizontal_map,K.pull_visible,K.pull_offset]
  have hb : φ ∘ b = bodyAxisObs P j := K.pull_axis
  have hf : φ ∘ f = HeightChart.sourceSlope P j K.i K.hi := K.pull_visible
  rw [hb,hf,hg,K.pull_hidden] at h
  have he := h.trans (congrArg Prod.fst (recover_source P j K.i K.hi K.s K.ok K.A))
  exact (assemble_map φ K.i _).trans ((congrArg (assemble K.i) he).trans (assemble_unpack K.i _))

/-- All three positions actually agree on a neighborhood of the source jet. -/
theorem pos_values : (fun z => K.pos.val (outputSignalJet K.out z)) =ᶠ[𝓝 j] fun z => z.val.state.1.1 := by
  have h := ContactMap.SignalRel.ofTuple (c:=K.C) (fun l => congrFun K.pull_pos l)
  exact h.trans (tuple_value _ _ (fun _ => rfl))

/-- Signed scalar thrust after restoring the affine position forcing. -/
abbrev thrust := thrustSignal K.i K.side (Signal.ofTuple (visible K.y)) K.pos K.aff

/-- Recover the physical thrust also at zero thrust, using the nonzero axis component instead. -/
theorem thrust_values : (fun z => K.thrust.val (outputSignalJet K.out z)) =ᶠ[𝓝 j]
    fun z => P.thrust (z.val.rotor 0) := by
  have hr : K.C.SignalRel K.pos (sourcePosition P j) := K.pos_values
  have ha := hr.dt.dt.trans (source_accel P j)
  filter_upwards [ha,K.visible_values,K.offset_values,AttitudeObs.source_near P j K.A K.i K.side K.A.reference_mem K.hs]
    with z hacc hf hg hh
  let x := z.val.state
  let u := z.val.rotor 0
  have hvertical : K.pos.dt.dt.val (outputSignalJet K.out z) K.i - K.aff.val (outputSignalJet K.out z) K.i =
      (x.2.1 *ᵥ P.axis) K.i * P.thrust u := by
    rw [hacc,hg,acceleration_offset]
    change offset P x.2.1 (P.moment *ᵥ u) K.i + P.thrust u * (x.2.1 *ᵥ P.axis) K.i -
      offset P x.2.1 (P.moment *ᵥ u) K.i = _
    ring
  change HeightChart.rawThrust K.i K.side (K.pos.dt.dt.val (outputSignalJet K.out z) K.i -
    K.aff.val (outputSignalJet K.out z) K.i) ((Signal.ofTuple (visible K.y)).val (outputSignalJet K.out z)) = _
  rw [hvertical,hf]
  exact HeightChart.rawThrust_source K.i K.side ((M2.rotation_dot z.property _ _).trans (M2.axis_unit P)) hh.2 _

/-- Full reconstructed state and raw rotor vector for an arbitrary nearby free output. -/
abbrev X := stateRaw P K.pos K.rot K.thrust

/-- Source-side check required for all raw state and actuator coordinates simultaneously. -/
theorem source_recovery : ∀ᶠ z in 𝓝 j, K.X.val (outputSignalJet K.out z) = (z.val.state,z.val.rotor 0) :=
  stateRaw_recover P K.C K.pos K.rot K.thrust K.pos_values K.rot_values K.thrust_values

/-- Proper SO(3) rotation on the genuinely free target neighborhood. -/
theorem proper : ∀ᶠ z in 𝓝 K.Y, ProperRotation (K.X.val z).1.2.1 :=
  (AttitudeObs.rotation_free P K.A K.i K.side _ _ K.free_target).mono fun _ h => h.1

/-- The free reconstruction satisfies the full unmodified Newton--Euler plant dynamics. -/
theorem dynamics : ∀ᶠ z in 𝓝 K.Y, (K.X.dt.val z).1 = P.rhs (K.X.val z).1 (K.X.val z).2 := by
  apply stateRaw_dynamics P K.pos K.rot K.thrust K.proper
  filter_upwards [translation K.i K.side K.s K.y K.aff K.free_unit,
    AttitudeObs.rotation_free P K.A K.i K.side _ _ K.free_target] with z hacc hr
  have halloc := AttitudeObs.allocation P K.thrust K.τ z
  have hm : P.thrust (K.X.val z).2 = K.thrust.val z := congrArg Prod.fst halloc
  have ht : P.moment *ᵥ (K.X.val z).2 = K.τ.val z := congrArg Prod.snd halloc
  have hR : K.rot.val z *ᵥ P.axis = slopeAxis K.i K.side ((Signal.ofTuple (visible K.y)).val z) := hr.2.2.1
  change K.pos.dt.dt.val z = (P.rhs (K.X.val z).1 (K.X.val z).2).1.2
  rw [acceleration_offset,ht,hm]
  exact hacc.trans (congrArg (fun b => K.aff.val z + K.thrust.val z • b) hR.symm)

end Center
end RigidBodyFlatness.M3.AxisChart
