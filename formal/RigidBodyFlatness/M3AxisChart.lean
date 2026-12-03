/- An actual four-output flat chart at every rank-six axis jet, for arbitrary force/torque coupling. -/
module
public import RigidBodyFlatness.M3AxisChartRecovery
import Mathlib.Tactic

@[expose] public section
noncomputable section
open Filter Matrix
open scoped Topology ContDiff Matrix.Norms.Elementwise
namespace RigidBodyFlatness.M3.AxisChart.Center

variable {P : Plant} {j : MotionJet} (K : Center P j)

/-- Substitute the actual reconstructed jet on the free neighborhood on which it is physical. -/
abbrev ζ (z : OutputJet) := physicalize j ((signalMaps K.out K.X).toMotion z)

/-- Its pullback is a differential algebra homomorphism because of the established physical equations. -/
abbrev I := inverseSignalContact K.out K.X K.source_recovery K.proper K.dynamics

/-- Every current physical state and input is the corresponding explicitly reconstructed value. -/
theorem inverse_base : ∀ᶠ z in 𝓝 K.Y, ((K.ζ z).val.state,(K.ζ z).val.rotor 0) = K.X.val z :=
  inverseSignal_value K.out K.X K.proper

/-- Reading the two slopes from the actual physicalized inverse gives both current free slopes. -/
theorem inverse_visible : K.I.pull.toRingHom ∘ HeightChart.sourceSlope P j K.i K.hi = visible K.y := by
  funext l
  rw [← coord_ofTuple (visible K.y) l]
  apply Subtype.ext; apply Germ.coe_eq.mpr
  filter_upwards [K.inverse_base,AttitudeObs.rotation_free P K.A K.i K.side _ _ K.free_target] with z hz hr
  have hR : (K.ζ z).val.state.2.1 = K.rot.val z := congrArg (fun p : State × Four => p.1.2.1) hz
  change slopes K.i ((K.ζ z).val.state.2.1 *ᵥ P.axis) l = (Signal.ofTuple (visible K.y)).val z l
  rw [hR]; exact congrFun hr.2.2.2.1 l

/-- The true axis of the reconstructed source is the unit vector of the chosen free hemisphere. -/
theorem inverse_axis : K.I.pull.toRingHom ∘ bodyAxisObs P j = axisG K.i K.side (visible K.y) := by
  funext k; apply Subtype.ext; apply Germ.coe_eq.mpr
  filter_upwards [K.inverse_base,AttitudeObs.rotation_free P K.A K.i K.side _ _ K.free_target] with z hz hr
  have hR : (K.ζ z).val.state.2.1 = K.rot.val z := congrArg (fun p : State × Four => p.1.2.1) hz
  change ((K.ζ z).val.state.2.1 *ᵥ P.axis) k = slopeAxis K.i K.side ((Signal.ofTuple (visible K.y)).val z) k
  rw [hR]; exact congrFun hr.2.2.1 k

/-- Reading the spin from the restored physical attitude gives the independently decoded spin. -/
theorem inverse_spin : K.I.pull.toRingHom (HeightChart.sourceSpin P j K.A) = spinG K.i K.side K.s K.y := by
  rw [← Signal.obs_ofObs (spinG K.i K.side K.s K.y)]
  apply Subtype.ext; apply Germ.coe_eq.mpr
  filter_upwards [K.inverse_base,AttitudeObs.rotation_free P K.A K.i K.side _ _ K.free_target] with z hz hr
  have hR : (K.ζ z).val.state.2.1 = K.rot.val z := congrArg (fun p : State × Four => p.1.2.1) hz
  change K.A.spin (K.ζ z).val.state.2.1 = (Signal.ofObs (spinG K.i K.side K.s K.y)).val z
  rw [hR]; exact hr.2.2.2.2

/-- Read all three actual positions from the physicalized reconstruction. -/
theorem inverse_pos : K.I.pull.toRingHom ∘ HeightChart.sourcePos P j = posG K.i K.side K.s K.y K.aff.coord := by
  funext l; rw [← coord_ofTuple (posG K.i K.side K.s K.y K.aff.coord) l]
  apply Subtype.ext; apply Germ.coe_eq.mpr
  exact K.inverse_base.mono fun _ h => congrArg (fun p : State × Four => p.1.1.1 l) h

/-- The full moment of the four reconstructed rotors defines exactly the previously restored affine force. -/
theorem inverse_offset : K.I.pull.toRingHom ∘ (sourceOffset P j).coord = K.aff.coord := by
  funext k; apply Subtype.ext; apply Germ.coe_eq.mpr
  filter_upwards [K.inverse_base] with z hz
  have hR : (K.ζ z).val.state.2.1 = K.rot.val z := congrArg (fun p : State × Four => p.1.2.1) hz
  have hu : (K.ζ z).val.rotor 0 = (K.X.val z).2 := congrArg Prod.snd hz
  have hτ : P.moment *ᵥ (K.X.val z).2 = K.τ.val z :=
    congrArg Prod.snd (AttitudeObs.allocation P K.thrust K.τ z)
  change offset P (K.ζ z).val.state.2.1 (P.moment *ᵥ (K.ζ z).val.rotor 0) k = offset P (K.rot.val z) (K.τ.val z) k
  rw [hR,hu,hτ]

/-- Substitution of the recovered physical variables into the two hidden outputs is the identity. -/
theorem inverse_hidden : onPair K.I.pull.toRingHom (hidden (sourceFour P j K.i K.hi K.s K.A)) = hidden K.y := by
  let φ := K.I.pull.toRingHom
  let f := HeightChart.sourceSlope P j K.i K.hi
  let g := horizontal K.i f (sourceOffset P j).coord
  have he := encode_map ((plantGeometry P).D j) (freeGeometry.D K.Y) φ K.I.pull_D
    (bodyAxisObs P j) K.s K.i K.ok g (unpack K.i (HeightChart.sourcePos P j)) (HeightChart.sourceSpin P j K.A)
  have hg : onPair φ g = horizontal K.i (visible K.y) K.aff.coord := by
    dsimp only [g,f,φ]; rw [horizontal_map,K.inverse_visible,K.inverse_offset]
  have hp : onTriple φ (unpack K.i (HeightChart.sourcePos P j)) = unpack K.i (posG K.i K.side K.s K.y K.aff.coord) :=
    congrArg (unpack K.i) K.inverse_pos
  rw [hg,hp,K.inverse_axis,K.inverse_spin] at he
  exact he.trans (encode_posG K.i K.side K.s K.y K.aff.coord)

/-- The two retained slopes and two restored hidden components recover all four arbitrary free outputs. -/
theorem target_recovery : ∀ᶠ z in 𝓝 K.Y, K.out.val (K.ζ z) = z.2 0 := by
  have h (l : Fin 4) : K.I.pull (K.out.coord l) = K.y l := by
    rw [show K.out.coord l = sourceFour P j K.i K.hi K.s K.A l from coord_ofTuple _ _]
    fin_cases l
    · exact congrFun K.inverse_visible 0
    · exact congrFun K.inverse_visible 1
    · exact congrArg Prod.fst K.inverse_hidden
    · exact congrArg Prod.snd K.inverse_hidden
  have e (l : Fin 4) : ∀ᶠ z in 𝓝 K.Y, K.out.val (K.ζ z) l = z.2 0 l :=
    Germ.coe_eq.mp (congrArg Subtype.val (h l))
  exact (eventually_all.mpr e).mono fun _ hs => funext hs

end RigidBodyFlatness.M3.AxisChart.Center
namespace RigidBodyFlatness.M3

/-- Full raw axis-column rank yields a genuine local flat chart for the original four signed
rotor inputs, without a constraint on their force/torque coupling. -/
theorem axis_flat (P : Plant) (j : MotionJet) (hr : axisRank P j = 6) : FlatAt P j := by
  obtain ⟨K⟩ := AxisChart.exists_center P j hr
  exact flat_of_signals K.out K.X K.source_recovery K.proper K.dynamics K.target_recovery

end RigidBodyFlatness.M3
