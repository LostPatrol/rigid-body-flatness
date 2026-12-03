/- Forward contact substitution, invertibility of the free pivot, and the noncircular attitude chart center. -/
module
public import RigidBodyFlatness.M3AxisChartTarget
public import RigidBodyFlatness.M3SignalChart
public import RigidBodyFlatness.M3StateRaw
import Mathlib.Tactic

@[expose] public section
noncomputable section
open Filter Matrix
open scoped Topology ContDiff Matrix.Norms.Elementwise
namespace RigidBodyFlatness.M3.AxisChart

/-- The only reference choices are a hemisphere, six raw axis columns, and the explicit attitude patch. -/
structure Center (P : Plant) (j : MotionJet) where
  i : Fin 3
  hi : (j.val.state.2.1 *ᵥ P.axis) i ≠ 0
  side : Bool
  hs : M2.OnSide side ((j.val.state.2.1 *ᵥ P.axis) i)
  s : StateSlot ↪ ℕ
  ok : IsUnit (pivot ((plantGeometry P).D j) (bodyAxisObs P j) s).det
  A : M2.AttitudePatch P.axis j.val.state.2.1

/-- All choices exist from the original full-rank hypothesis alone. -/
theorem exists_center (P : Plant) (j : MotionJet) (h : axisRank P j = 6) : Nonempty (Center P j) := by
  obtain ⟨i,hi⟩ := exists_height_axis P j
  obtain ⟨s,hs⟩ := exists_unit_pivot P j h
  let A := M2.attitudePatch P.axis j.val.state.2.1 (M2.axis_unit P) j.property
  rcases lt_or_gt_of_ne hi with neg | pos
  · exact ⟨⟨i,hi,false,neg,s,hs,A⟩⟩
  · exact ⟨⟨i,hi,true,pos,s,hs,A⟩⟩

namespace Center
variable {P : Plant} {j : MotionJet} (K : Center P j)

/-- Concrete finite representative of the four output coordinates in source observables. -/
def out : Signal (plantGeometry P) j Four := Signal.ofTuple (sourceFour P j K.i K.hi K.s K.A)

/-- The corresponding free reference is the actual forward prolongation. -/
abbrev Y := outputSignalJet K.out j

/-- The ring of four independent free current output coordinates at that reference. -/
abbrev y := (currentInput freeGeometry K.Y).coord

/-- The true prolonged forward map acts on finite germs before any inverse has been chosen. -/
abbrev C := outputSignalContact K.out

/-- Both retained free slope coordinates pull back to the physical source ratios. -/
theorem pull_visible : K.C.pull.toRingHom ∘ visible K.y = HeightChart.sourceSlope P j K.i K.hi := by
  funext l
  fin_cases l <;> exact (outputSignalContact_coords K.out _).trans (coord_ofTuple _ _)

/-- The last two independent coordinates pull back to the encoded physical output pair. -/
theorem pull_hidden : onPair K.C.pull.toRingHom (hidden K.y) =
    hidden (sourceFour P j K.i K.hi K.s K.A) := by
  apply Prod.ext
  · exact (outputSignalContact_coords K.out 2).trans (coord_ofTuple _ _)
  · exact (outputSignalContact_coords K.out 3).trans (coord_ofTuple _ _)

/-- Evaluation of any tuple whose individual germs are known near the source. -/
theorem tuple_value {J B : Type*} [TopologicalSpace J] [NormedAddCommGroup B] [NormedSpace ℝ B]
    {G : Geometry J B} {x : J} {ι : Type*} [Fintype ι] (f : ι → G.observables x)
    (v : J → ι → ℝ) (h : ∀ k, (f k).val = Germ.ofFun (fun z => v z k)) :
    (Signal.ofTuple f).val =ᶠ[𝓝 x] v := by
  have he (k : ι) := Germ.coe_eq.mp ((Signal.ofTuple_germ f k).trans (h k))
  exact (eventually_all.mpr he).mono fun _ hx => funext hx

/-- The free slope representative gives actual physical source slopes along the prolongation. -/
theorem visible_values : (fun z => (Signal.ofTuple (visible K.y)).val (outputSignalJet K.out z)) =ᶠ[𝓝 j]
    fun z => slopes K.i (z.val.state.2.1 *ᵥ P.axis) := by
  have h := ContactMap.SignalRel.ofTuple (c:=K.C) (fun l => congrFun K.pull_visible l)
  exact h.trans (tuple_value _ _ (fun _ => rfl))

/-- Normalization of the retained free slopes agrees with the physical axis on one neighborhood. -/
theorem axis_values : (fun z => (AttitudeObs.axis K.i K.side (Signal.ofTuple (visible K.y))).val
    (outputSignalJet K.out z)) =ᶠ[𝓝 j] fun z => z.val.state.2.1 *ᵥ P.axis := by
  filter_upwards [K.visible_values,AttitudeObs.source_near P j K.A K.i K.side K.A.reference_mem K.hs] with z hf hh
  change slopeAxis K.i K.side ((Signal.ofTuple (visible K.y)).val (outputSignalJet K.out z)) = _
  rw [hf,slopeAxis_slopes K.i ((M2.rotation_dot z.property _ _).trans (M2.axis_unit P)) hh.2]

/-- Every entry of the unit-axis input column has the original source-axis germ after pullback. -/
theorem pull_axis : K.C.pull.toRingHom ∘ axisG K.i K.side (visible K.y) = bodyAxisObs P j := by
  funext k
  exact Subtype.ext (Germ.coe_eq.mpr (K.axis_values.mono fun _ h => congrFun h k))

/-- The selected determinant is a unit on the free side because its true reference value agrees. -/
theorem free_unit : IsUnit (pivot (freeGeometry.D K.Y) (axisG K.i K.side (visible K.y)) K.s).det := by
  let T := pivot (freeGeometry.D K.Y) (axisG K.i K.side (visible K.y)) K.s
  let S := pivot ((plantGeometry P).D j) (bodyAxisObs P j) K.s
  have hm : K.C.pull.toRingHom T.det = S.det := by
    rw [RingHom.map_det]
    change (T.map K.C.pull.toRingHom).det = S.det
    dsimp only [T,S]
    rw [pivot_map _ _ K.C.pull.toRingHom K.C.pull_D,K.pull_axis]
  apply freeGeometry.unit_of_eval
  change freeGeometry.eval K.Y T.det ≠ 0
  rw [← K.C.eval_pull]
  change (plantGeometry P).eval j (K.C.pull.toRingHom T.det) ≠ 0
  rw [hm]
  exact (K.ok.map ((plantGeometry P).eval j)).ne_zero

/-- The spin already obtained from the free shears pulls back to the actual physical spin. -/
theorem pull_spin : K.C.pull (spinG K.i K.side K.s K.y) = HeightChart.sourceSpin P j K.A := by
  have h := congrArg Prod.snd (decode_map (freeGeometry.D K.Y) ((plantGeometry P).D j)
    K.C.pull.toRingHom K.C.pull_D (axisG K.i K.side (visible K.y)) K.s K.i K.free_unit
    (visible K.y) 0 (hidden K.y))
  rw [K.pull_axis,K.pull_visible,K.pull_hidden] at h
  exact h.trans (congrArg Prod.snd (recover_source P j K.i K.hi K.s K.ok K.A))

/-- The chosen scalar spin representative has the true spin along forward prolongation. -/
theorem spin_values : (fun z => (Signal.ofObs (spinG K.i K.side K.s K.y)).val (outputSignalJet K.out z)) =ᶠ[𝓝 j]
    fun z => K.A.spin z.val.state.2.1 := by
  have e : K.C.pull (Signal.ofObs (spinG K.i K.side K.s K.y)).obs = HeightChart.sourceSpin P j K.A := by
    rw [Signal.obs_ofObs,K.pull_spin]
  exact Germ.coe_eq.mp (congrArg Subtype.val e)

/-- At the actual free reference, the noncircular free slope/spin values are inside the patch. -/
theorem free_target : (slopeAxis K.i K.side ((Signal.ofTuple (visible K.y)).val K.Y),
    (Signal.ofObs (spinG K.i K.side K.s K.y)).val K.Y) ∈ K.A.target := by
  have hb : slopeAxis K.i K.side ((Signal.ofTuple (visible K.y)).val K.Y) = j.val.state.2.1 *ᵥ P.axis :=
    K.axis_values.self_of_nhds
  have hχ : (Signal.ofObs (spinG K.i K.side K.s K.y)).val K.Y = K.A.spin j.val.state.2.1 :=
    K.spin_values.self_of_nhds
  rw [hb,hχ]
  exact K.A.forward_into _ K.A.reference_mem j.property

/-- The freely reconstructed actual rotation, now that the target condition has been established. -/
def rot := AttitudeObs.rotation P K.A K.i K.side (Signal.ofTuple (visible K.y))
  (Signal.ofObs (spinG K.i K.side K.s K.y)) K.free_target

/-- Its two-sided rotation inverse on a neighborhood of the original true source. -/
theorem rot_values : (fun z => K.rot.val (outputSignalJet K.out z)) =ᶠ[𝓝 j] fun z => z.val.state.2.1 := by
  filter_upwards [K.axis_values,K.spin_values,AttitudeObs.source_near P j K.A K.i K.side K.A.reference_mem K.hs]
    with z hb hχ hsrc
  exact (congrArg K.A.decode (Prod.ext hb hχ)).trans (K.A.decode_encode _ hsrc.1 z.property)

end Center
end RigidBodyFlatness.M3.AxisChart
