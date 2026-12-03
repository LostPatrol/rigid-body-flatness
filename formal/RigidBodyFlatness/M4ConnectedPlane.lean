/- The full second-slot body tangent image is a fixed plane on a connected open output neighborhood. -/
module
public import RigidBodyFlatness.M4LowerObstruction
public import RigidBodyFlatness.M4RankTwo
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace RigidBodyFlatness.M4.Lower
open M3.Necessary Filter Matrix
open scoped Topology ContDiff Matrix.Norms.Elementwise

/-- The four-slot tangent image of a hypothetical raw four-derivative chart has rank two
and one fixed normal throughout a connected open neighborhood of its reference output. -/
theorem chart_tangent_plane {P : Plant} {j : MotionJet} (β : ℝ) (hp : Planar P β)
    (hj : ConstantAttitude P j) (hμ : centerThrust P j ≠ 0) (C : FlatChart P j) (ho : C.CompleteOrderLE 4) :
    let y := C.toChartMaps.toOutput P j.val
    let R := fun z => (C.toChartMaps.toMotion z).state.2.1
    ∃ (u v : Four) (U : Set OutputJet), IsOpen U ∧ y ∈ U ∧ IsConnected U ∧ ∀ z ∈ U,
      body R u z ⨯₃ body R v z ≠ 0 ∧ ∀ w : Four, (body R u y ⨯₃ body R v y) ⬝ᵥ body R w z = 0 := by
  let y := C.toChartMaps.toOutput P j.val
  have hy : C.target.onOutput y := C.forward_into j C.at_reference
  obtain ⟨F⟩ := exists_planarFrame P hp.1 hp.2.1
  obtain ⟨u,v,ind⟩ := rank_two_body P j β hp hj hμ C ho
  refine ⟨u,v,fixed_tangent_image ((raw_obs C hy).map (fun t => t.1.2.1) (by fun_prop))
    (normals F) (normals_ne F) u v ind ((target_mem C hy).mono fun _ hz w => ChartData.chart_planes C hz ho F β hp w)⟩

end RigidBodyFlatness.M4.Lower
