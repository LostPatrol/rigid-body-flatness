/- Physical and free spaces realizing the ring of finite local observables and its Cartan derivation. -/
module
public import RigidBodyFlatness.M3Observable
public import RigidBodyFlatness.ParallelSource
public import Mathlib.Topology.Constructions
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace RigidBodyFlatness.M3
open Filter Set Prolongation
open scoped Topology ContDiff Matrix.Norms.Elementwise Classical

/-- The topology on raw jets keeps physical time, all state coordinates, and the product of raw input jets. -/
def motionCoordinates (z : MotionData) : (ℝ × State) × (ℕ → Four) := ((z.time, z.state), z.rotor)

instance motionDataTopology : TopologicalSpace MotionData :=
  TopologicalSpace.induced motionCoordinates inferInstance

/-- The coordinate product induces the raw jet topology. -/
theorem coordinates_inducing : Topology.IsInducing motionCoordinates := ⟨rfl⟩

/-- Return a physical state when its rotation is proper, with a fixed value outside the physical set. -/
def physicalize (j : MotionJet) (z : MotionData) : MotionJet :=
  if h : ProperRotation z.state.2.1 then ⟨z, h⟩ else j

/-- Totalization agrees with the actual jet wherever the recovered rotation is physical. -/
theorem physicalize_val (j : MotionJet) {z : MotionData} (h : ProperRotation z.state.2.1) :
    (physicalize j z).val = z := by simp [physicalize, h]

/-- A raw Cartan probe is continuous in all product coordinates at its center. -/
theorem plantProbe_tends {P : Plant} {γ : ℝ → MotionData} {z : MotionData} (hc : PlantCurveAt P γ z) :
    Tendsto γ (𝓝 0) (𝓝 z) := by
  apply coordinates_inducing.tendsto_nhds_iff.mpr
  change Tendsto (fun t => (((γ t).time, (γ t).state), (γ t).rotor)) _ _
  rw [← hc.center]
  exact ((hc.time.continuousAt.prodMk hc.state.continuousAt).prodMk
    (continuousAt_pi.mpr fun k => (hc.rotor k).continuousAt)).tendsto

/-- A physical Cartan tangent can be represented by a curve with values in the physical subtype. -/
theorem exists_physical_probe (P : Plant) (j : MotionJet) :
    ∃ γ : ℝ → MotionJet, PlantCurveAt P (fun t => (γ t).val) j.val := by
  obtain ⟨g, hg, hp⟩ := M2.physical_motion_probe P j
  let γ := fun t => physicalize j (g t)
  have he : (fun t => (γ t).val) =ᶠ[𝓝 0] g := hp.mono fun _ h => physicalize_val j h
  refine ⟨γ, he.self_of_nhds.trans hg.center, ?_, ?_, ?_⟩
  · exact hg.time.congr_of_eventuallyEq (he.fun_comp MotionData.time)
  · exact hg.state.congr_of_eventuallyEq (he.fun_comp MotionData.state)
  · intro k; exact (hg.rotor k).congr_of_eventuallyEq (he.fun_comp (fun z => z.rotor k))

/-- The unmodified twelve-state dynamics and its freely shiftable raw input define the source geometry. -/
def plantGeometry (P : Plant) : Geometry MotionJet (ℝ × State) := by
  let γ := fun j => Classical.choose (exists_physical_probe P j)
  have hc (j : MotionJet) : PlantCurveAt P (fun s => (γ j s).val) j.val :=
    Classical.choose_spec (exists_physical_probe P j)
  have hcoord : Continuous (fun j : MotionJet => motionCoordinates j.val) :=
    coordinates_inducing.continuous.comp continuous_subtype_val
  exact {
    base := fun j => (j.val.time, j.val.state)
    input := fun j => j.val.rotor
    base_cont := hcoord.fst
    input_cont := fun k => (continuous_apply k).comp hcoord.snd
    field := fun z => (1, P.rhs z.1.2 z.2)
    smooth_field := contDiff_const.prodMk
      (P.contDiff_rhs.comp (f := fun z : (ℝ × State) × Four => (z.1.2, z.2)) (by fun_prop))
    probe := γ
    center := fun j => Subtype.ext (hc j).center
    tends := fun j => tendsto_subtype_rng.mpr (plantProbe_tends (hc j))
    base_deriv := fun j => (hc j).time.prodMk (hc j).state
    input_deriv := fun j k => (hc j).rotor k }

/-- Free outputs carry no state equations and have the independent usual jet shift. -/
def freeGeometry : Geometry OutputJet ℝ where
  base := Prod.fst
  input := Prod.snd
  base_cont := continuous_fst
  input_cont := fun k => (continuous_apply k).comp continuous_snd
  field := fun _ => 1
  smooth_field := contDiff_const
  probe := freeProbe
  center := fun y => (freeProbe_curve y).center
  tends := fun y => by
    have ht : ContinuousAt (freeProbe y) 0 := (freeProbe_curve y).time.continuousAt.prodMk
      (continuousAt_pi.mpr fun k => ((freeProbe_curve y).output k).continuousAt)
    simpa only [(freeProbe_curve y).center] using ht.tendsto
  base_deriv := fun y => (freeProbe_curve y).time
  input_deriv := fun y k => (freeProbe_curve y).output k

/-- The smooth finite observable ring on the physical and free side, respectively. -/
abbrev SourceObs (P : Plant) (j : MotionJet) := (plantGeometry P).observables j
/-- Scalar finite smooth germs in the independent output jets. -/
abbrev FreeObs (y : OutputJet) := freeGeometry.observables y

/-- The two generic total derivatives specialize definitionally to the original ones. -/
theorem plant_total_eq (P : Plant) {n : ℕ} (f : MotionLevel n → ℝ) :
    (plantGeometry P).total f = plantD P n f := rfl

/-- The free total derivative includes the unconstrained next output coordinate. -/
theorem free_total_eq {n : ℕ} (f : FreeLevel n → ℝ) : freeGeometry.total f = freeD n f := rfl

end RigidBodyFlatness.M3
