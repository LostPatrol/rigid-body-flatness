/- Local coordinates for the physical thrust axis, height reduction, and arbitrary-coupling forcing. -/
module
public import RigidBodyFlatness.AttitudePatch
public import RigidBodyFlatness.M2Kinematics
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace RigidBodyFlatness.M3
open Matrix
open scoped ContDiff Matrix.Norms.Elementwise

/-- Two scalar coordinates tangent to one hemisphere on the thrust-axis sphere. -/
abbrev Two := Fin 2 → ℝ

/-- Every physical reference has a nonzero Cartesian component of its inertial thrust axis. -/
theorem exists_height_axis (P : Plant) (j : MotionJet) :
    ∃ i : Fin 3, (j.val.state.2.1.mulVec P.axis) i ≠ 0 := by
  by_contra! h
  have he : j.val.state.2.1.mulVec P.axis = 0 := funext h
  have hu := (M2.rotation_dot j.property P.axis P.axis).trans (M2.axis_unit P)
  rw [he, zero_dotProduct] at hu
  exact zero_ne_one hu

/-- The two ratios to a chosen nonzero axis component. -/
def slopes (i : Fin 3) (b : V3) : Two := fun l => b (i.succAbove l) / b i

/-- The unnormalised representative of the axis has unit coordinate in the chosen direction. -/
def slopeVector (i : Fin 3) (f : Two) : V3 := i.insertNth 1 f

/-- Fixed unit coordinate excludes a vanishing vector, for all free slope data. -/
theorem slopeVector_ne (i : Fin 3) (f : Two) : slopeVector i f ≠ 0 := by
  intro h
  have := congrFun h i
  simp [slopeVector] at this

/-- The hemisphere used during reconstruction fixes the sign of the chosen component. -/
def slopeAxis (i : Fin 3) (side : Bool) (f : Two) : V3 :=
  M2.axisOfForce side (slopeVector i f)

/-- Normalized slopes always have unit Euclidean length. -/
theorem slopeAxis_unit (i : Fin 3) (side : Bool) (f : Two) :
    dotProduct (slopeAxis i side f) (slopeAxis i side f) = 1 :=
  M2.axisOfForce_unit side (slopeVector_ne i f)

/-- Inverse normalization gives the physical axis on the entire selected hemisphere. -/
theorem slopeAxis_slopes (i : Fin 3) {b : V3} (hb : dotProduct b b = 1)
    {side : Bool} (hs : M2.OnSide side (b i)) : slopeAxis i side (slopes i b) = b := by
  have hn : b i ≠ 0 := by
    cases side
    · exact (show b i < 0 from hs).ne
    · exact (show 0 < b i from hs).ne'
  have he : slopeVector i (slopes i b) = (b i)⁻¹ • b := by
    funext k
    refine Fin.succAboveCases i ?_ (fun l => ?_) k
    · simp [slopeVector, hn]
    · simp [slopeVector, slopes, div_eq_inv_mul]
  have hp : M2.OnSide side ((b i)⁻¹) := by cases side <;> simpa [M2.OnSide] using hs
  exact (congrArg (M2.axisOfForce side) he).trans (M2.signed_recover hb hp).2

/-- Reading the two slopes from a free reconstruction is the identity, with either orientation. -/
theorem slopes_slopeAxis (i : Fin 3) (side : Bool) (f : Two) : slopes i (slopeAxis i side f) = f := by
  let d := M2.signedLength side (slopeVector i f)
  have hd : d ≠ 0 := by
    cases side <;> simp [d, M2.signedLength, (M2.length3_pos (slopeVector_ne i f)).ne']
  funext l
  change ((d⁻¹ • slopeVector i f) (i.succAbove l)) / ((d⁻¹ • slopeVector i f) i) = f l
  simp [slopeVector]
  field_simp

/-- The free slope coordinates normalize smoothly, including above a zero-thrust reference. -/
theorem slopeAxis_smooth (i : Fin 3) (side : Bool) : ContDiff ℝ ∞ (slopeAxis i side) := by
  have hf : ContDiff ℝ ∞ (slopeVector i) := by
    apply contDiff_pi.mpr
    intro k
    refine Fin.succAboveCases i ?_ (fun l => ?_) k
    · simpa [slopeVector] using (contDiff_const : ContDiff ℝ ∞ (fun _ : Two => (1 : ℝ)))
    · simpa [slopeVector] using (contDiff_apply ℝ (fun _ : Fin 2 => ℝ) l : ContDiff ℝ ∞ (fun f : Two => f l))
  apply contDiff_iff_contDiffAt.mpr
  exact fun f => ((M2.smooth_signed side (slopeVector_ne i f)).2).comp f hf.contDiffAt

/-- Reading slopes is smooth on the open complement of the equator. -/
theorem slopes_smooth (i : Fin 3) {b : V3} (hb : b i ≠ 0) : ContDiffAt ℝ ∞ (slopes i) b := by
  apply contDiffAt_pi.mpr
  intro l
  exact (contDiff_apply ℝ (fun _ : Fin 3 => ℝ) (i.succAbove l)).contDiffAt.div
    (contDiff_apply ℝ (fun _ : Fin 3 => ℝ) i).contDiffAt hb

/-- The full source acceleration splits into the scalar-input column and the attitude-jet forcing. -/
theorem acceleration_split (P : Plant) (x : State) (u : Four) :
    (P.rhs x u).1.2 = P.gravity + P.thrust u • x.2.1.mulVec P.axis +
      P.mass⁻¹ • x.2.1.mulVec (P.coupling.mulVec (P.moment.mulVec u)) := by
  change P.gravity + P.mass⁻¹ • x.2.1.mulVec (P.force.mulVec u) = _
  rw [M2.force_split, mulVec_add, mulVec_smul, smul_add, smul_smul, ← mul_assoc,
    inv_mul_cancel₀ P.mass_pos.ne', one_mul, add_assoc]

/-- In parallel thrust the gravity-corrected height acceleration drives both horizontal blocks. -/
theorem height_equations (P : Plant) (hC : P.coupling = 0) (x : State) (u : Four)
    (i : Fin 3) (hn : (x.2.1.mulVec P.axis) i ≠ 0) :
    let b := x.2.1.mulVec P.axis
    let F := (P.rhs x u).1.2 - P.gravity
    F i = b i * P.thrust u ∧ ∀ l, F (i.succAbove l) = F i * slopes i b l := by
  dsimp only
  rw [M2.parallel_acceleration P hC, add_sub_cancel_left]
  constructor
  · exact mul_comm _ _
  · intro l
    simp [slopes, field]

end RigidBodyFlatness.M3
