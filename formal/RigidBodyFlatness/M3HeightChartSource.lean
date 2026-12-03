/- The retained position, horizontal position-slope pairs, spin, and two actual source equations. -/
module
public import RigidBodyFlatness.M3HeightChartPivot
import Mathlib.Tactic

@[expose] public section
noncomputable section
open Filter Matrix
open scoped Topology ContDiff Matrix.Norms.Elementwise

namespace RigidBodyFlatness.M3.HeightChart

/-- Coordinate projection onto an inertial position, as a smooth observable of order zero. -/
def sourcePos (P : Plant) (j : MotionJet) (i : Fin 3) : SourceObs P j :=
  (plantGeometry P).ofRep j (fun q : MotionLevel 0 => q.1.2.1.1 i)
    (.of_forall fun _ => by fun_prop)

/-- The physical velocity coordinate associated with the same inertial direction. -/
def sourceVel (P : Plant) (j : MotionJet) (i : Fin 3) : SourceObs P j :=
  (plantGeometry P).ofRep j (fun q : MotionLevel 0 => q.1.2.1.2 i)
    (.of_forall fun _ => by fun_prop)

/-- The actual Cartan probe differentiates positions to the physical velocities. -/
theorem D_sourcePos (P : Plant) (j : MotionJet) (i : Fin 3) :
    (plantGeometry P).D j (sourcePos P j i) = sourceVel P j i := by
  apply Subtype.ext
  apply Germ.coe_eq.mpr
  refine .of_forall fun z => ?_
  exact (hasDerivAt_pi.mp ((plantGeometry P).base_deriv z).snd.fst.fst i).deriv

/-- The second derivative is the gravity-corrected physical force plus the gravitational offset. -/
theorem D_sourceVel (P : Plant) (j : MotionJet) (i : Fin 3) :
    (plantGeometry P).D j (sourceVel P j i) =
      sourceForce P j i + algebraMap ℝ _ (P.gravity i) := by
  apply Subtype.ext
  apply Germ.coe_eq.mpr
  refine .of_forall fun z => ?_
  have hv := (hasDerivAt_pi.mp ((plantGeometry P).base_deriv z).snd.fst.snd i).deriv
  change _ = ((P.rhs z.val.state (z.val.rotor 0)).1.2 i - P.gravity i) + P.gravity i
  rw [sub_add_cancel]; exact hv

/-- An axis component, before normalization by the height direction. -/
def axisRep (P : Plant) (q : MotionLevel 0) : V3 := q.1.2.2.1 *ᵥ P.axis

/-- Multiplication by the fixed oriented body axis is smooth on the ambient matrix coordinates. -/
theorem smooth_axisRep (P : Plant) : ContDiff ℝ ∞ (axisRep P) := by
  apply contDiff_pi.mpr; intro i
  change ContDiff ℝ ∞ (fun q : MotionLevel 0 => ∑ k, q.1.2.2.1 i k * P.axis k)
  fun_prop

/-- A nonzero height-axis component persists on one open physical neighborhood. -/
theorem source_axis_near (P : Plant) (j : MotionJet) (i : Fin 3)
    (hi : (j.val.state.2.1 *ᵥ P.axis) i ≠ 0) :
    ∀ᶠ z : MotionJet in 𝓝 j, (z.val.state.2.1 *ᵥ P.axis) i ≠ 0 :=
  (((continuous_apply i).comp (smooth_axisRep P).continuous).comp
    ((plantGeometry P).continuous_pref 0)).continuousAt.eventually_ne hi

/-- The two physical axis ratios are locally smooth finite source observables. -/
def sourceSlope (P : Plant) (j : MotionJet) (i : Fin 3)
    (hi : (j.val.state.2.1 *ᵥ P.axis) i ≠ 0) (l : Fin 2) : SourceObs P j :=
  (plantGeometry P).ofRep j (fun q : MotionLevel 0 => slopes i (axisRep P q) l)
    ((source_axis_near P j i hi).mono fun z hn =>
      (contDiff_apply ℝ (fun _ : Fin 2 => ℝ) l).contDiffAt.comp
        (f := slopes i ∘ axisRep P) (motionPrefix 0 z.val)
        ((slopes_smooth i hn).comp (f := axisRep P) (motionPrefix 0 z.val) (smooth_axisRep P).contDiffAt))

/-- Each source pair consists exactly of its own horizontal position and axis ratio. -/
def sourcePair (P : Plant) (j : MotionJet) (i : Fin 3)
    (hi : (j.val.state.2.1 *ᵥ P.axis) i ≠ 0) (l : Fin 2) : SourceObs P j × SourceObs P j :=
  (sourcePos P j (i.succAbove l), sourceSlope P j i hi l)

/-- Both physical horizontal equations hold as germs under parallel thrust,
including where the current thrust is zero and only a higher derivative is nonzero. -/
theorem sourcePair_eqn (P : Plant) (j : MotionJet) (hC : P.coupling = 0) (i : Fin 3)
    (hi : (j.val.state.2.1 *ᵥ P.axis) i ≠ 0) (l : Fin 2) :
    eqn ((plantGeometry P).D j) (sourceForce P j i) (sourcePair P j i hi l) =
      algebraMap ℝ _ (P.gravity (i.succAbove l)) := by
  change (plantGeometry P).D j ((plantGeometry P).D j _) - _ * _ = _
  unfold sourcePair
  rw [D_sourcePos, D_sourceVel]
  apply Subtype.ext
  apply Germ.coe_eq.mpr
  filter_upwards [source_axis_near P j i hi] with z hn
  have h := (height_equations P hC z.val.state (z.val.rotor 0) i hn).2 l
  change (((P.rhs z.val.state (z.val.rotor 0)).1.2 - P.gravity) (i.succAbove l) +
    P.gravity (i.succAbove l)) - (((P.rhs z.val.state (z.val.rotor 0)).1.2 - P.gravity) i *
    slopes i (z.val.state.2.1 *ᵥ P.axis) l) = _
  rw [h]; exact add_sub_cancel_left _ _

/-- The attitude patch reads one smooth independent physical spin near its reference. -/
def sourceSpin (P : Plant) (j : MotionJet) (A : M2.AttitudePatch P.axis j.val.state.2.1) : SourceObs P j :=
  (plantGeometry P).ofRep j (fun q : MotionLevel 0 => A.spin q.1.2.2.1)
    (by
      have hc := (plantGeometry P).base_cont.snd.snd.fst
      have ht : ∀ᶠ z : MotionJet in 𝓝 j, z.val.state.2.1 ∈ A.source :=
        hc.continuousAt.tendsto.eventually (A.source_open.mem_nhds A.reference_mem)
      exact ht.mono fun z hz => (A.spin_smooth _ hz).comp
        (f := fun q : MotionLevel 0 => q.1.2.2.1) (motionPrefix 0 z.val) (by fun_prop))

/-- Retain the height itself and append all three freely varying encoded scalars. -/
def four {R : Type*} (height : R) (rest : Fin 3 → R) : Fin 4 → R := Fin.cons height rest

/-- The four forward coordinates on the original state and raw rotor jets. -/
def sourceFour (P : Plant) (j : MotionJet) (i : Fin 3) (hi : (j.val.state.2.1 *ᵥ P.axis) i ≠ 0)
    (k : ℕ) (A : M2.AttitudePatch P.axis j.val.state.2.1) : Fin 4 → SourceObs P j :=
  four (sourcePos P j i) (encode ((plantGeometry P).D j) (sourceForce P j i) k
    (sourcePair P j i hi 0) (sourcePair P j i hi 1) (sourceSpin P j A))

/-- All four actual forward observables can be evaluated on one finite smooth physical prefix. -/
theorem sourceFour_rep (P : Plant) (j : MotionJet) (i : Fin 3) (hi : (j.val.state.2.1 *ᵥ P.axis) i ≠ 0)
    (k : ℕ) (A : M2.AttitudePatch P.axis j.val.state.2.1) :
    ∃ (n : ℕ) (f : MotionLevel n → Four),
      (∀ᶠ z : MotionJet in 𝓝 j, ContDiffAt ℝ ∞ f (motionPrefix n z.val)) ∧
      ∀ l, (plantGeometry P).represented j (fun q => f q l) = (sourceFour P j i hi k A l).val :=
  (plantGeometry P).joint_rep j _

end RigidBodyFlatness.M3.HeightChart
