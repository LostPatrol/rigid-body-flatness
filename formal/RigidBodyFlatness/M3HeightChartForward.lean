/- Compute the free pivot and all reconstructed configuration coordinates along the actual forward jet. -/
module
public import RigidBodyFlatness.M3HeightChartSignals
public import RigidBodyFlatness.M3SignalChart
import Mathlib.Tactic

@[expose] public section
noncomputable section
open Filter Matrix
open scoped Topology ContDiff Matrix.Norms.Elementwise

namespace RigidBodyFlatness.M3.HeightChart

variable {P : Plant} {j : MotionJet} {t : OutputJet} {φ : MotionJet → OutputJet}

/-- The four finite forward representatives of the explicitly chosen height construction. -/
def forward (P : Plant) (j : MotionJet) (i : Fin 3) (hi : (j.val.state.2.1 *ᵥ P.axis) i ≠ 0)
    (k : ℕ) (A : M2.AttitudePatch P.axis j.val.state.2.1) : Signal (plantGeometry P) j Four :=
  Signal.ofTuple (sourceFour P j i hi k A)

/-- Values recovered from the free height chart when evaluated along a physical output jet. -/
structure ForwardValues (P : Plant) (j : MotionJet) (i : Fin 3) (k : ℕ)
    (A : M2.AttitudePatch P.axis j.val.state.2.1) (t : OutputJet) (φ : MotionJet → OutputJet) : Prop where
  pivot_unit : IsUnit (pivot (freeGeometry.D t) (freeHeight P i t) k).det
  position : (fun z => (HeightChart.position P i k t).val (φ z)) =ᶠ[𝓝 j] fun z => z.val.state.1.1
  slopes : (fun z => (slopesOut P i k t).val (φ z)) =ᶠ[𝓝 j] fun z => M3.slopes i (z.val.state.2.1 *ᵥ P.axis)
  spin : (fun z => (spinOut P i k t).val (φ z)) =ᶠ[𝓝 j] fun z => A.spin z.val.state.2.1
  height : (fun z => (Signal.ofObs (freeHeight P i t)).val (φ z)) =ᶠ[𝓝 j]
    fun z => ((P.rhs z.val.state (z.val.rotor 0)).1.2 - P.gravity) i

/-- A pulled scalar equality compares the actual representative values near the source. -/
private theorem comp_germ (C : ContactMap (plantGeometry P) freeGeometry j t φ)
    {a : FreeObs t} {u : OutputJet → ℝ} {v : MotionJet → ℝ}
    (hu : Germ.ofFun u = a.val) (hv : (C.pull a).val = Germ.ofFun v) :
    (fun z => u (φ z)) =ᶠ[𝓝 j] v :=
  Germ.coe_eq.mp ((congrArg (fun q : Germ (𝓝 t) ℝ => q.compTendsto φ C.tends) hu).trans hv)

/-- Genuine pullback of the four chosen coordinates gives the expected retained height,
ensures the target minor is a unit and decodes the actual source coordinates at every nearby jet. -/
theorem forward_values (P : Plant) (j : MotionJet) (hC : P.coupling = 0) (i : Fin 3)
    (hi : (j.val.state.2.1 *ᵥ P.axis) i ≠ 0) (k : ℕ)
    (ok : IsUnit (pivot ((plantGeometry P).D j) (sourceForce P j i) k).det)
    (A : M2.AttitudePatch P.axis j.val.state.2.1) :
    let F := forward P j i hi k A
    ForwardValues P j i k A (outputSignalJet F j) (outputSignalJet F) := by
  let F := forward P j i hi k A
  let t := outputSignalJet F j
  let C := outputSignalContact F
  let D := freeGeometry.D t
  let E := (plantGeometry P).D j
  have coords (l : Fin 4) : C.pull (freeCoord t l) = sourceFour P j i hi k A l :=
    (outputSignalContact_coords F l).trans (ofTuple_coord _ l)
  have h0 : C.pull (freeCoord t 0) = sourcePos P j i := coords 0
  have hforce : C.pull (freeHeight P i t) = sourceForce P j i := by
    have e := map_force D E C.pull.toRingHom C.pull_D (gravity P _ i) (freeCoord t 0)
    change C.pull (freeHeight P i t) = force E (C.pull (gravity P _ i)) (C.pull (freeCoord t 0)) at e
    rw [h0,C.pull.commutes] at e
    exact e.trans (by simp [force,E,D_sourcePos,D_sourceVel])
  have m := map_pivot D E C.pull.toRingHom C.pull_D (freeHeight P i t) k
  rw [show C.pull.toRingHom (freeHeight P i t) = _ from hforce] at m
  have md : C.pull (pivot D (freeHeight P i t) k).det = (pivot E (sourceForce P j i) k).det :=
    (C.pull.toRingHom.map_det _).trans (congrArg Matrix.det m)
  have targetOK : IsUnit (pivot D (freeHeight P i t) k).det := by
    apply freeGeometry.unit_of_eval
    rw [← C.eval_pull, md]
    exact (ok.map ((plantGeometry P).eval j)).ne_zero
  have hg : C.pull.toRingHom ∘ gravity P (FreeObs t) = gravity P (SourceObs P j) :=
    funext fun l => C.pull.commutes (P.gravity l)
  have hy : C.pull.toRingHom ∘ freeCoord t = sourceFour P j i hi k A := funext coords
  have unpacked := map_recover D E C.pull.toRingHom C.pull_D (gravity P _) i k (freeCoord t) targetOK
  rw [hg,hy,recover_sourceFour P j hC i hi k ok A] at unpacked
  let z := unpack P i k t
  have p₁ : C.pull z.1.1 = sourcePos P j (i.succAbove 0) := congrArg (fun v => v.1.1) unpacked
  have p₂ : C.pull z.2.1.1 = sourcePos P j (i.succAbove 1) := congrArg (fun v => v.2.1.1) unpacked
  have s₁ : C.pull z.1.2 = sourceSlope P j i hi 0 := congrArg (fun v => v.1.2) unpacked
  have s₂ : C.pull z.2.1.2 = sourceSlope P j i hi 1 := congrArg (fun v => v.2.1.2) unpacked
  have spin : C.pull z.2.2 = sourceSpin P j A := congrArg (fun v => v.2.2) unpacked
  have hpos (a : Fin 3) : C.pull (pos i (freeCoord t 0) z a) = sourcePos P j a := by
    refine Fin.succAboveCases i ?_ (fun l => ?_) a
    · simpa [pos] using h0
    · rw [pos, Fin.insertNth_apply_succAbove]; fin_cases l
      · exact p₁
      · exact p₂
  have hsl (l : Fin 2) : C.pull (slope z l) = sourceSlope P j i hi l := by
    fin_cases l
    · exact s₁
    · exact s₂
  refine ⟨targetOK, ?_, ?_, ?_, ?_⟩
  · have ep (a : Fin 3) : ∀ᶠ x in 𝓝 j, (position P i k t).val (outputSignalJet F x) a =
        x.val.state.1.1 a := comp_germ C (Signal.ofTuple_germ _ a) (congrArg Subtype.val (hpos a))
    exact (eventually_all.mpr ep).mono fun _ h => funext h
  · have es (l : Fin 2) : ∀ᶠ x in 𝓝 j, (slopesOut P i k t).val (outputSignalJet F x) l =
        M3.slopes i (x.val.state.2.1 *ᵥ P.axis) l :=
      comp_germ C (Signal.ofTuple_germ _ l) (congrArg Subtype.val (hsl l))
    exact (eventually_all.mpr es).mono fun _ h => funext h
  · exact comp_germ C (congrArg Subtype.val (Signal.obs_ofObs _)) (congrArg Subtype.val spin)
  · exact comp_germ C (congrArg Subtype.val (Signal.obs_ofObs _)) (congrArg Subtype.val hforce)

end RigidBodyFlatness.M3.HeightChart
