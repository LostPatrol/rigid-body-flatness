/- Nonconsecutive raw axis columns give a unit determinant in the physical finite-observable ring. -/
module
public import RigidBodyFlatness.M3AxisChartShear
public import RigidBodyFlatness.M3Selection
public import RigidBodyFlatness.M3RankAxis
public import RigidBodyFlatness.M3Spaces
import Mathlib.Tactic

@[expose] public section
noncomputable section
open Filter Matrix
open scoped Topology ContDiff Matrix.Norms.Elementwise

namespace RigidBodyFlatness.M3.AxisChart

/-- Read one actual coordinate of a raw axis column in six-state position/velocity order. -/
def rawCoord (P : Plant) (k : ℕ) (r : StateSlot) (z : MotionLevel k) : ℝ :=
  r.elim (axisColumn P k z).1 (axisColumn P k z).2

theorem smooth_rawCoord (P : Plant) (k : ℕ) (r : StateSlot) (j : MotionJet) :
    ContDiffAt ℝ ∞ (rawCoord P k r) (motionPrefix k j.val) := by
  rcases r with i | i
  · exact contDiffAt_pi.mp (smooth_axisColumn P k j.val).fst i
  · exact contDiffAt_pi.mp (smooth_axisColumn P k j.val).snd i

/-- The actual raw axis column, as a finite smooth germ at the given motion jet. -/
def colObs (P : Plant) (j : MotionJet) (k : ℕ) (r : StateSlot) : SourceObs P j :=
  (plantGeometry P).ofRep j (rawCoord P k r) (Eventually.of_forall (smooth_rawCoord P k r))

/-- Three physical thrust-axis entries at all motions near the center. -/
def bodyAxisObs (P : Plant) (j : MotionJet) (l : Fin 3) : SourceObs P j := colObs P j 0 (.inr l)

private theorem total_rawCoord (P : Plant) (k : ℕ) (r : StateSlot) (x : MotionJet) :
    (plantGeometry P).total (rawCoord P k r) ((plantGeometry P).pref (k+1) x) =
    r.elim (plantD P k (axisColumn P k) (motionPrefix (k+1) x.val)).1
      (plantD P k (axisColumn P k) (motionPrefix (k+1) x.val)).2 := by
  let hp := ambientProbe_curve P x.val
  have hs := hp.deriv k (rawCoord P k r) ((smooth_rawCoord P k r x).differentiableAt (by simp))
  have hv := hp.deriv k (axisColumn P k) ((smooth_axisColumn P k x.val).differentiableAt (by simp))
  cases r with
  | inl i => exact hs.unique (hasDerivAt_pi.mp hv.fst i)
  | inr i => exact hs.unique (hasDerivAt_pi.mp hv.snd i)

private theorem deriv_colObs (P : Plant) (j : MotionJet) (k : ℕ) (r : StateSlot) :
    (((plantGeometry P).D j (colObs P j k r)).val) =
    Germ.ofFun (fun x : MotionJet => r.elim (plantD P k (axisColumn P k) (motionPrefix (k+1) x.val)).1
      (plantD P k (axisColumn P k) (motionPrefix (k+1) x.val)).2) := by
  rw [show ((plantGeometry P).D j (colObs P j k r)).val =
      (plantGeometry P).germD j ((plantGeometry P).represented j (rawCoord P k r)) from rfl,
    (plantGeometry P).germD_rep j (rawCoord P k r) (Eventually.of_forall (smooth_rawCoord P k r))]
  exact Germ.coe_eq.mpr (Eventually.of_forall (total_rawCoord P k r))

/-- In the ring used by the right inverse the very same raw column recursion holds before evaluation. -/
theorem columns_colObs (P : Plant) (j : MotionJet) (k : ℕ) (r : StateSlot) :
    M3Completion.columns ((plantGeometry P).D j) (drift _) (input (bodyAxisObs P j)) k r () =
      colObs P j k r := by
  induction k generalizing r with
  | zero =>
    cases r with
    | inl i => rfl
    | inr i => rfl
  | succ k ih =>
    let col := M3Completion.columns ((plantGeometry P).D j) (drift _) (input (bodyAxisObs P j)) k
    change ((drift _ *ᵥ (fun r => col r ())) r - (plantGeometry P).D j (col r ())) = colObs P j (k+1) r
    have hc : (fun r => col r ()) = colObs P j k := funext ih
    rw [hc, show col r () = colObs P j k r from ih r]
    apply Subtype.ext
    cases r with
    | inl i =>
      rw [drift_pos]
      change (colObs P j k (.inr i)).val - ((plantGeometry P).D j (colObs P j k (.inl i))).val = _
      rw [deriv_colObs]
      rfl
    | inr i =>
      rw [drift_vel]
      change 0 - ((plantGeometry P).D j (colObs P j k (.inr i))).val = _
      rw [deriv_colObs]
      rfl

/-- A selected real minor from rank six gives a unit before evaluating the source germs. -/
theorem exists_unit_pivot (P : Plant) (j : MotionJet) (hr : axisRank P j = 6) :
    ∃ (s : StateSlot ↪ ℕ), IsUnit (pivot ((plantGeometry P).D j) (bodyAxisObs P j) s).det := by
  classical
  let pack := (LinearEquiv.sumArrowLequivProdArrow (Fin 3) (Fin 3) ℝ ℝ).symm
  let e : StateSlot ≃ Fin 6 := finSumFinEquiv
  let L := pack.trans (LinearEquiv.piCongrLeft' ℝ (fun _ : StateSlot => ℝ) e)
  let c := fun k => axisColumn P k (motionPrefix k j.val)
  have hfull : Submodule.span ℝ (Set.range c) = ⊤ := Submodule.eq_top_of_finrank_eq (by
    simpa [axisRank, c, V3, Module.finrank_prod] using hr)
  have him : Submodule.span ℝ (Set.range (L ∘ c)) = ⊤ := by
    rw [Set.range_comp]
    change Submodule.span ℝ (L.toLinearMap '' Set.range c) = ⊤
    rw [← Submodule.map_span, hfull, Submodule.map_top]
    exact LinearMap.range_eq_top.mpr L.surjective
  obtain ⟨t, ht⟩ := exists_column_minor (L ∘ c) him
  let s := e.toEmbedding.trans t
  refine ⟨s, (plantGeometry P).unit_of_eval j ?_⟩
  rw [RingHom.map_det]
  have he : ((plantGeometry P).eval j).mapMatrix (pivot ((plantGeometry P).D j) (bodyAxisObs P j) s) =
      (Matrix.of fun i l => L (c (t l)) i).submatrix e e := by
    ext i l
    change (plantGeometry P).eval j (M3Completion.columns _ _ _ (s l) i ()) = _
    rw [columns_colObs]
    change _ = pack (c (s l)) (e.symm (e i))
    rw [e.symm_apply_apply]
    cases i <;> rfl
  rw [he, det_submatrix_equiv_self]
  exact ht

end RigidBodyFlatness.M3.AxisChart
