/- Independent initial translations rule out complete inverses of order three for parallel thrust. -/
module

public import RigidBodyFlatness.OrderLowerState
public import RigidBodyFlatness.Statements

@[expose] public section
noncomputable section

open Filter
open scoped Topology ContDiff Matrix.Norms.Elementwise

namespace RigidBodyFlatness.M2

open WeightedObstruction

/-- Differentiating recovery along arbitrary initial translations makes all three
position directions realizable by variations of the free jet at fixed physical time. -/
theorem position_variations_surjective {P : Plant} {j : MotionJet} (C : FlatChart P j)
    (n : ℕ) (f : FreeLevel n → V3)
    (hs : DifferentiableAt ℝ f (freePrefix n (C.toChartMaps.toOutput P j.val)))
    (rep : ∀ y, C.target.onOutput y → f (freePrefix n y) = (C.toChartMaps.toMotion y).state.1.1)
    (w : V3) : ∃ u : FreeLevel n, u.1 = 0 ∧
      fderiv ℝ f (freePrefix n (C.toChartMaps.toOutput P j.val)) u = w := by
  let move (d : V3) : MotionJet :=
    ⟨{j.val with state := ((j.val.state.1.1 + d, j.val.state.1.2), j.val.state.2)}, j.property⟩
  have hj : (move 0).val = j.val := by simp [move]
  have hprefix (k : ℕ) : ContDiff ℝ ∞ (fun d => motionPrefix k (move d).val) := by
    unfold move motionPrefix; dsimp; fun_prop
  have hdom : ∀ᶠ d in 𝓝 (0 : V3), C.source.onMotion (move d).val := by
    apply (C.source.isOpen_base.preimage (hprefix C.source.depth).continuous).mem_nhds
    change C.source.onMotion (move 0).val; rw [hj]; exact C.at_reference
  let seq (d : V3) (i : Fin (n + 1)) := (C.toChartMaps.toOutput P (move d).val).2 i.val
  have hdseq : DifferentiableAt ℝ seq 0 := by
    apply differentiableAt_pi.mpr
    intro i
    have h := Prolongation.smooth_plantIter P C.forwardLevel C.forward j.val
      (C.forward_smooth j C.at_reference) i.val
    rw [← hj] at h
    exact (h.comp 0 (hprefix _).contDiffAt).differentiableAt (by simp)
  let Φ := fun d : V3 => (j.val.time, seq d)
  have hΦ : Φ 0 = freePrefix n (C.toChartMaps.toOutput P j.val) :=
    congrArg (fun k => freePrefix n (C.toChartMaps.toOutput P k)) hj
  have he : f ∘ Φ =ᶠ[𝓝 0] fun d => j.val.state.1.1 + d := by
    filter_upwards [hdom] with d hd
    change f (freePrefix n (C.toChartMaps.toOutput P (move d).val)) = _
    rw [rep _ (C.forward_into _ hd), C.recover_motion _ hd]
  have direct : HasFDerivAt (fun d => j.val.state.1.1 + d) (ContinuousLinearMap.id ℝ V3) 0 := by
    simpa using (hasFDerivAt_const (𝕜 := ℝ) j.val.state.1.1 (0 : V3)).add
      (hasFDerivAt_id (𝕜 := ℝ) (0 : V3))
  have dΦ := (hasFDerivAt_const (𝕜 := ℝ) j.val.time (0 : V3)).prodMk hdseq.hasFDerivAt
  have hfn : DifferentiableAt ℝ f (Φ 0) := hΦ.symm ▸ hs
  have dh := hfn.hasFDerivAt.comp (f := Φ) 0 dΦ
  have eq := dh.unique (direct.congr_of_eventuallyEq he)
  refine ⟨(0, fderiv ℝ seq 0 w), rfl, ?_⟩
  simpa [hΦ, ContinuousLinearMap.comp_apply] using
    congrArg (fun L : V3 →L[ℝ] V3 => L w) eq

/-- Any fixed-time variation splits into the five independent vertical derivative layers. -/
private theorem sum_slots (u : FreeLevel 4) (hu : u.1 = 0) : u = ∑ i, slot i (u.2 i) := by
  let inc := ContinuousLinearMap.inr ℝ ℝ (Fin 5 → Four)
  have sum_single : (∑ i, Pi.single i (u.2 i)) = u.2 := Finset.univ_sum_single _
  calc
    u = inc u.2 := Prod.ext hu rfl
    _ = inc (∑ i, Pi.single i (u.2 i)) := congrArg inc sum_single.symm
    _ = _ := map_sum inc _ _

/-- Every chart of the original parallel-thrust plant violates the proposed order-three
bound. This lower bound also applies at zero thrust whenever a chart exists there. -/
theorem parallel_not_orderThree (P : Plant) (j : MotionJet) (C : FlatChart P j)
    (hC : P.coupling = 0) : ¬ C.CompleteOrderLE 3 := by
  rintro ⟨g, hg⟩
  let y := C.toChartMaps.toOutput P j.val
  let x := freePrefix 4 y
  let p := fun z => (g (cutThree z)).1.1.1
  have hy : C.target.onOutput y := C.forward_into j C.at_reference
  obtain ⟨hs, he⟩ := orderThree_dynamics_germ C g hg y hy
  obtain ⟨W, hW, hslot⟩ := position_slots_in_proper_plane P hC g x hs he
  have hp : DifferentiableAt ℝ p x :=
    (hs.self_of_nhds.fst.fst.fst.comp x cutThree.contDiff.contDiffAt).differentiableAt (by simp)
  have hrep (z : OutputJet) (hz : C.target.onOutput z) :
      p (freePrefix 4 z) = (C.toChartMaps.toMotion z).state.1.1 :=
    congrArg (fun a : State × Four => a.1.1.1) (hg z hz).2
  apply hW
  apply top_unique
  intro w _
  obtain ⟨u, hu, hw⟩ := position_variations_surjective C 4 p hp hrep w
  rw [← hw, sum_slots u hu, map_sum]
  exact W.sum_mem fun i _ => hslot i (u.2 i)

/-- At either nonzero thrust sign, an arbitrary chart cannot have complete inverse order ≤ 3. -/
theorem parallel_nonzero_order_lower (P : Plant) (j : MotionJet) (C : FlatChart P j)
    (hC : P.coupling = 0) (_hμ : centerThrust P j ≠ 0) : ¬ C.CompleteOrderLE 3 :=
  parallel_not_orderThree P j C hC

end RigidBodyFlatness.M2
