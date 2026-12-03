/- A formally zero parallel-thrust jet can be flat only if its original six-dimensional axis span is full. -/
module
public import RigidBodyFlatness.M3NecessaryPlant

@[expose] public section
noncomputable section
open Filter Matrix
open scoped Topology ContDiff Matrix.Norms.Elementwise

namespace RigidBodyFlatness.M3

open Necessary

/-- Independent variations of the initial position and velocity are legitimate at fixed
attitude and fixed rotor jet. Differentiating physical recovery realizes all six directions. -/
theorem translation_variations_surjective {P : Plant} {j : MotionJet} (C : FlatChart P j)
    (w : V3 × V3) : ∃ d : FreeLevel C.inverseLevel, d.1 = 0 ∧
      fderiv ℝ (fun z => (C.inverse z).1.1) (freePrefix C.inverseLevel (C.toChartMaps.toOutput P j.val)) d = w := by
  let move (t : ℝ) : MotionJet :=
    ⟨{j.val with state := (j.val.state.1 + t • w, j.val.state.2)}, j.property⟩
  have hj : (move 0).val = j.val := by simp [move]
  have hp (k : ℕ) : ContDiff ℝ ∞ (fun t => motionPrefix k (move t).val) := by
    unfold move motionPrefix; dsimp; fun_prop
  have hdom : ∀ᶠ t in 𝓝 0, C.source.onMotion (move t).val := by
    apply (C.source.isOpen_base.preimage (hp C.source.depth).continuous).mem_nhds
    change C.source.onMotion (move 0).val; rw [hj]; exact C.at_reference
  let seq (t : ℝ) (i : Fin (C.inverseLevel+1)) := (C.toChartMaps.toOutput P (move t).val).2 i.val
  have hd : DifferentiableAt ℝ seq 0 := by
    refine differentiableAt_pi.mpr fun i => ?_
    have h := Prolongation.smooth_plantIter P C.forwardLevel C.forward j.val
      (C.forward_smooth j C.at_reference) i.val
    rw [← hj] at h
    exact (h.comp 0 (hp _).contDiffAt).differentiableAt (by simp)
  let Φ := fun t : ℝ => (j.val.time, seq t)
  have hΦ : Φ 0 = freePrefix C.inverseLevel (C.toChartMaps.toOutput P j.val) :=
    congrArg (fun z => freePrefix C.inverseLevel (C.toChartMaps.toOutput P z)) hj
  have he : (fun t => (C.inverse (Φ t)).1.1) =ᶠ[𝓝 0] fun t => j.val.state.1 + t • w := by
    filter_upwards [hdom] with t ht
    exact congrArg (fun m : MotionData => m.state.1) (C.recover_motion (move t) ht)
  have hy := C.forward_into j C.at_reference
  have hs := ((C.inverse_smooth _ hy).fst.fst.differentiableAt (by simp)).hasFDerivAt
  have hΦ' : HasDerivAt Φ (0, deriv seq 0) 0 := (hasDerivAt_const 0 j.val.time).prodMk hd.hasDerivAt
  refine ⟨(0, deriv seq 0), rfl, ?_⟩
  exact (hs.comp_hasDerivAt_of_eq 0 hΦ' hΦ.symm).unique ((affine_deriv j.val.state.1 w).congr_of_eventuallyEq he)

/-- Decompose a variation with fixed time into its entire finite set of independent slots. -/
private theorem sum_slots (n : ℕ) (d : FreeLevel n) (hd : d.1 = 0) :
    d = ∑ i : Fin (n+1), slot n i.val (d.2 i) := by
  let inc := ContinuousLinearMap.inr ℝ ℝ (Fin (n+1) → Four)
  have hsum : (∑ i, Pi.single i (d.2 i)) = d.2 := Finset.univ_sum_single _
  calc
    d = inc d.2 := Prod.ext hd rfl
    _ = inc (∑ i, Pi.single i (d.2 i)) := congrArg inc hsum.symm
    _ = ∑ i, inc (Pi.single i (d.2 i)) := map_sum inc _ _
    _ = _ := by
      refine Finset.sum_congr rfl fun i _ => Prod.ext rfl ?_
      funext j; change (Pi.single i (d.2 i) : Fin (n+1) → Four) j = (if j.val = i.val then d.2 i else 0)
      by_cases h : j = i
      · subst j; simp
      · simp [h, Fin.val_ne_of_ne h]

/-- The original axis columns span all translation variations at a flat, formally
zero-thrust jet. Center vanishing is used at every derivative and nowhere as a neighborhood identity. -/
theorem parallel_flat_zero_full_axisSpan (P : Plant) (j : MotionJet) (hC : P.coupling = 0)
    (flat : FlatAt P j) (hμ : ∀ k, P.thrust (j.val.rotor k) = 0) :
    Submodule.span ℝ (Set.range fun k => axisColumn P k (motionPrefix k j.val)) = ⊤ := by
  obtain ⟨C⟩ := flat
  let y := C.toChartMaps.toOutput P j.val
  let q := C.inverseLevel
  let f := fun a => (C.inverse a).1.1
  have hy : C.target.onOutput y := C.forward_into j C.at_reference
  have recover : C.toChartMaps.toMotion y = j.val := C.recover_motion j C.at_reference
  let W := Submodule.span ℝ (Set.range fun k => axisColumn P k (motionPrefix k j.val))
  have hcol (i : Fin (q+1)) (u : Four) : fderiv ℝ f (freePrefix q y) (slot q i.val u) ∈ W := by
    have he := (actual_expansion C hC y hy u i).mem_span (fun k => by rw [recover]; exact hμ k)
    change vert i.val u (fun z => f (freePrefix q z)) y ∈ _ at he
    rw [vert_rep q i.val u f y ((C.inverse_smooth y hy).fst.fst.differentiableAt (by simp)), recover] at he
    exact he
  apply top_unique
  intro w _
  obtain ⟨d, hd, hw⟩ := translation_variations_surjective C w
  change fderiv ℝ f (freePrefix q y) d = w at hw
  rw [← hw, sum_slots q d hd, map_sum]
  exact W.sum_mem fun i _ => hcol i (d.2 i)

/-- The necessary direction of `thm:parallel` holds for every actual flat chart. -/
theorem parallel_flat_axis_or_finite (P : Plant) (j : MotionJet) (hC : P.coupling = 0)
    (flat : FlatAt P j) : axisRank P j = 6 ∨ FiniteThrustOrder P j := by
  by_cases h : FiniteThrustOrder P j
  · exact Or.inr h
  have hz (k : ℕ) : P.thrust (j.val.rotor k) = 0 := by
    by_contra hn; exact h ⟨k, hn⟩
  left; unfold axisRank; rw [parallel_flat_zero_full_axisSpan P j hC flat hz]
  simp [V3, Module.finrank_prod]

/-- Intrinsic singularity at all formally zero-thrust, rank-deficient axis jets. -/
theorem parallel_rank_deficit_singular (P : Plant) (j : MotionJet) (hC : P.coupling = 0)
    (hr : axisRank P j < 6) (hμ : ∀ k, P.thrust (j.val.rotor k) = 0) : ¬ FlatAt P j := by
  intro flat
  rcases parallel_flat_axis_or_finite P j hC flat with h | ⟨k, hk⟩
  · omega
  · exact hk (hμ k)

/-- A nonzero affine covector annihilating the formal axis makes a zero-thrust jet
intrinsically singular, including smooth thrust histories flat to all orders at the center. -/
theorem parallel_affine_certificate_singular (P : Plant) (j : MotionJet) (hC : P.coupling = 0)
    (hμ : ∀ k, P.thrust (j.val.rotor k) = 0) (x v : V3) (hne : (x,v) ≠ (0,0))
    (hc : affineSignal x v (axisSeries P j.val) = 0) : ¬ FlatAt P j := by
  intro flat
  have hspan := parallel_flat_zero_full_axisSpan P j hC flat hμ
  have ha := (axis_affine_zero_iff P j.val x v).mp hc
  let L : (V3 × V3) →ₗ[ℝ] ℝ :=
    { toFun := fun w => dotProduct x w.2 - dotProduct v w.1
      map_add' := by intro a b; simp [dotProduct_add]; abel
      map_smul' := by intro t a; simp [dotProduct_smul, mul_sub] }
  have hle : Submodule.span ℝ (Set.range fun k => axisColumn P k (motionPrefix k j.val)) ≤ L.ker := by
    apply Submodule.span_le.mpr; rintro _ ⟨k, rfl⟩; exact ha k
  rw [hspan] at hle
  have hall (w : V3 × V3) : dotProduct x w.2 - dotProduct v w.1 = 0 := hle (show w ∈ (⊤ : Submodule ℝ _) from Submodule.mem_top)
  have hx : x = 0 := dotProduct_self_eq_zero.mp (by simpa using hall (0,x))
  have hv : v = 0 := dotProduct_self_eq_zero.mp (by simpa using hall (v,0))
  exact hne (Prod.ext hx hv)

end RigidBodyFlatness.M3
