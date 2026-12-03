/- Two independent second-output attitude directions forced by free spatial translations at a rest jet. -/
module
public import RigidBodyFlatness.M4RestEquation
public import RigidBodyFlatness.M4PlanarFrameExists
public import RigidBodyFlatness.ChartBridge
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace RigidBodyFlatness.M4
open M3 M3.Necessary Matrix Filter Lower
open scoped Topology ContDiff Matrix.Norms.Elementwise

/-- Translate only the physical position. The differential of the shifted reconstruction
therefore has a fixed-time antecedent for every projected spatial translation. -/
private theorem translation_lift {P : Plant} {j : MotionJet} (C : FlatChart P j) (β : ℝ)
    (L : V3 →L[ℝ] V3) (g : FreeLevel 2 → V3)
    (hs : DifferentiableAt ℝ g (freePrefix 2 (C.toChartMaps.toOutput P j.val)))
    (he : (fun z => L (shifted C β z)) =ᶠ[𝓝 (C.toChartMaps.toOutput P j.val)] fun z => g (freePrefix 2 z))
    (v : V3) : ∃ W : FreeLevel 2, W.1=0 ∧ fderiv ℝ g (freePrefix 2 (C.toChartMaps.toOutput P j.val)) W = L v := by
  let move (d : V3) : MotionJet := ⟨{j.val with state := ((j.val.state.1.1+d,j.val.state.1.2),j.val.state.2)},j.property⟩
  have center : (move 0).val = j.val := by simp [move]
  have pref (k : ℕ) : ContDiff ℝ ∞ (fun d => motionPrefix k (move d).val) := by
    unfold move motionPrefix; dsimp; fun_prop
  have ct : Tendsto move (𝓝 0) (𝓝 j) := by
    apply tendsto_subtype_rng.mpr
    apply coordinates_inducing.tendsto_nhds_iff.mpr
    rw [← center]
    exact (show Continuous (fun d => motionCoordinates (move d).val) by
      unfold move motionCoordinates; dsimp; fun_prop).tendsto 0
  have dom : ∀ᶠ z : MotionJet in 𝓝 j, C.source.onMotion z.val :=
    (C.source.isOpen_base.preimage ((plantGeometry P).continuous_pref C.source.depth)).mem_nhds C.at_reference
  let out (d) := C.toChartMaps.toOutput P (move d).val
  let seq (d : V3) (i : Fin 3) := (out d).2 i.val
  have hd : DifferentiableAt ℝ seq 0 := by
    apply differentiableAt_pi.mpr
    intro i
    have h := Prolongation.smooth_plantIter P C.forwardLevel C.forward j.val
      (C.forward_smooth j C.at_reference) i.val
    rw [← center] at h
    exact (h.comp 0 (pref _).contDiffAt).differentiableAt (by simp)
  let Φ := fun d : V3 => (j.val.time,seq d)
  have p0 : Φ 0 = freePrefix 2 (C.toChartMaps.toOutput P j.val) :=
    congrArg (fun z => freePrefix 2 (C.toChartMaps.toOutput P z)) center
  have recov : g ∘ Φ =ᶠ[𝓝 0] fun d => L (j.val.state.1.1+d+β • (j.val.state.2.1 *ᵥ P.axis)) := by
    have hc := (forward_continuousAt C.toChartMaps P j (C.forward_smooth j C.at_reference)).tendsto
    filter_upwards [ct.eventually dom,(hc.comp ct).eventually he] with d h e
    change g (freePrefix 2 (out d)) = _
    apply e.symm.trans
    exact congrArg (fun z : MotionData => L (z.state.1.1 + β • (z.state.2.1 *ᵥ P.axis))) (C.recover_motion (move d) h)
  have direct : HasFDerivAt (fun d => L (j.val.state.1.1+d+β • (j.val.state.2.1 *ᵥ P.axis))) L 0 := by
    simpa using L.hasFDerivAt.comp 0 (((hasFDerivAt_const (𝕜:=ℝ) j.val.state.1.1 (0:V3)).add
      (hasFDerivAt_id (𝕜:=ℝ) (0:V3))).add_const (β • (j.val.state.2.1 *ᵥ P.axis)))
  have dh := (hasFDerivAt_const (𝕜:=ℝ) j.val.time (0:V3)).prodMk hd.hasFDerivAt
  have hΦ : DifferentiableAt ℝ g (Φ 0) := p0.symm ▸ hs
  have e := (hΦ.hasFDerivAt.comp (f:=Φ) 0 dh).unique (direct.congr_of_eventuallyEq recov)
  refine ⟨(0,fderiv ℝ seq 0 v),rfl,?_⟩
  simpa [p0,ContinuousLinearMap.comp_apply] using congrArg (fun A : V3 →L[ℝ] V3 => A v) e

/-- A zero-time vector at J² is the sum of its three independently variable slots. -/
private theorem split_slots (W : FreeLevel 2) (hW : W.1=0) :
    W = slot 2 0 (W.2 0) + slot 2 1 (W.2 1) + slot 2 2 (W.2 2) := by
  refine Prod.ext (by simpa [slot] using hW) (funext fun i => ?_)
  fin_cases i <;> simp [slot]

/-- For any chosen fixed transverse linear readout, spatial translations are produced
by the actual second-output vertical derivative of the space-fixed thrust direction. -/
theorem transverse_surjection {P : Plant} {j : MotionJet} (C : FlatChart P j) (β : ℝ)
    (hMc : P.mass⁻¹ • (P.coupling * P.inertia) = β • hat P.axis)
    (hj : ConstantAttitude P j) (ho : C.CompleteOrderLE 4)
    (L : V3 →L[ℝ] V3) (hL : L (j.val.state.2.1 *ᵥ P.axis) = 0) (v : V3) :
    let y := C.toChartMaps.toOutput P j.val
    ∃ u : Four, L v = centerThrust P j • L (vert 2 u (axis C) y) := by
  let y := C.toChartMaps.toOutput P j.val
  have hy : C.target.onOutput y := C.forward_into j C.at_reference
  obtain ⟨U,g,hm,rep⟩ := OrderBridge.orderFour_configuration P j C ho y hy
  have dom : ∀ᶠ z in 𝓝 y, U.onOutput z :=
    (U.isOpen_base.preimage (freeGeometry.continuous_pref U.depth)).mem_nhds hm
  let f (z) := L (shifted C β z)
  let b (z) := L (axis C z)
  let fg (a : FreeLevel 2) := L ((g a).1 + β • (axisRead P.axis) (g a).2)
  let bg (a : FreeLevel 2) := L ((axisRead P.axis) (g a).2)
  have fs : ∀ᶠ z in 𝓝 y, ContDiffAt ℝ ∞ fg (freePrefix 2 z) := dom.mono fun z h =>
    L.contDiff.contDiffAt.comp _ ((rep z h).2.1.fst.add (((axisRead P.axis).contDiff.contDiffAt.comp _
      (rep z h).2.1.snd).const_smul β))
  have bs : ∀ᶠ z in 𝓝 y, ContDiffAt ℝ ∞ bg (freePrefix 2 z) := dom.mono fun z h =>
    L.contDiff.contDiffAt.comp _ ((axisRead P.axis).contDiff.contDiffAt.comp _ (rep z h).2.1.snd)
  have ef : f =ᶠ[𝓝 y] fun z => fg (freePrefix 2 z) := dom.mono fun z h =>
    congrArg (fun a : V3 × Mat3 => L (a.1 + β • (a.2 *ᵥ P.axis))) (rep z h).2.2.symm
  have eb : b =ᶠ[𝓝 y] fun z => bg (freePrefix 2 z) := dom.mono fun z h =>
    congrArg (fun a : V3 × Mat3 => L (a.2 *ᵥ P.axis)) (rep z h).2.2.symm
  have ofn : Observable y f := ⟨2,fg,fs,ef⟩
  have d (u : Four) := rest_descent C u ofn (fun _ h => along_le C (above_two fg fs ef h u))
    (fun _ h => along_le C (above_two bg bs eb h u)) (rest_shifted_variation C β hMc L hL · u)
  have vr (k : ℕ) (u : Four) : vert k u f y = fderiv ℝ fg (freePrefix 2 y) (slot 2 k u) :=
    ((vert_congr ef k u).self_of_nhds).trans (vert_rep _ _ _ _ _ (fs.self_of_nhds.differentiableAt (by simp)))
  obtain ⟨W,hw,hv⟩ := translation_lift C β L fg (fs.self_of_nhds.differentiableAt (by simp)) ef v
  rw [split_slots W hw,map_add,map_add,← vr,← vr,← vr,
    along_self C hj (d (W.2 1)).2.1,along_self C hj (d (W.2 2)).1] at hv
  have e₀ := along_self C hj (d (W.2 0)).2.2
  have oa : Observable y (axis C) := ((raw_obs C hy).map (fun a => a.1.2.1) (by fun_prop)).map
    (axisRead P.axis) (axisRead P.axis).contDiff
  have back := C.recover_motion j C.at_reference
  have thrust_eq : thrust C y = centerThrust P j := congrArg (fun z : MotionData => P.thrust (z.rotor 0)) back
  refine ⟨W.2 0,?_⟩
  change L v = centerThrust P j • L (vert 2 (W.2 0) (axis C) y)
  calc
    _ = vert 0 (W.2 0) f y := by simpa using hv.symm
    _ = thrust C y • vert 2 (W.2 0) b y := e₀
    _ = _ := by rw [thrust_eq,vert_linear oa L]

/-- Every hypothetical order-four inverse has two independent body attitude differentials
in the second output slot at a constant-attitude jet. -/
theorem rank_two_body (P : Plant) (j : MotionJet) (β : ℝ) (hp : Planar P β)
    (hj : ConstantAttitude P j) (_hμ : centerThrust P j ≠ 0)
    (C : FlatChart P j) (ho : C.CompleteOrderLE 4) :
    let y := C.toChartMaps.toOutput P j.val
    let R := fun z => (C.toChartMaps.toMotion z).state.2.1
    ∃ U V : Four, (M2.vee ((R y)ᵀ * vert 2 U R y)) ⨯₃ (M2.vee ((R y)ᵀ * vert 2 V R y)) ≠ 0 := by
  obtain ⟨F⟩ := exists_planarFrame P hp.1 hp.2.1
  let y := C.toChartMaps.toOutput P j.val
  let S := j.val.state.2.1 * F.E
  have proper : ProperRotation S := M2.rotation_mul j.property F.proper
  let proj : Mat3 := !![1,0,0;0,1,0;0,0,0]
  let L := (proj * Sᵀ).mulVecLin.toContinuousLinearMap
  have calcL (v : V3) : L (S *ᵥ v) = proj *ᵥ v := by
    change (proj * Sᵀ) *ᵥ (S *ᵥ v) = _
    rw [mulVec_mulVec,Matrix.mul_assoc,proper.1,mul_one]
  have ax : S *ᵥ e3 = j.val.state.2.1 *ᵥ P.axis := by rw [← F.axis,mulVec_mulVec]
  have hL : L (j.val.state.2.1 *ᵥ P.axis) = 0 := by
    rw [← ax,calcL]; ext i; fin_cases i <;> simp [proj,e3]
  let d (u : Four) := M2.vee ((rot C y)ᵀ * vert 2 u (rot C) y)
  let A : V3 →ₗ[ℝ] V3 := centerThrust P j • (L.toLinearMap.comp
    ((rot C y).mulVecLin.comp (-crossProduct P.axis)))
  have hy : C.target.onOutput y := C.forward_into j C.at_reference
  have oR : Observable y (rot C) := (raw_obs C hy).map (fun a => a.1.2.1) (by fun_prop)
  have image (u : Four) : centerThrust P j • L (vert 2 u (axis C) y) = A (d u) := by
    have h := M2.rotation_tangent (oR.vert_deriv 2 u) ((verticalLine_tendsto 2 u y).eventually
      ((target_mem C hy).mono fun z hz => C.physical z hz))
    have cent : verticalLine 2 u y 0 = y := by simp [verticalLine]
    rw [cent] at h
    have e := vert_linear oR (axisRead P.axis) 2 u
    change vert 2 u (axis C) y = vert 2 u (rot C) y *ᵥ P.axis at e
    rw [e,h,← mulVec_mulVec,M4.hat_action]
    change _ = centerThrust P j • L (rot C y *ᵥ (-(P.axis ⨯₃ d u)))
    rw [← cross_anticomm]
  have get (v : V3) : ∃ u, A (d u) = proj *ᵥ v := by
    obtain ⟨u,h⟩ := transverse_surjection C β hp.2.2.1 hj ho L hL (S *ᵥ v)
    exact ⟨u,(image u).symm.trans (h.symm.trans (calcL v))⟩
  obtain ⟨u,hu⟩ := get e1
  obtain ⟨v,hv⟩ := get e2
  refine ⟨u,v,crossProduct_ne_zero_iff_linearIndependent.mpr (LinearIndependent.of_comp A ?_)⟩
  have e : A ∘ ![d u,d v] = ![proj *ᵥ e1,proj *ᵥ e2] := by funext i; fin_cases i; exact hu; exact hv
  rw [e,← crossProduct_ne_zero_iff_linearIndependent]
  intro hx
  have := congrFun hx 2
  norm_num [proj,e1,e2,cross_apply] at this

end RigidBodyFlatness.M4
