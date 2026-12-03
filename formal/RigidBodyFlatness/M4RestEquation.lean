/- Derive the shifted Newton equation and its transverse first variation from any genuine flat chart. -/
module
public import RigidBodyFlatness.M4RestDescent
public import RigidBodyFlatness.M4ChartKinematics
public import RigidBodyFlatness.M4PlanarForce
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace RigidBodyFlatness.M4.Lower
open Matrix Filter M3 M3.Necessary
open scoped Topology ContDiff Matrix.Norms.Elementwise

variable {P : Plant} {j : MotionJet} (C : FlatChart P j)

/-- Local coordinates reconstructed from the complete inverse. -/
abbrev rot (z : OutputJet) := (C.toChartMaps.toMotion z).state.2.1
/-- The space-fixed thrust direction in the chart. -/
abbrev axis (z : OutputJet) := rot C z *ᵥ P.axis
/-- Spatial position with the physical skew-coupling shift. -/
def shifted (β : ℝ) (z : OutputJet) := (C.toChartMaps.toMotion z).state.1.1 + β • axis C z
/-- Actual center thrust reconstructed from the original rotors. -/
abbrev thrust (z : OutputJet) := P.thrust ((C.toChartMaps.toMotion z).rotor 0)

/-- The chart reference belongs to an open cylinder on either side. -/
theorem target_mem {y : OutputJet} (hy : C.target.onOutput y) : ∀ᶠ z in 𝓝 y, C.target.onOutput z :=
  (C.target.isOpen_base.preimage (freeGeometry.continuous_pref C.target.depth)).mem_nhds hy

/-- The complete raw state and raw controls are finite smooth observables at chart points. -/
theorem raw_obs {y : OutputJet} (hy : C.target.onOutput y) :
    Observable y (fun z => ((C.toChartMaps.toMotion z).state,(C.toChartMaps.toMotion z).rotor 0)) :=
  ⟨C.inverseLevel,C.inverse,(target_mem C hy).mono fun z hz => C.inverse_smooth z hz,.rfl⟩

/-- Two Cartan differentiations of the shifted position give the physical raw control equation. -/
theorem chart_shifted (β : ℝ) (hMc : P.mass⁻¹ • (P.coupling * P.inertia) = β • hat P.axis)
    {y : OutputJet} (hy : C.target.onOutput y) :
    total (total (shifted C β)) =ᶠ[𝓝 y] fun z => P.gravity + thrust C z • axis C z +
      rot C z *ᵥ Q P (C.toChartMaps.toMotion z).state.2.2 := by
  let m := C.toChartMaps.toMotion
  let w (z) := (m z).state.2.2
  let v (z) := (m z).state.1.2
  let curve (z : OutputJet) (hz : C.target.onOutput z) := (timeLine_curve z).toMotion P C.toChartMaps
    (C.inverse_smooth z hz) (C.dynamics z hz)
  have first : total (shifted C β) =ᶠ[𝓝 y] fun z => v z + β • (rot C z *ᵥ (w z ⨯₃ P.axis)) := by
    filter_upwards [target_mem C hy] with z hz
    have s := (curve z hz).state
    have a := deriv_mulVec s.snd.fst (hasDerivAt_const (0:ℝ) P.axis)
    have dp : HasDerivAt (fun t => (m (timeLine z t)).state.1.1) (v z) 0 := s.fst.fst
    have h := (dp.add (a.const_smul β)).deriv
    change total (shifted C β) z = _
    simpa only [total,shifted,axis,rot,m,w,Pi.add_def,Pi.smul_def,mulVec_zero,add_zero,
      Plant.rhs,← mulVec_mulVec,M4.hat_action] using h
  filter_upwards [total_congr first,target_mem C hy] with z hd hz
  rw [hd]
  have s := (curve z hz).state
  have c := deriv_cross s.snd.snd (hasDerivAt_const (0:ℝ) P.axis)
  have a := deriv_mulVec s.snd.fst c
  have dv : HasDerivAt (fun t => v (timeLine z t)) (P.rhs (m z).state ((m z).rotor 0)).1.2 0 := s.fst.snd
  have h := (dv.add (a.const_smul β)).deriv
  apply h.trans
  rw [(timeLine_curve z).center]
  let x := (m z).state
  let u := (m z).rotor 0
  change (P.rhs x u).1.2 + β • ((x.2.1 * hat x.2.2) *ᵥ (x.2.2 ⨯₃ P.axis) +
    x.2.1 *ᵥ ((P.rhs x u).2.2 ⨯₃ P.axis + x.2.2 ⨯₃ 0)) = _
  rw [map_zero,add_zero,← mulVec_mulVec,M4.hat_action,← mulVec_add]
  have he := shifted_force_Q P β hMc x u
  change _ = P.gravity + P.thrust u • (x.2.1 *ᵥ P.axis) + x.2.1 *ᵥ Q P x.2.2
  abel_nf at he ⊢
  linear_combination (norm := abel) he

/-- The quadratic inertial force and its entire first variation vanish at zero angular velocity. -/
theorem deriv_Q_zero {w : ℝ → V3} {v : V3} {t : ℝ} (hw : HasDerivAt w v t) (hz : w t = 0) :
    HasDerivAt (fun s => Q P (w s)) 0 t := by
  let A := P.mass⁻¹ • (P.coupling * P.inertia)
  have mat (T : Mat3) {f : ℝ → V3} {b : V3} (hd : HasDerivAt f b t) :
      HasDerivAt (fun s => T *ᵥ f s) (T *ᵥ b) t := T.mulVecLin.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hd
  have h := (mat A (mat P.inertia⁻¹ (deriv_cross hw (mat P.inertia hw)))).sub
    (deriv_cross hw (mat A hw))
  simpa only [Q,A,Pi.sub_def,hz,mulVec_zero,map_zero,LinearMap.zero_apply,zero_add,sub_zero] using h

/-- Project the vertical variation at every nearby torque-free jet onto any fixed transverse readout. -/
theorem rest_shifted_variation (β : ℝ) (hMc : P.mass⁻¹ • (P.coupling * P.inertia) = β • hat P.axis)
    (L : V3 →L[ℝ] V3) (hL : L (j.val.state.2.1 *ᵥ P.axis) = 0) (k : ℕ) (u : Four) :
    vert k u (total (total (fun z => L (shifted C β z)))) =ᶠ[along C]
      fun z => thrust C z • vert k u (fun z => L (axis C z)) z := by
  let out (z : MotionJet) := C.toChartMaps.toOutput P z.val
  have dom : ∀ᶠ z : MotionJet in 𝓝 j, C.source.onMotion z.val :=
    (C.source.isOpen_base.preimage ((plantGeometry P).continuous_pref C.source.depth)).mem_nhds C.at_reference
  apply eventually_nhdsWithin_iff.mpr
  filter_upwards [dom] with z hz hrest
  let y := out z
  have hy : C.target.onOutput y := C.forward_into z hz
  have back : C.toChartMaps.toMotion y = z.val := C.recover_motion z hz
  have o := raw_obs C hy
  let w (l : OutputJet) := (C.toChartMaps.toMotion l).state.2.2
  have ow : Observable y w := o.map (fun a => a.1.2.2) (by fun_prop)
  have oR : Observable y (rot C) := o.map (fun a => a.1.2.1) (by fun_prop)
  have op := o.map (fun a => a.1.1.1) (by fun_prop)
  have oa : Observable y (axis C) := oR.map (axisRead P.axis) (axisRead P.axis).contDiff
  have om : Observable y (thrust C) := o.map
    (fun a => ((M2.controlEquiv P) a.2).1) ((M2.controlEquiv P).contDiff.comp contDiff_snd).fst
  have oq : Observable y (shifted C β) := op.add (oa.map (β • ·) (by fun_prop))
  have comm {f : OutputJet → V3} (hf : Observable y f) :
      total (fun z => L (f z)) =ᶠ[𝓝 y] fun z => L (total f z) :=
    hf.near.mono fun _ h => (L.hasFDerivAt.comp_hasDerivAt 0 h.time_deriv).deriv
  let H (s : OutputJet) := P.gravity + thrust C s • axis C s + rot C s *ᵥ Q P (w s)
  have eq : total (total (fun z => L (shifted C β z))) =ᶠ[𝓝 y] fun s => L (H s) :=
    ((total_congr (comm oq)).trans (comm oq.total)).trans ((chart_shifted C β hMc hy).fun_comp L)
  let γ := verticalLine k u y
  have cent : γ 0 = y := by simp [γ,verticalLine]
  have hw : w (γ 0) = 0 := by rw [cent]; change (C.toChartMaps.toMotion y).state.2.2 = 0; rw [back]; exact hrest.2.1
  have ha : L (axis C y) = 0 := by change L ((C.toChartMaps.toMotion y).state.2.1 *ᵥ P.axis) = 0; rw [back,hrest.1,hL]
  have dQ := deriv_Q_zero (P:=P) (ow.vert_deriv k u) hw
  have dR := deriv_mulVec (oR.vert_deriv k u) dQ
  have dh := ((hasDerivAt_const (0 : ℝ) P.gravity).add
    ((om.vert_deriv k u).smul (oa.vert_deriv k u))).add dR
  have dL := (L.hasFDerivAt.comp_hasDerivAt 0 dh).deriv
  change vert k u _ y = _
  rw [(vert_congr eq k u).self_of_nhds,vert_linear oa L]
  apply dL.trans
  change L (0 + (thrust C (γ 0) • vert k u (axis C) y + vert k u (thrust C) y • axis C (γ 0)) +
    (vert k u (rot C) y *ᵥ Q P (w (γ 0)) + rot C (γ 0) *ᵥ 0)) = _
  rw [hw,cent]
  simp [Q,ha]
  rfl

end RigidBodyFlatness.M4.Lower
