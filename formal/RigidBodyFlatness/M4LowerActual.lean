/- Put the true four-output chart, its order-two configurations, and the shifted Newton equation into S4. -/
module
public import RigidBodyFlatness.M4LowerRepresent
public import RigidBodyFlatness.M4ChartSource
public import RigidBodyFlatness.M4PlanarCoordinates
public import RigidBodyFlatness.M4Base
public import RigidBodyFlatness.ChartBridge
import all RigidBodyFlatness.AttitudePatch
import Mathlib.Tactic

@[expose] public section
noncomputable section
open Filter Matrix
open scoped Topology ContDiff Matrix.Norms.Elementwise
namespace RigidBodyFlatness.M4.Lower
open M3 M3.Necessary M3Completion
namespace ChartData
variable {P : Plant} {j : MotionJet} (C : FlatChart P j) {y : OutputJet} (hy : C.target.onOutput y)

/-- Every supplied open finite cylinder is a neighborhood in the actual output-jet product. -/
theorem dom (U : Cylinder FreeLevel) {x : OutputJet} (hx : U.onOutput x) : ∀ᶠ z in 𝓝 x, U.onOutput z :=
  (U.isOpen_base.preimage (freeGeometry.continuous_pref U.depth)).mem_nhds hx

/-- The actual reconstructed state as a finite smooth signal of free outputs. -/
def st : Signal freeGeometry y State :=
  ⟨C.inverseLevel,fun a => (C.inverse a).1,(dom C.target hy).mono fun z hz => (C.inverse_smooth z hz).fst⟩

/-- Attitude reconstructed from the raw inverse on its true target cylinder. -/
def r : Signal freeGeometry y Mat3 := (st C hy).map (fun s => s.2.1) (.of_forall fun _ => by fun_prop)
/-- Position of the original reconstructed body. -/
def p : Signal freeGeometry y V3 := (st C hy).map (fun s => s.1.1) (.of_forall fun _ => by fun_prop)
/-- Body angular velocity read from the reconstructed state. -/
def w : Signal freeGeometry y V3 := (st C hy).map (fun s => s.2.2) (.of_forall fun _ => by fun_prop)

/-- The shifted point in the unrestricted candidate chart. -/
def shifted (β : ℝ) := Chart.offset β (p C hy) (axisSignal (r C hy) P.axis)

/-- The common order-two representation applies to every smooth scalar function of (p,R). -/
theorem config_level (h4 : C.CompleteOrderLE 4) (f : V3 × Mat3 → ℝ) (hs : ContDiff ℝ ∞ f) :
    freeGeometry.HasLevel y (Germ.ofFun (fun z => f ((p C hy).val z,(r C hy).val z))) 2 := by
  obtain ⟨U,g,hU,hg⟩ := OrderBridge.orderFour_configuration P j C h4 y hy
  refine ⟨f ∘ g,(dom U hU).mono (fun z hz => hs.contDiffAt.comp _ (hg z hz).2.1),?_⟩
  exact Germ.coe_eq.mpr ((dom U hU).mono fun z hz => congrArg f (hg z hz).2.2)

/-- A physical source jet at the center of the candidate inverse, chosen from its own physicality. -/
def x : MotionJet := ⟨C.toChartMaps.toMotion y,C.physical y hy⟩

/-- The candidate inverse gives an actual contact map into the original plant, before order is used. -/
abbrev inv := inverseContact C.toChartMaps P (x C hy) y rfl
  ((dom C.target hy).mono fun z hz => C.inverse_smooth z hz)
  ((dom C.target hy).mono fun z hz => C.physical z hz)
  ((dom C.target hy).mono fun z hz => C.dynamics z hz)

/-- The physicalized target map is the actual candidate inverse on a neighborhood. -/
theorem inv_val : ∀ᶠ z in 𝓝 y, (physicalize (x C hy) (C.toChartMaps.toMotion z)).val = C.toChartMaps.toMotion z :=
  (dom C.target hy).mono fun z hz => physicalize_val _ (C.physical z hz)

/-- Pull back both derivatives of the source shifted-point identity to this arbitrary free chart. -/
theorem shifted_accel (F : PlanarFrame P) (β : ℝ) (h : Planar P β) :
    ∀ᶠ z in 𝓝 y, (shifted C hy β).dt.dt.val z - P.gravity = ((r C hy).val z * F.E) *ᵥ
      bodyForce F β (P.thrust ((C.toChartMaps.toMotion z).rotor 0)) (F.E.transpose *ᵥ (w C hy).val z) := by
  let X := x C hy
  let φ := fun z => physicalize X (C.toChartMaps.toMotion z)
  have er : (inv C hy).SignalRel (Chart.shiftedSource P X β) (shifted C hy β) := by
    filter_upwards [inv_val C hy] with z hz
    exact congrArg (fun a : MotionData => a.state.1.1 + β • (a.state.2.1 *ᵥ P.axis)) hz
  have hacc := er.dt.dt
  filter_upwards [hacc,(inv C hy).tends.eventually (Chart.shiftedSource_accel P X β),inv_val C hy] with z hq hd hp
  have hd' : (shifted C hy β).dt.dt.val z = _ := hq.symm.trans hd
  change (φ z).val = _ at hp
  change (shifted C hy β).dt.dt.val z =
    (P.rhs (φ z).val.state ((φ z).val.rotor 0)).1.2 + β • ((φ z).val.state.2.1 *ᵥ
      ((φ z).val.state.2.2 ⨯₃ ((φ z).val.state.2.2 ⨯₃ P.axis) +
        (P.rhs (φ z).val.state ((φ z).val.rotor 0)).2.2 ⨯₃ P.axis)) at hd'
  rw [hp] at hd'
  rw [hd',add_sub_right_comm]
  exact F.shifted_force β h.2.2.1 _ _

/-- Physical time derivative of the recovered rotation, obtained from the unmodified source plant. -/
theorem kinematics : ∀ᶠ z in 𝓝 y, (r C hy).dt.val z = (r C hy).val z * hat ((w C hy).val z) := by
  let X := x C hy
  have er : (inv C hy).SignalRel (AttitudeObs.plantRotation P X) (r C hy) :=
    (inv_val C hy).mono fun _ he => congrArg (fun a : MotionData => a.state.2.1) he
  filter_upwards [er.dt,(inv C hy).tends.eventually (Chart.source_kinematics P X),inv_val C hy] with z ht hx he
  exact (ht.symm.trans hx).trans (congrArg (fun a : MotionData => a.state.2.1 * hat a.state.2.2) he)

/-- Read coordinates of the adapted angular velocity and the two moving physical frame columns. -/
def bodyRate (F : PlanarFrame P) (k : Fin 3) : FreeObs y :=
  (w C hy).map (fun v => (F.E.transpose *ᵥ v) k) (.of_forall fun _ => by
    change ContDiffAt ℝ ∞ (fun v : V3 => ∑ i, F.E i k * v i) _; fun_prop) |>.obs

/-- A fixed body vector expressed in inertial coordinates. -/
def axisCol (c : V3) := axisSignal (r C hy) c

/-- The actual physical projected row in original coordinates at every nearby free jet. -/
theorem force_rows (F : PlanarFrame P) (β : ℝ) (h : Planar P β) :
    ∀ᶠ z in 𝓝 y,
      (axisCol C hy (F.E *ᵥ e1)).val z ⬝ᵥ ((shifted C hy β).dt.dt.val z - P.gravity) =
        binary (β*F.δ) (β*F.ε) ((F.E.transpose *ᵥ (w C hy).val z) 0) ((F.E.transpose *ᵥ (w C hy).val z) 2) ∧
      (axisCol C hy (F.E *ᵥ e2)).val z ⬝ᵥ ((shifted C hy β).dt.dt.val z - P.gravity) = 0 := by
  filter_upwards [shifted_accel C hy F β h,dom C.target hy] with z ha hz
  let S := (r C hy).val z * F.E
  have rot : ProperRotation S := M2.rotation_mul (C.physical z hz) F.proper
  have he (e : V3) : (axisCol C hy (F.E *ᵥ e)).val z = S *ᵥ e := mulVec_mulVec e ((r C hy).val z) F.E
  rw [ha,he,he]
  change (S *ᵥ e1) ⬝ᵥ (S *ᵥ _) = _ ∧ (S *ᵥ e2) ⬝ᵥ (S *ᵥ _) = _
  rw [M2.rotation_dot rot,M2.rotation_dot rot]
  simp [bodyForce,e1,e2,binary]; ring

/-- All entries in the rotation have effective output order at most two on the open chart. -/
theorem rot_level (h4 : C.CompleteOrderLE 4) (i l : Fin 3) :
    freeGeometry.HasLevel y (Represents.entry (r C hy) i l).val 2 :=
  config_level C hy h4 (fun pr => pr.2 i l) (by fun_prop)

/-- Each component of the shifted position has a representative through the second output derivative. -/
theorem pos_level (h4 : C.CompleteOrderLE 4) (β : ℝ) (i : Fin 3) :
    freeGeometry.HasLevel y ((shifted C hy β).coord i).val 2 := by
  apply config_level C hy h4 (fun pr => (pr.1 + β • (pr.2 *ᵥ P.axis)) i)
  simp [mulVec,dotProduct]; fun_prop

/-- Each component of a rotated body column inherits the same order-two bound. -/
theorem col_level (h4 : C.CompleteOrderLE 4) (c : V3) (i : Fin 3) :
    freeGeometry.HasLevel y ((axisCol C hy c).coord i).val 2 := by
  apply config_level C hy h4 (fun pr => (pr.2 *ᵥ c) i)
  simp [mulVec,dotProduct]; fun_prop

end ChartData
end RigidBodyFlatness.M4.Lower
