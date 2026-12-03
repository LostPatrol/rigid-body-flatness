/- Derive all position and axis coefficient bounds from the original rigid-body chart equation. -/
module

public import RigidBodyFlatness.OrderLowerCoordinates
public import RigidBodyFlatness.M2Allocation
public import RigidBodyFlatness.Prolongation
public import Mathlib.LinearAlgebra.Dimension.Constructions

@[expose] public section
noncomputable section

open Filter
open scoped Topology ContDiff Matrix.Norms.Elementwise

namespace RigidBodyFlatness.M2

open WeightedObstruction

/-- Position and velocity projections retain the three inertial components. -/
private def posMap : State →L[ℝ] V3 := (ContinuousLinearMap.fst ℝ V3 V3).comp
  (ContinuousLinearMap.fst ℝ (V3 × V3) (Mat3 × V3))

/-- Velocity is the second inertial state block. -/
private def velMap : State →L[ℝ] V3 := (ContinuousLinearMap.snd ℝ V3 V3).comp
  (ContinuousLinearMap.fst ℝ (V3 × V3) (Mat3 × V3))

/-- The inertial thrust axis is linear in the entries of the attitude matrix. -/
private def axisMap (P : Plant) : State →L[ℝ] V3 := LinearMap.toContinuousLinearMap
  { toFun := fun x => x.2.1.mulVec P.axis
    map_add' := fun x y => Matrix.add_mulVec x.2.1 y.2.1 P.axis
    map_smul' := fun c x => Matrix.smul_mulVec c x.2.1 P.axis }

variable {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- An order-three observable has zero fourth vertical coefficient for every amplitude. -/
private theorem fourth_zero (f : FreeLevel 3 → F) (x : FreeLevel 4) (u : Four)
    (hs : ∀ᶠ z in 𝓝 x, DifferentiableAt ℝ f (cutThree z)) :
    vertical (slot 4 u) (fun z => f (cutThree z)) =ᶠ[𝓝 x] fun _ => 0 := by
  filter_upwards [hs] with z hz
  have h := (hz.hasFDerivAt.comp z cutThree.hasFDerivAt).fderiv
  apply (congrArg (fun L : FreeLevel 4 →L[ℝ] F => L (slot 4 u)) h).trans
  simp [cutThree_slot_four]

/-- Smooth functions of the state inherit a vanishing vertical state coefficient. -/
private theorem compose_zero (f : FreeLevel 4 → F) (k : F → G) (x a : FreeLevel 4)
    (hs : ∀ᶠ z in 𝓝 x, DifferentiableAt ℝ f z) (hk : Differentiable ℝ k)
    (h0 : vertical a f =ᶠ[𝓝 x] fun _ => 0) :
    vertical a (fun z => k (f z)) =ᶠ[𝓝 x] fun _ => 0 := by
  filter_upwards [hs, h0] with z hz h0z
  apply (congrArg (fun L : FreeLevel 4 →L[ℝ] G => L a)
    (((hk _).hasFDerivAt.comp z hz.hasFDerivAt).fderiv)).trans
  change fderiv ℝ k (f z) (vertical a f z) = 0
  rw [h0z, map_zero]

/-- A fixed linear state observation differentiates by applying it to the original ODE. -/
private theorem project_equation (s rhs : FreeLevel 4 → State) (L : State →L[ℝ] V3)
    (x : FreeLevel 4) (hs : ∀ᶠ z in 𝓝 x, DifferentiableAt ℝ s z)
    (he : along flowFour s =ᶠ[𝓝 x] rhs) :
    along flowFour (fun z => L (s z)) =ᶠ[𝓝 x] fun z => L (rhs z) := by
  filter_upwards [hs, he] with z hz h
  apply (congrArg (fun K : FreeLevel 4 →L[ℝ] V3 => K (flowFour z))
    ((L.hasFDerivAt.comp z hz.hasFDerivAt).fderiv)).trans
  exact congrArg L h

/-- At any point of an order-three lift of the physical chart, the image of every
pure vertical position variation lies in a common proper linear subspace of ℝ³. -/
theorem position_slots_in_proper_plane (P : Plant) (hC : P.coupling = 0)
    (g : FreeLevel 3 → State × Four) (x : FreeLevel 4)
    (hg : ∀ᶠ z in 𝓝 x, ContDiffAt ℝ ∞ g (cutThree z))
    (dyn : along flowFour (fun z => (g (cutThree z)).1) =ᶠ[𝓝 x]
      fun z => P.rhs (g (cutThree z)).1 (g (cutThree z)).2) :
    ∃ W : Submodule ℝ V3, W ≠ ⊤ ∧ ∀ i u,
      vertical (slot i u) (fun z => (g (cutThree z)).1.1.1) x ∈ W := by
  let s : FreeLevel 4 → State := fun z => (g (cutThree z)).1
  let rhs : FreeLevel 4 → State := fun z => P.rhs (s z) (g (cutThree z)).2
  let p := fun z => posMap (s z)
  let v := fun z => velMap (s z)
  let b := fun z => axisMap P (s z)
  let μ := fun z => P.thrust (g (cutThree z)).2
  let rate := fun a : State => axisMap P (P.rhs a 0)
  have ss : ∀ᶠ z in 𝓝 x, ContDiffAt ℝ ∞ s z :=
    hg.mono fun z hz => hz.fst.comp z cutThree.contDiff.contDiffAt
  have ds := ss.mono fun z hz => hz.differentiableAt (by simp)
  have hpair : ContDiff ℝ ∞ (fun a : State => (a, (0 : Four))) := contDiff_id.prodMk contDiff_const
  have hrhs : ContDiff ℝ ∞ (fun a : State => P.rhs a 0) := P.contDiff_rhs.comp hpair
  have dRate : ContDiff ℝ ∞ rate := (axisMap P).contDiff.comp hrhs
  have dThrust : ContDiff ℝ ∞ P.thrust := by unfold Plant.thrust Matrix.mulVec dotProduct; fun_prop
  have sm : ∀ᶠ z in 𝓝 x, ContDiffAt ℝ ∞ μ z := hg.mono fun z hz =>
    dThrust.contDiffAt.comp z (hz.snd.comp z cutThree.contDiff.contDiffAt)
  have sp := ss.mono fun z hz => posMap.contDiff.contDiffAt.comp z hz
  have sv := ss.mono fun z hz => velMap.contDiff.contDiffAt.comp z hz
  have sb := ss.mono fun z hz => (axisMap P).contDiff.contDiffAt.comp z hz
  have ep : along flowFour p =ᶠ[𝓝 x] v := project_equation s rhs posMap x ds dyn
  have eb : along flowFour b =ᶠ[𝓝 x] fun z => rate (s z) := project_equation s rhs (axisMap P) x ds dyn
  have ev : along flowFour v =ᶠ[𝓝 x] fun z => P.gravity + μ z • b z :=
    (project_equation s rhs velMap x ds dyn).mono fun z hz => hz.trans (parallel_acceleration P hC _ _)
  let W := axisPlane (b x) (along flowFour b x)
  refine ⟨W, ?_, ?_⟩
  · have hd : Module.finrank ℝ W ≤ 2 := by
      exact (finrank_range_le_card (R := ℝ) (![b x, along flowFour b x] : Fin 2 → V3)).trans
        (by simp)
    intro h; rw [h] at hd; simp [V3] at hd
  · intro i u
    have s4 : vertical (slot 4 u) s =ᶠ[𝓝 x] fun _ => 0 :=
      fourth_zero _ x u (hg.mono fun _ hz => hz.fst.differentiableAt (by simp))
    have r4 : vertical (slot 4 u) rhs =ᶠ[𝓝 x] fun _ => 0 :=
      fourth_zero (fun a => P.rhs (g a).1 (g a).2) x u (hg.mono fun _ hz =>
        (P.contDiff_rhs.contDiffAt.comp _ hz).differentiableAt (by simp))
    have s3 : vertical (slot 3 u) s =ᶠ[𝓝 x] fun _ => 0 :=
      (drop_coefficient flowFour_deriv ss (shiftFour_slot 3 u) dyn s4).trans r4
    have p3 := compose_zero s posMap x (slot 3 u) ds posMap.differentiable s3
    have v3 := compose_zero s velMap x (slot 3 u) ds velMap.differentiable s3
    have b3 := compose_zero s (axisMap P) x (slot 3 u) ds (axisMap P).differentiable s3
    have b2 : vertical (slot 2 u) b =ᶠ[𝓝 x] fun _ => 0 :=
      (drop_coefficient flowFour_deriv sb (shiftFour_slot 2 u) eb b3).trans
        (compose_zero s rate x (slot 3 u) ds (dRate.differentiable (by simp)) s3)
    obtain ⟨p0, p1, p2⟩ := position_plane_of_coefficients flowFour_deriv P.gravity x
      (slot 0 u) (slot 1 u) (slot 2 u) (slot 3 u) (shiftFour_slot 0 u)
      (shiftFour_slot 1 u) (shiftFour_slot 2 u) sp sv sb sm ep ev p3 v3 b3 b2
    have p4 := compose_zero s posMap x (slot 4 u) ds posMap.differentiable s4
    change vertical (slot i u) p x ∈ W
    fin_cases i
    · exact p0
    · exact p1
    · exact (congrArg (fun a : V3 => a ∈ W) p2).mpr W.zero_mem
    · exact (congrArg (fun a : V3 => a ∈ W) p3.self_of_nhds).mpr W.zero_mem
    · exact (congrArg (fun a : V3 => a ∈ W) p4.self_of_nhds).mpr W.zero_mem

end RigidBodyFlatness.M2
