/- Fourth-prefix coordinates and the true Cartan equation for an arbitrary third-order inverse. -/
module

public import RigidBodyFlatness.ChartBridge
public import RigidBodyFlatness.OrderLowerJet

@[expose] public section
noncomputable section

open Filter
open scoped Topology ContDiff Matrix.Norms.Elementwise

namespace RigidBodyFlatness.M2

open WeightedObstruction

/-- Drop the independent fourth output derivative from the common finite chart coordinates. -/
def cutThree : FreeLevel 4 →L[ℝ] FreeLevel 3 := LinearMap.toContinuousLinearMap
  { toFun := fun z => (z.1, fun i => z.2 i.castSucc)
    map_add' := by intros; rfl
    map_smul' := by intros; rfl }

/-- Shift a variation one jet level down, with no variation of physical time. -/
def shiftFour : FreeLevel 4 →L[ℝ] FreeLevel 4 := LinearMap.toContinuousLinearMap
  { toFun := fun z => (0, ![z.2 1, z.2 2, z.2 3, z.2 4, 0])
    map_add' := by
      intro x y; refine Prod.ext (by simp) ?_; funext i; fin_cases i <;> simp
    map_smul' := by
      intro c x; refine Prod.ext (by simp) ?_; funext i; fin_cases i <;> simp }

/-- A fixed tail above order four suffices for all order-three differential equations. -/
def flowFour (z : FreeLevel 4) : FreeLevel 4 := (1, ![z.2 1, z.2 2, z.2 3, z.2 4, 0])

/-- The differential of the affine Cartan field is the backward shift. -/
theorem flowFour_deriv (z : FreeLevel 4) : HasFDerivAt flowFour shiftFour z := by
  have h : flowFour = (fun _ : FreeLevel 4 => ((1, 0) : FreeLevel 4)) + shiftFour := by
    funext t; simp [flowFour, shiftFour]
  rw [h]
  simpa using (hasFDerivAt_const ((1, 0) : FreeLevel 4) z).add shiftFour.hasFDerivAt

/-- A pure vertical variation of one derivative layer, with independent amplitude in ℝ⁴. -/
def slot (i : Fin 5) (u : Four) : FreeLevel 4 := (0, Pi.single i u)

/-- The Cartan commutator maps the variation in layer `i+1` to that in layer `i`. -/
theorem shiftFour_slot (i : Fin 4) (u : Four) : shiftFour (slot i.succ u) = slot i.castSucc u := by
  refine Prod.ext rfl ?_; funext j
  fin_cases i <;> fin_cases j <;> simp [shiftFour, slot]

/-- The input and state representatives on J³ are independent of the fourth slot. -/
theorem cutThree_slot_four (u : Four) : cutThree (slot 4 u) = 0 := by
  refine Prod.ext rfl ?_; funext j; fin_cases j <;> simp [cutThree, slot, Pi.single_apply]

/-- Given an arbitrary reference output, vary all five layers while retaining its full tail. -/
private def extendFour (y : OutputJet) (z : FreeLevel 4) : OutputJet :=
  (z.1, fun k => if h : k < 5 then z.2 ⟨k, h⟩ else y.2 k)

/-- The tail extension returns the reference when centered on its own prefix. -/
private theorem extendFour_center (y : OutputJet) : extendFour y (freePrefix 4 y) = y := by
  refine Prod.ext rfl ?_; funext i; simp [extendFour, freePrefix]

/-- The prefix of every tail extension is exactly the freely chosen prefix. -/
private theorem prefixFour_extend (y : OutputJet) (z : FreeLevel 4) :
    freePrefix 4 (extendFour y z) = z := by
  refine Prod.ext rfl ?_; funext i; simp [extendFour, freePrefix]

/-- All finite-prefix coefficients vary continuously even when the original cylinder is deeper. -/
private theorem continuous_extendFour (y : OutputJet) : Continuous (extendFour y) := by
  refine continuous_fst.prodMk (continuous_pi fun i => ?_)
  by_cases hi : i < 5 <;> simp [hi] <;> fun_prop

/-- Changing the arity of the inverse representative preserves the genuine chart dynamics. -/
private theorem dynamics_rep {P : Plant} {j : MotionJet} (C : FlatChart P j) (n : ℕ)
    (g : FreeLevel n → State × Four)
    (hg : ∀ y, C.target.onOutput y → ContDiffAt ℝ ∞ g (freePrefix n y) ∧
      g (freePrefix n y) = C.inverse (freePrefix C.inverseLevel y))
    (y : OutputJet) (hy : C.target.onOutput y) : freeD n (fun z => (g z).1) (freePrefix (n+1) y) =
      P.rhs (g (freePrefix n y)).1 (g (freePrefix n y)).2 := by
  have hc : Continuous (freePrefix C.target.depth) := by unfold freePrefix; fun_prop
  have he : ∀ᶠ z in 𝓝 y, C.target.onOutput z := (C.target.isOpen_base.preimage hc).mem_nhds hy
  have hD := OrderBridge.freeD_congr_germ (f := fun z => (g z).1)
    (g := fun z => (C.inverse z).1) y
    ((hg y hy).1.differentiableAt (by simp)).fst
    ((C.inverse_smooth y hy).differentiableAt (by simp)).fst
    (he.mono fun z hz => congrArg Prod.fst (hg z hz).2)
  rw [hD, C.dynamics y hy, (hg y hy).2]
  rfl

/-- Lift a bona fide third-order chart to the open finite neighborhood on which all
coefficient comparisons are made. In particular the independent fourth coordinate varies. -/
theorem orderThree_dynamics_germ {P : Plant} {j : MotionJet} (C : FlatChart P j)
    (g : FreeLevel 3 → State × Four)
    (hg : ∀ y, C.target.onOutput y → ContDiffAt ℝ ∞ g (freePrefix 3 y) ∧
      g (freePrefix 3 y) = C.inverse (freePrefix C.inverseLevel y))
    (y : OutputJet) (hy : C.target.onOutput y) :
    (∀ᶠ z in 𝓝 (freePrefix 4 y), ContDiffAt ℝ ∞ g (cutThree z)) ∧
    along flowFour (fun z => (g (cutThree z)).1) =ᶠ[𝓝 (freePrefix 4 y)]
      fun z => P.rhs (g (cutThree z)).1 (g (cutThree z)).2 := by
  have hc : Continuous (freePrefix C.target.depth) := by unfold freePrefix; fun_prop
  have hd : ∀ᶠ z in 𝓝 (freePrefix 4 y), C.target.onOutput (extendFour y z) := by
    apply (C.target.isOpen_base.preimage (hc.comp (continuous_extendFour y))).mem_nhds
    simpa only [Set.mem_preimage, Function.comp_apply, extendFour_center, Cylinder.onOutput] using hy
  have ht (z : FreeLevel 4) : freePrefix 3 (extendFour y z) = cutThree z :=
    congrArg cutThree (prefixFour_extend y z)
  refine ⟨hd.mono fun z hz => ht z ▸ (hg _ hz).1, ?_⟩
  filter_upwards [hd] with z hz
  have h := dynamics_rep C 3 g hg _ hz
  have hD := (((ht z ▸ (hg _ hz).1 : ContDiffAt ℝ ∞ g (cutThree z)).fst.differentiableAt
    (by simp)).hasFDerivAt.comp z cutThree.hasFDerivAt).fderiv
  change fderiv ℝ ((fun a => (g a).1) ∘ cutThree) z (flowFour z) = _
  apply (congrArg (fun L : FreeLevel 4 →L[ℝ] State => L (flowFour z)) hD).trans
  unfold freeD at h
  rw [prefixFour_extend, ht] at h
  have htangent : cutThree (flowFour z) = ((1, fun i : Fin 4 => z.2 i.succ) : FreeLevel 3) := by
    refine Prod.ext rfl ?_; funext i; fin_cases i <;> rfl
  change fderiv ℝ (fun a => (g a).1) (cutThree z) (cutThree (flowFour z)) = _
  rw [htangent]
  exact h

end RigidBodyFlatness.M2
