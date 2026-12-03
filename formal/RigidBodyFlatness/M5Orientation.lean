/- Reversing the torque-kernel generator and the two algebraic consequences of the signed design. -/
module
public import RigidBodyFlatness.M5Hessian
public import RigidBodyFlatness.M4Results
import all RigidBodyFlatness.AttitudePatch
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace RigidBodyFlatness.M5
open Filter Matrix
open scoped Topology Matrix.Norms.Elementwise

/-- The same physical plant with the opposite orientation on the one-dimensional torque kernel. -/
def reverse (P : Plant) : Plant := {P with
  kernelDirection := -P.kernelDirection
  kernel_ne := neg_ne_zero.mpr P.kernel_ne
  kernel_moment := by rw [mulVec_neg,P.kernel_moment,neg_zero] }

/-- The normalization in the original allocation reverses the unit vector. -/
@[simp] theorem reverse_axis (P : Plant) : (reverse P).axis = -P.axis := by
  simp [reverse,Plant.axis,mulVec_neg,neg_dotProduct,dotProduct_neg]

/-- The same raw rotor value gives the opposite signed measurement. -/
@[simp] theorem reverse_thrust (P : Plant) (u : Four) : (reverse P).thrust u = -P.thrust u := by
  unfold Plant.thrust
  rw [reverse_axis,neg_dotProduct,neg_div]
  rfl

/-- The horizontal projector is independent of which generator orients the torque kernel. -/
@[simp] theorem reverse_coupling (P : Plant) : (reverse P).coupling = P.coupling := by
  unfold Plant.coupling
  rw [reverse_axis,neg_vecMulVec,vecMulVec_neg,neg_neg]
  rfl

/-- Reversing the basis of the torque kernel leaves the original four-input vector field identical. -/
theorem reverse_rhs (P : Plant) (x : State) (u : Four) : (reverse P).rhs x u = P.rhs x u := rfl

/-- The quadratic forcing and its polarization use the identical transverse tensor. -/
@[simp] theorem reverse_Q (P : Plant) (w : V3) : M4.Q (reverse P) w = M4.Q P w := by
  unfold M4.Q; rw [reverse_coupling]; rfl

/-- The Hessian calculated with either orientation is identical. -/
@[simp] theorem reverse_hess (P : Plant) (n : V3) : hess (reverse P) n = hess P n := by
  ext i k; simp [hess,polar]

/-- Both physical Euler--Lagrange residuals agree for every choice of body data. -/
@[simp] theorem reverse_EL (P : Plant) (n r w dw : V3) :
    EL (reverse P) n r w dw = EL P n r w dw := by
  simp only [EL,momentum,Mc,reverse_coupling,reverse_Q,reverse_hess]
  rfl

/-- The signed design predicate is invariant when both the torque axis and reference measurement reverse. -/
theorem reverse_geometric (P : Plant) (μ : ℝ) : Geometric (reverse P) (-μ) ↔ Geometric P μ := by
  have hh : hat (-P.axis) = -hat P.axis := by
    simpa using M2.hat_smul (-1) P.axis
  have hdir : -P.axis ∈ Set.range P.massMoment.mulVec ↔ P.axis ∈ Set.range P.massMoment.mulVec := by
    constructor <;> rintro ⟨u,hu⟩ <;> exact ⟨-u,by simp [mulVec_neg,hu]⟩
  unfold Geometric
  rw [reverse_axis,reverse_coupling]
  change (_ ∧ -P.axis ∈ Set.range P.massMoment.mulVec ∧
    (∃ lo hi, P.PlaneMoments lo hi ∧ (-P.axis) ⬝ᵥ (P.inertia *ᵥ (-P.axis)) ≤ _) ∧
    ∃ β : ℝ, Mc P = β • hat (-P.axis) ∧ β * (-μ) < 0) ↔ _
  rw [hdir,mulVec_neg,neg_dotProduct,dotProduct_neg,neg_neg,hh]
  apply and_congr_right; intro _
  apply and_congr_right; intro _
  apply and_congr_right; intro _
  constructor
  · rintro ⟨β,e,s⟩
    exact ⟨-β,by simpa [Mc] using e,by linarith⟩
  · rintro ⟨β,e,s⟩
    exact ⟨-β,by simpa [Mc] using e,by linarith⟩

/-- Transport a constructed arc back to the physical orientation, matching a prescribed negative thrust exactly. -/
def BodyArc.unreverse {P : Plant} {μ : ℝ} (B : BodyArc (reverse P) (-μ)) : BodyArc P μ where
  n := B.n
  r := B.r
  w := B.w
  thrust := fun t => -B.thrust t
  regular := B.regular.mono fun _ h => ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.neg⟩
  unit := B.unit
  center := by rw [B.center,neg_neg]
  equations := by
    filter_upwards [B.equations] with t h
    refine ⟨h.1,h.2.1,?_,?_⟩
    · simpa [dotProduct_neg] using h.2.2.1
    · simpa only [reverse_EL,reverse_axis,map_neg,LinearMap.neg_apply,smul_neg,neg_smul] using h.2.2.2

/-- A strictly positive second moment excludes the rank-two geometric alternative. -/
theorem posDef_excludes_geometric {P : Plant} (h : P.massMoment.PosDef) (μ : ℝ) : ¬ Geometric P μ := by
  intro hg
  have h3 := rank_of_isUnit P.massMoment h.isUnit
  have h2 := hg.1
  simp [h2] at h3

/-- The original axis skew matrix is nonzero, so the scalar coupling coefficient is unique. -/
theorem axis_hat_ne_zero (P : Plant) : hat P.axis ≠ 0 := by
  intro hz
  have hzero : P.axis = 0 := by
    rw [← M2.vee_hat P.axis,hz]; ext i; fin_cases i <;> rfl
  have ha := M2.axis_unit P
  simp [hzero] at ha

/-- The geometric design cannot hold at two opposite nonzero prescribed thrusts of one plant. -/
theorem geometric_opposite {P : Plant} {pos neg : ℝ} (hp : 0 < pos) (hn : neg < 0) :
    ¬ (Geometric P pos ∧ Geometric P neg) := by
  rintro ⟨⟨_,_,_,b,hb,sb⟩,⟨_,_,_,c,hc,sc⟩⟩
  have he : (b-c) • hat P.axis = 0 := by rw [sub_smul,←hb,←hc,sub_self]
  have e := sub_eq_zero.mp ((smul_eq_zero.mp he).resolve_right (axis_hat_ne_zero P))
  rw [e] at sb
  have hs := (mul_neg_iff.mp sb).resolve_left (fun h => (not_lt_of_ge hp.le) h.2)
  exact (not_lt_of_ge (mul_pos_of_neg_of_neg hs.1 hn).le) sc

end RigidBodyFlatness.M5
