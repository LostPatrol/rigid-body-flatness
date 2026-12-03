/- Case I: every failed physical design with some regular tangent Hessian realizes the prescribed thrust. -/
module
public import RigidBodyFlatness.M5NondegAxis
public import RigidBodyFlatness.M5NondegKernel
public import RigidBodyFlatness.M5PhysicalRank
public import RigidBodyFlatness.M5AnalyticRegular
public import RigidBodyFlatness.M5Certificate
public import RigidBodyFlatness.M4PlanarFrameExists
import Mathlib.Tactic

@[expose] public section
noncomputable section
open Matrix
open scoped Matrix.Norms.Elementwise
namespace RigidBodyFlatness.M5

/-- Invertible inertia and positive mass preserve nonzero raw transverse coupling. -/
theorem Mc_ne_zero {P : Plant} (hc : P.coupling≠0) : Mc P≠0 := by
  intro hz
  have e := (smul_eq_zero.mp hz).resolve_left (inv_ne_zero P.mass_pos.ne')
  have eq := congrArg (· * P.inertia⁻¹) e
  rw [Matrix.mul_assoc,mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp P.inertia_pos.isUnit),mul_one,zero_mul] at eq
  exact hc eq

/-- Nondegenerate Case I, with primitive design failure and some nonsingular original K as its only branch assumptions. -/
theorem nondegenerate_initial (P : Plant) (μ : ℝ) (hm : 0<μ) (hp : P.massMoment.PosSemidef)
    (hc : P.coupling≠0) (outside : ¬Geometric P μ)
    (regular : ∃ n : V3, n ⬝ᵥ n=1 ∧ n ⬝ᵥ P.axis=0 ∧ detK P n≠0) : RegularInitial P μ := by
  by_contra miss
  obtain ⟨n,hu,hn,hk⟩ := regular
  let F := AxisFrame.of_normal P n hu hn
  obtain ⟨α,β,esh⟩ := F.isotropic_of_missed hp μ miss hk hn
  have nz : α≠0 ∨ β≠0 := by
    by_contra! h
    exact Mc_ne_zero hc (by simpa [isotropic,h.1,h.2] using esh)
  obtain ⟨ν,unp,eq⟩ := isotropic_kernel_equation esh nz miss hu hn hk
  have rk := mass_rank_two hp (kernel_not_posDef P unp eq)
  have inc : P.axis∈Set.range P.massMoment.mulVec := by
    apply mass_mem_range
    intro v hv
    have ce := eq v
    rw [hv,map_zero,mulVec_zero,mulVec_zero] at ce
    have cr : P.axis ⨯₃ ν≠0 := by
      intro hz
      have e := cross_cross_eq_smul_sub_smul' P.axis P.axis ν
      rw [hz,map_zero,M2.axis_unit,one_smul] at e
      rw [proj_apply] at unp
      exact unp (sub_eq_zero.mpr (sub_eq_zero.mp e.symm).symm)
    exact neg_eq_zero.mp ((smul_eq_zero.mp ce.symm).resolve_right cr)
  obtain ⟨G⟩ := M4.exists_planarFrame P rk inc
  rcases eq_or_ne α 0 with rfl|ne
  · exact miss (Residual.skew_initial G esh (nz.resolve_left (by simp)) hm outside rk inc)
  · exact miss (Residual.scalar_initial G esh ne hm)

/-- The actual constrained analytic body motion at the prescribed multiplier in Case I. -/
theorem nondegenerate_arc (P : Plant) (μ : ℝ) (hm : 0<μ) (hp : P.massMoment.PosSemidef)
    (hc : P.coupling≠0) (outside : ¬Geometric P μ)
    (regular : ∃ n : V3, n ⬝ᵥ n=1 ∧ n ⬝ᵥ P.axis=0 ∧ detK P n≠0) : Nonempty (BodyArc P μ) :=
  regular_arc P μ (nondegenerate_initial P μ hm hp hc outside regular)

/-- Explicit horizontal coordinates of a scalar-plus-skew coupling in any original thrust-axis frame. -/
theorem AxisFrame.isotropic_matrix {P : Plant} (F : AxisFrame P) (α β : ℝ) :
    F.mat (isotropic P.axis α β)=!![α,-β,0;β,α,0;0,0,0] := by
  apply Matrix.ext_of_mulVec_single
  intro i
  apply F.injective
  rw [←F.act,iso_apply,proj_apply,←F.axis,M2.rotation_dot F.proper,←M4.rotation_cross F.proper]
  simp only [←mulVec_smul,←mulVec_sub,←mulVec_add]
  apply congrArg (F.E *ᵥ ·)
  ext j;fin_cases i <;> fin_cases j <;> simp [M4.e3,cross_apply]

/-- Case I(a), with a nonzero traceless symmetric horizontal block. The multiplier is freely prescribable. -/
theorem case_Ia_arc (P : Plant) (μ : ℝ) (hp : P.massMoment.PosSemidef) (F : AxisFrame P)
    (hs : let m := F.mat (Mc P); m 0 0 ≠ m 1 1 ∨ m 0 1 ≠ -m 1 0)
    (regular : ∃ n : V3, n ⬝ᵥ n=1 ∧ n ⬝ᵥ P.axis=0 ∧ detK P n≠0) : Nonempty (BodyArc P μ) := by
  apply regular_arc P μ
  by_contra miss
  obtain ⟨n,_,hor,reg⟩ := regular
  obtain ⟨α,β,eq⟩ := F.isotropic_of_missed hp μ miss reg hor
  rw [eq,F.isotropic_matrix] at hs
  simp at hs

/-- Case I(b) with a nonzero axial column c. Its affine-adjoint multiplier is also freely prescribable. -/
theorem case_Ib_axial_arc (P : Plant) (μ : ℝ) (hp : P.massMoment.PosSemidef)
    (hc : Mc P *ᵥ P.axis ≠0)
    (regular : ∃ n : V3, n ⬝ᵥ n=1 ∧ n ⬝ᵥ P.axis=0 ∧ detK P n≠0) : Nonempty (BodyArc P μ) := by
  apply regular_arc P μ
  by_contra miss
  obtain ⟨n,hu,hor,reg⟩ := regular
  obtain ⟨α,β,eq⟩ := (AxisFrame.of_normal P n hu hor).isotropic_of_missed hp μ miss reg hor
  apply hc
  simp [eq,iso_apply,proj_apply,M2.axis_unit]

/-- The Case I analytic motion has the requested raw thrust, all-order rank certificate and intrinsic singularity. -/
theorem nondegenerate_singular_witness (P : Plant) (μ : ℝ) (hm : 0<μ) (hp : P.massMoment.PosSemidef)
    (hc : P.coupling≠0) (outside : ¬Geometric P μ)
    (regular : ∃ n : V3, n ⬝ᵥ n=1 ∧ n ⬝ᵥ P.axis=0 ∧ detK P n≠0) :
    ∃ j : MotionJet, centerThrust P j=μ ∧ AnalyticAtJet P j ∧ RankCertificate P j ∧ ¬FlatAt P j := by
  obtain ⟨arc⟩ := nondegenerate_arc P μ hm hp hc outside regular
  exact arc.singular_witness

end RigidBodyFlatness.M5
