/- Exact local planar order, signed-side guarantees, and the attained finite supremum branches of round9. -/
module
public import RigidBodyFlatness.M4PlanarCoverage
public import RigidBodyFlatness.M4Allocation
public import RigidBodyFlatness.M4Chart
public import RigidBodyFlatness.M4Lower
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace RigidBodyFlatness.M4
open Matrix
open scoped Matrix.Norms.Elementwise

/-- A nonzero planar skew design excludes rank-one raw thrust allocation. -/
theorem Planar.force_rank_ne_one {P : Plant} {β : ℝ} (h : Planar P β) : P.force.rank ≠ 1 := by
  intro hr
  have hC := (coupling_zero_iff_force_rank_one P).mpr hr
  have he := h.2.2.1
  rw [hC,Matrix.zero_mul,smul_zero] at he
  have hh : hat P.axis = 0 := (smul_eq_zero.mp he.symm).resolve_left h.2.2.2
  have hz : P.axis = 0 := by
    rw [← M2.vee_hat P.axis,hh]; ext i; fin_cases i <;> rfl
  have hu := M2.axis_unit P
  simp [hz] at hu

/-- The two designs giving a finite signed-slice supremum are disjoint in the original allocation. -/
theorem geometric_force_rank_ne_one {P : Plant} {μ : ℝ} (h : Geometric P μ) : P.force.rank ≠ 1 := by
  obtain ⟨β,hP,_⟩ := geometric_planar h
  exact hP.force_rank_ne_one

/-- A guaranteed planar thrust side is automatically nonzero. -/
theorem geometric_thrust_ne_zero {P : Plant} {μ : ℝ} (h : Geometric P μ) : μ ≠ 0 := by
  obtain ⟨_,_,_,β,_,hs⟩ := h
  exact right_ne_zero_of_mul (ne_of_lt hs)

/-- The complete inverse has order at most five at each constant-attitude jet of either nonzero thrust sign. -/
theorem planar_constant_order_upper (P : Plant) (j : MotionJet) (β : ℝ) (hp : Planar P β)
    (hj : ConstantAttitude P j) (hμ : centerThrust P j ≠ 0) :
    ∃ C : FlatChart P j, C.CompleteOrderLE 5 := by
  obtain ⟨F,ht⟩ := planar_rest_tests hp
  have hr := ht j hj hμ
  exact regular_planar_chart P j β F hp.2.2.1 hr.1 hr.angular_ne

/-- At every jet of the signed geometric slice, a chart recovers the state and four raw rotors through order five. -/
theorem geometric_order_upper (P : Plant) (μ : ℝ) (hG : Geometric P μ) (j : MotionJet)
    (hj : centerThrust P j = μ) : ∃ C : FlatChart P j, C.CompleteOrderLE 5 := by
  obtain ⟨β,F,hp,ht⟩ := geometric_tests hG
  have hr := ht j hj
  exact regular_planar_chart P j β F hp.2.2.1 hr.1 hr.angular_ne

/-- The pointwise minimum on that entire signed side is bounded above by five. -/
theorem geometric_qMin_le_five (P : Plant) (μ : ℝ) (hG : Geometric P μ) (j : MotionJet)
    (hj : centerThrust P j = μ) : qMin P j ≤ 5 := by
  obtain ⟨C,hC⟩ := geometric_order_upper P μ hG j hj
  obtain ⟨q,_,he,_,hmin⟩ := qMin_spec (P := P) (j := j) ⟨C⟩
  rw [he]
  exact_mod_cast hmin 5 C hC

/-- The sufficient direction of the signed-thrust design theorem, for the original raw force allocation. -/
theorem signed_thrust_sufficient (P : Plant) (μ : ℝ) (hμ : μ ≠ 0)
    (hdesign : P.force.rank = 1 ∨ Geometric P μ) : Guarantee P μ := by
  intro j hj
  rcases hdesign with hrank | hG
  · obtain ⟨C,_⟩ := M2.parallel_nonzero_order_upper P j ((coupling_zero_iff_force_rank_one P).mpr hrank)
      (hj.trans_ne hμ)
    exact ⟨C⟩
  · obtain ⟨C,_⟩ := geometric_order_upper P μ hG j hj
    exact ⟨C⟩

/-- At a constant attitude, arbitrary thrust history and either nonzero center sign give minimum order five. -/
theorem planar_constant_order_eq_five (P : Plant) (j : MotionJet) (β : ℝ) (hp : Planar P β)
    (hj : ConstantAttitude P j) (hμ : centerThrust P j ≠ 0) : qMin P j = 5 := by
  obtain ⟨C,hC⟩ := planar_constant_order_upper P j β hp hj hμ
  obtain ⟨q,D,he,hD,hmin⟩ := qMin_spec (P := P) (j := j) ⟨C⟩
  have hu := hmin 5 C hC
  have hl : ¬ q ≤ 4 := fun h => planar_constant_not_four P j β hp hj hμ D (hD.mono h)
  have hq : q = 5 := by omega
  rw [he,hq]
  rfl

/-- The finite planar supremum is attained by the explicit raw zero-moment rotor jet on the slice. -/
theorem worstOrder_five_attained (P : Plant) (μ : ℝ) (hG : Geometric P μ) :
    let j := constantWitness P μ
    centerThrust P j = μ ∧ ConstantAttitude P j ∧ FlatAt P j ∧ qMin P j = 5 ∧
      worstOrder P μ = qMin P j := by
  let j := constantWitness P μ
  obtain ⟨hj,hr⟩ := constantWitness_spec P μ
  obtain ⟨β,hp,_⟩ := geometric_planar hG
  have hn : centerThrust P j ≠ 0 := hj.trans_ne (geometric_thrust_ne_zero hG)
  obtain ⟨C,_⟩ := planar_constant_order_upper P j β hp hr hn
  have he := planar_constant_order_eq_five P j β hp hr hn
  refine ⟨hj,hr,⟨C⟩,he,le_antisymm ?_ ?_⟩
  · rw [he]
    apply iSup_le; intro x
    exact geometric_qMin_le_five P μ hG x.val x.property.2
  · exact le_iSup (fun x : {k : MotionJet // FlatAt P k ∧ centerThrust P k = μ} => qMin P x.val)
      ⟨j,⟨C⟩,hj⟩

/-- The signed thrust slice of a geometric planar design has supremum five. -/
theorem worstOrder_five (P : Plant) (μ : ℝ) (hG : Geometric P μ) : worstOrder P μ = 5 :=
  (worstOrder_five_attained P μ hG).2.2.2.2.trans (worstOrder_five_attained P μ hG).2.2.2.1

/-- The two finite branches in the signed-slice order formula, with the original rank-one case first. -/
theorem finite_order_branches (P : Plant) (μ : ℝ) (hμ : μ ≠ 0)
    (hdesign : P.force.rank = 1 ∨ Geometric P μ) :
    worstOrder P μ = if P.force.rank = 1 then 4 else 5 := by
  rcases hdesign with hA | hG
  · simpa [hA] using worstOrder_four P μ hμ hA
  · simpa [geometric_force_rank_ne_one hG] using worstOrder_five P μ hG

end RigidBodyFlatness.M4
