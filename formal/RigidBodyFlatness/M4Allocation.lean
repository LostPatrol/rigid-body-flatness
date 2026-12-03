/- Identify rank-one force allocation with zero transverse coupling and compute its signed-slice supremum. -/
module
public import RigidBodyFlatness.M4Base
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace RigidBodyFlatness.M4
open Matrix Submodule
open scoped Matrix.Norms.Elementwise

/-- The physical axis is realized by a unit of raw force at zero moment. -/
theorem axis_mem_force_range (P : Plant) : P.axis ∈ P.force.mulVecLin.range := by
  let u := (M2.controlEquiv P).symm (P.mass⁻¹,0)
  have hu := (M2.controlEquiv P).apply_symm_apply (P.mass⁻¹,0)
  have ht : P.thrust u = P.mass⁻¹ := congrArg Prod.fst hu
  have hm : P.moment *ᵥ u = 0 := congrArg Prod.snd hu
  refine ⟨u,?_⟩
  change P.force *ᵥ u = P.axis
  rw [M2.force_split,ht,hm,mul_inv_cancel₀ P.mass_pos.ne',mulVec_zero,one_smul,add_zero]

/-- Formula (raw-allocation) ties the parallel test to the rank of the original force matrix. -/
theorem coupling_zero_iff_force_rank_one (P : Plant) : P.coupling = 0 ↔ P.force.rank = 1 := by
  have ha : P.axis ≠ 0 := by
    intro e
    have h := M2.axis_unit P
    simp [e] at h
  let S := Submodule.span ℝ ({P.axis} : Set V3)
  have hd : Module.finrank ℝ S = 1 := finrank_span_singleton ha
  have hle : S ≤ P.force.mulVecLin.range :=
    Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (axis_mem_force_range P))
  constructor
  · intro h
    have hS : P.force.mulVecLin.range = S := le_antisymm (by
      rintro _ ⟨u,rfl⟩
      change P.force *ᵥ u ∈ S
      rw [M2.force_split,h,zero_mulVec,add_zero]
      exact S.smul_mem _ (Submodule.mem_span_singleton_self P.axis)) hle
    change Module.finrank ℝ P.force.mulVecLin.range = 1
    rw [hS,hd]
  · intro h
    have he : S = P.force.mulVecLin.range := Submodule.eq_of_le_of_finrank_eq hle (hd.trans h.symm)
    have hc (w : V3) : P.coupling *ᵥ w = 0 := by
      let u := (M2.controlEquiv P).symm (0,w)
      have e := (M2.controlEquiv P).apply_symm_apply (0,w)
      have ht : P.thrust u = 0 := congrArg Prod.fst e
      have hm : P.moment *ᵥ u = w := congrArg Prod.snd e
      have hw : P.force *ᵥ u ∈ S := he ▸ (LinearMap.mem_range_self P.force.mulVecLin u)
      obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp hw
      have hz : P.axis ⬝ᵥ P.force *ᵥ u = 0 := (div_eq_zero_iff.mp ht).resolve_right P.mass_pos.ne'
      rw [← hc,dotProduct_smul,M2.axis_unit,smul_eq_mul,mul_one] at hz
      rw [hz,zero_smul] at hc
      simpa [M2.force_split P u,ht,hm] using hc.symm
    apply Matrix.mulVec_injective
    funext w
    simpa using hc w

/-- Every nonzero signed slice of a rank-one raw force allocation attains supremum four. -/
theorem worstOrder_four (P : Plant) (μ : ℝ) (hμ : μ ≠ 0) (hA : P.force.rank = 1) :
    worstOrder P μ = 4 := by
  have hC := (coupling_zero_iff_force_rank_one P).mpr hA
  let z := constantWitness P μ
  obtain ⟨hz,_⟩ := constantWitness_spec P μ
  have hn : centerThrust P z ≠ 0 := hz.trans_ne hμ
  obtain ⟨C,_⟩ := M2.parallel_nonzero_order_upper P z hC hn
  apply le_antisymm
  · apply iSup_le
    intro x
    exact (M2.parallel_nonzero_order_eq_four P x.val hC (x.property.2.trans_ne hμ)).le
  · let a : {j : MotionJet // FlatAt P j ∧ centerThrust P j = μ} := ⟨z,⟨C⟩,hz⟩
    calc
      (4 : WithTop ℕ) = qMin P a.val := (M2.parallel_nonzero_order_eq_four P z hC hn).symm
      _ ≤ worstOrder P μ := le_iSup (fun x : {j : MotionJet // FlatAt P j ∧ centerThrust P j = μ} => qMin P x.val) a

end RigidBodyFlatness.M4
