/- Parallel thrust: classification of the original twelve-state full formal variational rank.
This proof uses the signed scalar height minor for any finite order, even at zero center thrust. -/
module
public import RigidBodyFlatness.M3RankDirections
import Mathlib.Tactic

@[expose] public section
noncomputable section
open Matrix PowerSeries
open scoped Matrix.Norms.Elementwise

namespace RigidBodyFlatness.M3

private def rawAxis (P : Plant) (j : MotionData) : Submodule ℝ (V3 × V3) :=
  Submodule.span ℝ (Set.range fun k => axisColumn P k (motionPrefix k j))

private theorem axis_top_iff (P : Plant) (j : MotionJet) :
    rawAxis P j.val = ⊤ ↔ axisRank P j = 6 := by
  have hdim : Module.finrank ℝ (V3 × V3) = 6 := by simp [V3, Module.finrank_prod]
  change rawAxis P j.val = ⊤ ↔ Module.finrank ℝ (rawAxis P j.val) = 6
  rw [← hdim]
  constructor
  · intro he
    exact (congrArg (fun W : Submodule ℝ (V3 × V3) => Module.finrank ℝ W) he).trans (finrank_top _ _)
  · exact Submodule.eq_top_of_finrank_eq

private theorem axisColumn_mem_raw (P : Plant) (j : MotionData) (hC : P.coupling = 0) (k : ℕ) :
    (axisColumn P k (motionPrefix k j), 0) ∈ rawSpan P j := by
  have hh := value_mem_rawSpan P j hC (reach_translation_column P j _ (reach_axis P j) k)
  have he : varValue (trans (fun i => (Height.column (axisSeries P j i) k).1)
      (fun i => (Height.column (axisSeries P j i) k).2)) = (axisColumn P k (motionPrefix k j), 0) := by
    apply Prod.ext
    · exact Prod.ext (funext fun i => (axisColumn_lift P k i).1.value j) (funext fun i => (axisColumn_lift P k i).2.value j)
    · apply Prod.ext <;> funext i <;> simp [varValue, trans]
  exact he ▸ hh

private theorem all_angular (P : Plant) (j : MotionData) (hC : P.coupling = 0) (u v : V3) :
    ((0,0),(u,v)) ∈ rawSpan P j := by
  have hh := value_mem_rawSpan P j hC ((reach P j).add_mem (reach_tilt P j (constVec u))
    (reach_rate P j (constVec v)))
  have he : varValue (tilt (constVec u) + angVel (constVec v)) = ((0,0),(u,v)) := by
    apply Prod.ext <;> apply Prod.ext <;> funext i <;> simp [varValue, tilt, angVel, constVec]
  exact he ▸ hh

private theorem full_of_translation (P : Plant) (j : MotionJet) (hC : P.coupling = 0)
    (ht : ∀ x : V3 × V3, (x,0) ∈ rawSpan P j.val) : FullFormalRank P j := by
  apply Submodule.eq_top_iff'.mpr
  rintro ⟨p,⟨u,v⟩⟩
  exact (show (p,(u,v)) = (p,0) + (0,(u,v)) by simp).symm ▸
    (rawSpan P j.val).add_mem (ht p) (all_angular P j.val hC u v)

/-- A full axis rank already supplies all pure translation directions, independently of the
thrust Taylor series. Raw torques supply the remaining angular variations. -/
theorem full_of_axis_rank (P : Plant) (j : MotionJet) (hC : P.coupling = 0) (h : axisRank P j = 6) :
    FullFormalRank P j := by
  apply full_of_translation P j hC
  intro x
  have hx : x ∈ rawAxis P j.val := by rw [(axis_top_iff P j).mpr h]; trivial
  induction hx using Submodule.span_induction with
  | mem a ha => obtain ⟨k,rfl⟩ := ha; exact axisColumn_mem_raw P j.val hC k
  | zero => exact (rawSpan P j.val).zero_mem
  | add a b _ _ ha hb => simpa using! (rawSpan P j.val).add_mem ha hb
  | smul s a _ ha => simpa using! (rawSpan P j.val).smul_mem s ha

private theorem height_scale (s : ℝ) (u : Series) (k : ℕ) :
    Height.column (s • u) k = s • Height.column u k := by
  induction k with
  | zero => simp [Height.column]
  | succ k ih =>
    apply Prod.ext <;>
      simp only [Height.column, ih, Prod.smul_fst, Prod.smul_snd, Derivation.map_smul,
        smul_sub, smul_neg]

private theorem raw_height (P : Plant) (j : MotionJet) (hC : P.coupling = 0) (k : ℕ) (d : V3) :
    ((constantCoeff (Height.column (thrustSeries P j.val) k).1 • d,
       constantCoeff (Height.column (thrustSeries P j.val) k).2 • d),0) ∈ rawSpan P j.val := by
  let μ := thrustSeries P j.val
  have h := value_mem_rawSpan P j.val hC
    (reach_translation_column P j.val _ (reach_force P j (constVec d)) k)
  have hs (i : Fin 3) : (μ • constVec d) i = d i • μ := by
    simp [μ, constVec, PowerSeries.smul_eq_C_mul, smul_eq_mul, mul_comm]
  have he : varValue (trans (fun i => (Height.column ((μ • constVec d) i) k).1)
      (fun i => (Height.column ((μ • constVec d) i) k).2)) =
      ((constantCoeff (Height.column μ k).1 • d, constantCoeff (Height.column μ k).2 • d),0) := by
    apply Prod.ext
    · apply Prod.ext <;> funext i
      · change constantCoeff (Height.column ((μ • constVec d) i) k).1 = _
        rw [hs, height_scale, Prod.smul_fst, constantCoeff_smul]
        exact mul_comm _ _
      · change constantCoeff (Height.column ((μ • constVec d) i) k).2 = _
        rw [hs, height_scale, Prod.smul_snd, constantCoeff_smul]
        exact mul_comm _ _
    · apply Prod.ext <;> funext i <;> simp [varValue, trans]
  exact he ▸ h

/-- A finite first nonzero thrust derivative supplies an invertible pair of height columns
in each inertial direction, including when all lower derivatives vanish at the center. -/
theorem full_of_finite_thrust (P : Plant) (j : MotionJet) (hC : P.coupling = 0)
    (h : FiniteThrustOrder P j) : FullFormalRank P j := by
  let μ := thrustSeries P j.val
  have hμ : μ ≠ 0 := (thrustSeries_ne_iff P j).mpr h
  obtain ⟨k, hk⟩ : ∃ k : ℕ, μ.order = k := by
    cases ho : μ.order with
    | top => exact (hμ (PowerSeries.order_eq_top.mp ho)).elim
    | coe n => exact ⟨n,rfl⟩
  let A := constantCoeff (Height.column μ k).1
  let B := constantCoeff (Height.column μ k).2
  let C₁ := constantCoeff (Height.column μ (k+1)).1
  let D := constantCoeff (Height.column μ (k+1)).2
  let Δ := A*D - C₁*B
  have hd : Δ ≠ 0 := by
    simpa only [Height.heightMinor, Matrix.det_fin_two_of] using (Height.heightMinor_of_order_eq μ k hk).2
  apply full_of_translation P j hC
  rintro ⟨p,v⟩
  let d₁ := Δ⁻¹ • (D • p - C₁ • v)
  let d₂ := Δ⁻¹ • (A • v - B • p)
  have hex : ((A • d₁, B • d₁),(0 : V3 × V3)) + ((C₁ • d₂,D • d₂),0) = ((p,v),0) := by
    apply Prod.ext
    · apply Prod.ext <;> funext i <;>
        simp only [d₁, d₂, Prod.fst_add, Prod.snd_add, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul] <;>
        field_simp [hd] <;> dsimp [Δ] <;> ring
    · exact zero_add _
  exact hex ▸ (rawSpan P j.val).add_mem (raw_height P j hC k d₁) (raw_height P j hC (k+1) d₂)

private theorem zero_translation (P : Plant) (j : MotionData) (hz : thrustSeries P j = 0)
    (u : Four) (k : ℕ) : (formalColumn P j u k).1 =
      ((fun i => C (P.thrust u) * (Height.column (axisSeries P j i) k).1),
       (fun i => C (P.thrust u) * (Height.column (axisSeries P j i) k).2)) := by
  induction k with
  | zero => apply Prod.ext <;> funext l <;> simp [formalColumn, inputSeries, Height.column]
  | succ k ih =>
    have hp := congrArg Prod.fst ih
    have hv := congrArg Prod.snd ih
    apply Prod.ext <;> funext i <;>
      simp [formalColumn, formalDrift, varD, hz, hp, hv, Height.column, Derivation.leibniz, smul_eq_mul]
    ring

/-- At a formally zero thrust jet, the translation projection of every raw variational column
is its actuator's thrust coefficient times the exact axis column. -/
theorem full_implies_axis_at_zero (P : Plant) (j : MotionJet) (hC : P.coupling = 0)
    (hz : ¬FiniteThrustOrder P j) (h : FullFormalRank P j) : axisRank P j = 6 := by
  have hμ : thrustSeries P j.val = 0 := not_ne_iff.mp ((thrustSeries_ne_iff P j).not.mpr hz)
  have hproj (z : Variation) (hz : z ∈ rawSpan P j.val) : z.1 ∈ rawAxis P j.val := by
    induction hz using Submodule.span_induction with
    | mem a ha =>
      obtain ⟨⟨k,i⟩,rfl⟩ := ha
      change (varColumn P i k (motionPrefix k j.val)).1 ∈ _
      rw [← varColumn_at P j.val hC]
      let u : Four := Pi.single i 1
      have he : (varValue (formalColumn P j.val u k)).1 = P.thrust u • axisColumn P k (motionPrefix k j.val) := by
        have hcol := zero_translation P j.val hμ u k
        apply Prod.ext <;> funext l <;>
          simp [varValue, hcol, (axisColumn_lift P k l).1.value j.val, (axisColumn_lift P k l).2.value j.val, smul_eq_mul]
      rw [he]
      exact (rawAxis P j.val).smul_mem _ (Submodule.subset_span ⟨k,rfl⟩)
    | zero => exact (rawAxis P j.val).zero_mem
    | add a b _ _ ha hb => exact (rawAxis P j.val).add_mem ha hb
    | smul s a _ ha => exact (rawAxis P j.val).smul_mem s ha
  apply (axis_top_iff P j).mp
  apply Submodule.eq_top_iff'.mpr
  intro v
  apply hproj (v,0)
  change rawSpan P j.val = ⊤ at h
  rw [h]; trivial

/-- The twelve-state original variational system has full formal controllability rank precisely
at the axis-full or finite-thrust-order jets of a parallel-thrust plant (eq:flat-locus). -/
theorem fullFormalRank_iff (P : Plant) (j : MotionJet) (hC : P.coupling = 0) :
    FullFormalRank P j ↔ axisRank P j = 6 ∨ FiniteThrustOrder P j := by
  constructor
  · intro h
    by_cases hμ : FiniteThrustOrder P j
    · exact Or.inr hμ
    · exact Or.inl (full_implies_axis_at_zero P j hC hμ h)
  · rintro (h|h)
    · exact full_of_axis_rank P j hC h
    · exact full_of_finite_thrust P j hC h

end RigidBodyFlatness.M3
