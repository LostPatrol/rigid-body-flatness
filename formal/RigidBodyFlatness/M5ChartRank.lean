/- Every flat chart makes the concrete raw twelve-state controllability columns span the tangent space. -/
module
public import RigidBodyFlatness.M5ChartDescent
import all RigidBodyFlatness.M3Necessary
import all RigidBodyFlatness.M3Linearization
import all RigidBodyFlatness.AttitudePatch
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace RigidBodyFlatness.M5
open Matrix Filter M3 M3.Necessary
open scoped Topology ContDiff Matrix.Norms.Elementwise

/-- Genuine initial variations at fixed time realize all twelve right-trivialized physical directions. -/
theorem state_variations_surjective {P : Plant} {j : MotionJet} (C : FlatChart P j) (v : Variation) :
    ∃ d : FreeLevel C.inverseLevel, d.1=0 ∧
      fderiv ℝ (fun a => (C.inverse a).1) (freePrefix C.inverseLevel (C.toChartMaps.toOutput P j.val)) d =
        tangentState j.val.state v := by
  obtain ⟨R,h0,hproper,hR⟩ := M2.exists_rotation_curve _ j.property v.2.1
  let x (t : ℝ) : State := (j.val.state.1 + t • v.1,(R t,j.val.state.2.2 + t • v.2.2))
  let move (t : ℝ) : MotionJet := ⟨{j.val with state := x t},hproper t⟩
  have hx : HasDerivAt x (tangentState j.val.state v) 0 :=
    (affine_deriv _ _).prodMk (hR.prodMk (affine_deriv _ _))
  have hj : (move 0).val = j.val := by simp [move,x,h0]
  have hp (k : ℕ) : DifferentiableAt ℝ (fun t => motionPrefix k (move t).val) 0 := by
    exact ((hasDerivAt_const 0 j.val.time).prodMk hx |>.prodMk
      (hasDerivAt_const 0 (fun i : Fin (k+1) => j.val.rotor i.val))).differentiableAt
  have hdom : ∀ᶠ t in 𝓝 0, C.source.onMotion (move t).val := by
    apply (hp C.source.depth).continuousAt.preimage_mem_nhds
    apply C.source.isOpen_base.mem_nhds
    change C.source.onMotion (move 0).val; rw [hj]; exact C.at_reference
  let seq (t : ℝ) (i : Fin (C.inverseLevel+1)) := (C.toChartMaps.toOutput P (move t).val).2 i.val
  have hd : DifferentiableAt ℝ seq 0 := by
    refine differentiableAt_pi.mpr fun i => ?_
    have h := Prolongation.smooth_plantIter P C.forwardLevel C.forward j.val (C.forward_smooth j C.at_reference) i.val
    rw [← hj] at h
    exact (h.differentiableAt (by simp)).comp 0 (hp _)
  let Φ := fun t : ℝ => (j.val.time, seq t)
  have hΦ : Φ 0 = freePrefix C.inverseLevel (C.toChartMaps.toOutput P j.val) :=
    congrArg (fun z => freePrefix C.inverseLevel (C.toChartMaps.toOutput P z)) hj
  have he : (fun t => (C.inverse (Φ t)).1) =ᶠ[𝓝 0] x := by
    filter_upwards [hdom] with t ht
    exact congrArg MotionData.state (C.recover_motion (move t) ht)
  have hs := ((C.inverse_smooth _ (C.forward_into j C.at_reference)).fst.differentiableAt (by simp)).hasFDerivAt
  have hΦ' : HasDerivAt Φ (0, deriv seq 0) 0 := (hasDerivAt_const 0 j.val.time).prodMk hd.hasDerivAt
  exact ⟨(0,deriv seq 0),rfl,(hs.comp_hasDerivAt_of_eq 0 hΦ' hΦ.symm).unique (hx.congr_of_eventuallyEq he)⟩

/-- The physical tangent embedding at fixed attitude is a linear map. -/
def tangentLinear (x : State) : Variation →ₗ[ℝ] State where
  toFun := tangentState x
  map_add' v w := by
    have hadd (a b : V3) : hat (a+b) = hat a + hat b := by
      ext i k; fin_cases i <;> fin_cases k <;> simp [hat,add_comm]
    exact Prod.ext rfl (Prod.ext (by simp [tangentState,hadd,mul_add]) rfl)
  map_smul' s v := Prod.ext rfl (Prod.ext (by simp [tangentState,M2.hat_smul]) rfl)

/-- Orthogonality of the actual attitude makes the tangent embedding faithful. -/
theorem tangent_injective (j : MotionJet) : Function.Injective (tangentLinear j.val.state) := by
  intro v w h
  have e := congrArg (fun z : State => M2.vee (j.val.state.2.1ᵀ * z.2.1)) h
  change M2.vee (_ * (_ * hat v.2.1)) = M2.vee (_ * (_ * hat w.2.1)) at e
  simp only [←Matrix.mul_assoc,j.property.1,one_mul,M2.vee_hat] at e
  exact Prod.ext (congrArg (fun z : State => z.1) h) (Prod.ext e (congrArg (fun z : State => z.2.2) h))

/-- The formal-rank obstruction for arbitrary coupling and arbitrary finite smooth flat charts. -/
theorem flat_fullFormalRank (P : Plant) (j : MotionJet) (hf : FlatAt P j) : FullFormalRank P j := by
  obtain ⟨C⟩ := hf
  let y := C.toChartMaps.toOutput P j.val
  let q := C.inverseLevel
  let f := fun a => (C.inverse a).1
  let W := Submodule.span ℝ (Set.range fun b : ℕ × Fin 4 => varColumn P b.2 b.1 (motionPrefix b.1 j.val))
  let T := tangentLinear j.val.state
  have hy := C.forward_into j C.at_reference
  have recover : C.toChartMaps.toMotion y = j.val := C.recover_motion j C.at_reference
  have inc : Submodule.span ℝ (Set.range fun b : ℕ × Fin 4 => chartCol C b.1 b.2 y) ≤ W.map T := by
    apply Submodule.span_le.mpr; rintro _ ⟨b,rfl⟩
    refine ⟨varColumn P b.2 b.1 (motionPrefix b.1 j.val),Submodule.subset_span ⟨b,rfl⟩,?_⟩
    simp [chartCol,T,tangentLinear,recover]
  have hcol (i : Fin (q+1)) (u : Four) : fderiv ℝ f (freePrefix q y) (slot q i.val u) ∈ W.map T := by
    have h := inc (chart_vertical_columns C hy u i).value
    change vert i.val u (fun z => f (freePrefix q z)) y ∈ _ at h
    rwa [vert_rep q i.val u f y ((C.inverse_smooth y hy).fst.differentiableAt (by simp))] at h
  apply top_unique
  intro v _
  obtain ⟨d,hd,he⟩ := state_variations_surjective C v
  change fderiv ℝ f (freePrefix q y) d = T v at he
  have hmem : T v ∈ W.map T := by
    rw [←he,M3.sum_slots q d hd,map_sum]
    exact (W.map T).sum_mem fun i _ => hcol i (d.2 i)
  obtain ⟨w,hw,e⟩ := hmem
  exact (tangent_injective j e) ▸ hw

end RigidBodyFlatness.M5
