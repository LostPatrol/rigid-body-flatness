/- The finite physical forward formula applied to the recovered free motion is the identity. -/
module
public import RigidBodyFlatness.M3HeightChartForward
import Mathlib.Tactic

@[expose] public section
noncomputable section
open Filter Matrix
open scoped Topology ContDiff Matrix.Norms.Elementwise

namespace RigidBodyFlatness.M3.HeightChart

/-- Reading the three source configuration coordinates along a contact reconstruction
computes all four original free outputs, using the two genuine differential right inverses. -/
theorem output_recovery (P : Plant) (j : MotionJet) (i : Fin 3)
    (hi : (j.val.state.2.1 *ᵥ P.axis) i ≠ 0) (k : ℕ)
    (ok : IsUnit (pivot ((plantGeometry P).D j) (sourceForce P j i) k).det)
    (A : M2.AttitudePatch P.axis j.val.state.2.1) (t : OutputJet) (ψ : OutputJet → MotionJet)
    (C : ContactMap freeGeometry (plantGeometry P) t j ψ)
    (hp : (fun y => (ψ y).val.state.1.1) =ᶠ[𝓝 t] (position P i k t).val)
    (hf : (fun y => slopes i ((ψ y).val.state.2.1 *ᵥ P.axis)) =ᶠ[𝓝 t] (slopesOut P i k t).val)
    (hc : (fun y => A.spin (ψ y).val.state.2.1) =ᶠ[𝓝 t] (spinOut P i k t).val) :
    (fun y => (forward P j i hi k A).val (ψ y)) =ᶠ[𝓝 t] fun y => y.2 0 := by
  let D := freeGeometry.D t
  let E := (plantGeometry P).D j
  let z := unpack P i k t
  have posmap (a : Fin 3) : C.pull (sourcePos P j a) = pos i (freeCoord t 0) z a := by
    calc
      _ = (position P i k t).coord a :=
        Subtype.ext (Germ.coe_eq.mpr (hp.mono fun _ hx => congrFun hx a))
      _ = _ := ofTuple_coord _ a
  have hheight : C.pull (sourcePos P j i) = freeCoord t 0 := by simpa [pos] using posmap i
  have slmap (a : Fin 2) : C.pull (sourceSlope P j i hi a) = slope z a :=
    (show _ = (slopesOut P i k t).coord a from
      Subtype.ext (Germ.coe_eq.mpr (hf.mono fun _ hx => congrFun hx a))).trans (ofTuple_coord _ a)
  have spin : C.pull (sourceSpin P j A) = z.2.2 :=
    (show _ = (spinOut P i k t).obs from Subtype.ext (Germ.coe_eq.mpr hc)).trans (Signal.obs_ofObs _)
  have hm : C.pull (sourceForce P j i) = freeHeight P i t := by
    have h := map_force E D C.pull.toRingHom C.pull_D (gravity P _ i) (sourcePos P j i)
    change C.pull (force E (gravity P _ i) (sourcePos P j i)) =
      force D (C.pull (gravity P _ i)) (C.pull (sourcePos P j i)) at h
    rw [hheight,C.pull.commutes] at h
    simpa only [force,E,D_sourcePos,D_sourceVel,add_sub_cancel_right] using h
  have hp₁ : Prod.map C.pull C.pull (sourcePair P j i hi 0) = z.1 := by
    refine Prod.ext ?_ (slmap 0)
    simpa [pos,sourcePair] using posmap (i.succAbove 0)
  have hp₂ : Prod.map C.pull C.pull (sourcePair P j i hi 1) = z.2.1 := by
    refine Prod.ext ?_ (slmap 1)
    simpa [pos,sourcePair] using posmap (i.succAbove 1)
  have enc := map_encode E D C.pull.toRingHom C.pull_D _ k ok
    (sourcePair P j i hi 0) (sourcePair P j i hi 1) (sourceSpin P j A)
  change C.pull ∘ encode E _ k _ _ _ = encode D (C.pull (sourceForce P j i)) k
    (Prod.map C.pull C.pull _) (Prod.map C.pull C.pull _) (C.pull (sourceSpin P j A)) at enc
  rw [hm,hp₁,hp₂,spin] at enc
  have hz : encode D (freeHeight P i t) k z.1 z.2.1 z.2.2 = Fin.tail (freeCoord t) :=
    encode_decode _ _ _ _ _ _
  have hs (l : Fin 4) : C.pull (sourceFour P j i hi k A l) = freeCoord t l := by
    refine Fin.cases hheight (fun a => ?_) l
    simpa only [sourceFour,four,Fin.cons_succ,Function.comp_apply,Fin.tail] using congrFun (enc.trans hz) a
  have he (l : Fin 4) : ∀ᶠ y in 𝓝 t, (forward P j i hi k A).val (ψ y) l = y.2 0 l := by
    have h := (congrArg (fun g : Germ (𝓝 j) ℝ => g.compTendsto ψ C.tends)
      (Signal.ofTuple_germ (sourceFour P j i hi k A) l)).trans (congrArg Subtype.val (hs l))
    exact Germ.coe_eq.mp h
  exact (eventually_all.mpr he).mono fun _ h => funext h

end RigidBodyFlatness.M3.HeightChart
