/- Restrict local Cartan substitutions to a common pair of finite open cylinders with two inverse identities. -/
module
public import RigidBodyFlatness.M3LocalMaps
public import RigidBodyFlatness.M3Cylinder
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace RigidBodyFlatness.M3
open Filter Set Prolongation Topology
open scoped Topology ContDiff Matrix.Norms.Elementwise

/-- Extensionality of raw motion jets in time, physical state, and every individual raw rotor derivative. -/
private theorem motion_ext {z w : MotionData} (ht : z.time = w.time) (hs : z.state = w.state)
    (hu : ∀ k, z.rotor k = w.rotor k) : z = w := by
  have he := funext hu
  cases z; cases w; simp_all

/-- Local finite representatives whose two zeroth-order substitutions and state equation hold near
the reference yield a flat chart on finite open cylinders through that reference. -/
theorem exists_chart_of_local_maps (M : ChartMaps) (P : Plant) (j : MotionJet)
    (hs : ∀ᶠ z in 𝓝 j, SourceCheck M P z)
    (ht : ∀ᶠ y in 𝓝 (M.toOutput P j.val), TargetCheck M P y) :
    ∃ C : FlatChart P j, C.inverseLevel = M.inverseLevel := by
  classical
  obtain ⟨U,hj,hU⟩ := source_cylinder hs
  obtain ⟨V,hy,hV⟩ := target_cylinder ht
  let S : Set MotionJet := {z | U.onMotion z.val ∧ V.onOutput (M.toOutput P z.val)}
  let T : Set OutputJet := {y | V.onOutput y ∧ U.onMotion (M.toMotion y)}
  have openS : IsOpen S := by
    apply isOpen_iff_mem_nhds.mpr
    intro z hz
    have hsource := ((plantGeometry P).continuous_pref U.depth).isOpen_preimage U.base U.isOpen_base
    have htarget := freeGeometry.continuous_pref V.depth |>.isOpen_preimage V.base V.isOpen_base
    exact Filter.Eventually.and (hsource.mem_nhds hz.1)
      ((forward_continuousAt M P z (hU z hz.1).1).tendsto.eventually (htarget.mem_nhds hz.2))
  have openT : IsOpen T := by
    apply isOpen_iff_mem_nhds.mpr
    intro y hy'
    have hsource : IsOpen {z : MotionData | U.onMotion z} := by
      have hc : Continuous (motionPrefix U.depth) := by
        have hcoord := coordinates_inducing.continuous
        exact hcoord.fst.prodMk (continuous_pi fun i => (continuous_apply i.val).comp hcoord.snd)
      exact U.isOpen_base.preimage hc
    have htarget := freeGeometry.continuous_pref V.depth |>.isOpen_preimage V.base V.isOpen_base
    exact Filter.Eventually.and (htarget.mem_nhds hy'.1)
      ((inverse_continuousAt M y (hV y hy'.1).1).tendsto.eventually (hsource.mem_nhds hy'.2))
  -- Prolong the two identities on S and T before requiring either to map into the other.
  have mrot (k : ℕ) : ∀ z : MotionJet, z ∈ S →
      (M.toMotion (M.toOutput P z.val)).rotor k = z.val.rotor k := by
    induction k with
    | zero => exact fun z hz => congrArg Prod.snd (hU z hz.1).2
    | succ k ih =>
      intro z hz
      obtain ⟨γ, hγ⟩ := exists_physical_probe P z
      have hg : Tendsto γ (𝓝 0) (𝓝 z) := tendsto_subtype_rng.mpr (plantProbe_tends hγ)
      have a := hγ.toOutput M (hU z hz.1).1
      have b := a.toMotion P M (hV _ hz.2).1 (hV _ hz.2).2.2.1
      exact (b.rotor k).unique ((hγ.rotor k).congr_of_eventuallyEq <|
        (hg.eventually (openS.mem_nhds hz)).mono fun t h => ih (γ t) h)
  have hm (z : MotionJet) (hz : z ∈ S) : M.toMotion (M.toOutput P z.val) = z.val :=
    motion_ext rfl (congrArg Prod.fst (hU z hz.1).2) (fun k => mrot k z hz)
  have outs (k : ℕ) : ∀ y ∈ T, (M.toOutput P (M.toMotion y)).2 k = y.2 k := by
    induction k with
    | zero => exact fun y hy' => (hV y hy'.1).2.2.2
    | succ k ih =>
      intro y hy'
      have fp := freeProbe_curve y
      have mp := fp.toMotion P M (hV y hy'.1).1 (hV y hy'.1).2.2.1
      let z : MotionJet := ⟨_,(hV y hy'.1).2.1⟩
      have back := mp.toOutput M (hU z hy'.2).1
      exact (back.output k).unique ((fp.output k).congr_of_eventuallyEq <|
        ((freeGeometry.tends y).eventually (openT.mem_nhds hy')).mono fun t h => ih (freeProbe y t) h)
  have ho (y : OutputJet) (hy' : y ∈ T) : M.toOutput P (M.toMotion y) = y :=
    Prod.ext rfl (funext fun k => outs k y hy')
  -- The two restricted sets only involve the old domain depths plus finite map orders.
  obtain ⟨U',hU'⟩ := source_saturated_cylinder (max U.depth (M.forwardLevel+V.depth)) S openS (by
    intro z w he
    have hu := motionPrefix_eq_of_le (Nat.le_max_left _ _) he
    have hv := forward_prefix_congr M P V.depth (motionPrefix_eq_of_le (Nat.le_max_right _ _) he)
    exact and_congr (congrArg (fun t => t ∈ U.base) hu).to_iff
      (congrArg (fun t => t ∈ V.base) hv).to_iff)
  obtain ⟨V',hV'⟩ := target_saturated_cylinder (max V.depth (M.inverseLevel+U.depth)) T openT (by
    intro y z he
    have hv := freePrefix_eq_of_le (Nat.le_max_left _ _) he
    have hu := inverse_prefix_congr M U.depth (freePrefix_eq_of_le (Nat.le_max_right _ _) he)
    exact and_congr (congrArg (fun t => t ∈ V.base) hv).to_iff
      (congrArg (fun t => t ∈ U.base) hu).to_iff)
  refine ⟨{ toChartMaps := localMaps M U' V'
            at_reference := (hU' j).mpr ⟨hj,hy⟩
            forward_smooth := fun z hz => (hU z ((hU' z).mp hz).1).1
            inverse_smooth := fun y hy' => (hV y ((hV' y).mp hy').1).1
            physical := fun y hy' => (hV y ((hV' y).mp hy').1).2.1
            dynamics := fun y hy' => (hV y ((hV' y).mp hy').1).2.2.1
            recover_motion := fun z hz => hm z ((hU' z).mp hz)
            recover_output := fun y hy' => ho y ((hV' y).mp hy')
            forward_into := ?_
            inverse_into := ?_ },rfl⟩
  · intro z hz
    have hsz := (hU' z).mp hz
    apply (hV' (M.toOutput P z.val)).mpr
    refine ⟨hsz.2,?_⟩
    rw [hm z hsz]
    exact hsz.1
  · intro y hy'
    have hty := (hV' y).mp hy'
    let z : MotionJet := ⟨_,(hV y hty.1).2.1⟩
    apply (hU' z).mpr
    refine ⟨hty.2,?_⟩
    change V.onOutput (M.toOutput P (M.toMotion y))
    rw [ho y hty]
    exact hty.1

/-- The local substitutions give a flat chart at the reference. -/
theorem flat_of_local_maps (M : ChartMaps) (P : Plant) (j : MotionJet)
    (hs : ∀ᶠ z in 𝓝 j, SourceCheck M P z)
    (ht : ∀ᶠ y in 𝓝 (M.toOutput P j.val), TargetCheck M P y) : FlatAt P j := by
  obtain ⟨C,_⟩ := exists_chart_of_local_maps M P j hs ht
  exact ⟨C⟩

/-- A source identity for the recovered state and current raw rotor determines the entire
reference jet. Only smoothness of the inverse is used in differentiating its raw-rotor projection. -/
theorem center_motion_of_recovery (M : ChartMaps) (P : Plant) (j : MotionJet)
    (hs : ∀ᶠ z in 𝓝 j, SourceCheck M P z)
    (ht : ∀ᶠ y in 𝓝 (M.toOutput P j.val), ContDiffAt ℝ ∞ M.inverse (freePrefix M.inverseLevel y)) :
    M.toMotion (M.toOutput P j.val) = j.val := by
  have hsm := (forward_continuousAt M P j hs.self_of_nhds.1).tendsto.eventually ht
  have hr (k : ℕ) : ∀ᶠ z : MotionJet in 𝓝 j, (M.toMotion (M.toOutput P z.val)).rotor k = z.val.rotor k := by
    induction k with
    | zero => exact hs.mono fun z hz => congrArg Prod.snd hz.2
    | succ k ih =>
      filter_upwards [hs,hsm,ih.eventually_nhds] with z hx hy hi
      obtain ⟨γ,hγ⟩ := exists_physical_probe P z
      have hg : Tendsto γ (𝓝 0) (𝓝 z) := tendsto_subtype_rng.mpr (plantProbe_tends hγ)
      have hout := hγ.toOutput M hx.1
      have d := hout.deriv _ (freeIter M.inverseLevel (fun q => (M.inverse q).2) k)
        ((smooth_freeIter _ _ _ hy.snd k).differentiableAt (by simp))
      exact d.unique ((hγ.rotor k).congr_of_eventuallyEq (hg.eventually hi))
  exact motion_ext rfl (congrArg Prod.fst hs.self_of_nhds.2) fun k => (hr k).self_of_nhds

end RigidBodyFlatness.M3
