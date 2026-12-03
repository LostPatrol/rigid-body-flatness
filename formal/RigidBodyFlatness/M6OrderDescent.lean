/- Bounded, weighted descent from the raw plant dynamics and an arbitrary complete inverse representative. -/
module
public import RigidBodyFlatness.M6OrderWeights
public import RigidBodyFlatness.M5ChartRank
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace RigidBodyFlatness.M6
open Filter M3 M3.Necessary M5
open scoped Topology ContDiff Matrix.Norms.Elementwise

variable {P : Plant} {j : MotionJet} (C : FlatChart P j)

/-- The complete inverse's state and original rotor values, expressed on free jets. -/
abbrev chartState (z : OutputJet) := (C.toChartMaps.toMotion z).state

/-- Original unprolonged four-rotor readout of the same chart. -/
abbrev chartInput (z : OutputJet) := (C.toChartMaps.toMotion z).rotor 0

/-- The scalar raw-input coefficient for a free variation of slot n in direction u. -/
def inputSlot (u : Four) (n : ℕ) (i : Fin 4) (z : OutputJet) : ℝ :=
  vert n u (chartInput C) z i

/-- Coefficient comparison of the original dynamics in two consecutive free-output slots. -/
theorem chart_slot_step {y : OutputJet} (hy : C.target.onOutput y) (k : ℕ) (u : Four) :
    (fun z => driftJac P (chartState C z,chartInput C z) (vert (k+1) u (chartState C) z) -
        total (vert (k+1) u (chartState C)) z + ∑ i, inputSlot C u (k+1) i z • chartCol C 0 i z)
      =ᶠ[𝓝 y] vert k u (chartState C) := by
  have raw := M4.Lower.raw_obs C hy
  have hs : Observable y (chartState C) := raw.map Prod.fst (by fun_prop)
  have hr : Observable y (chartInput C) := raw.map Prod.snd (by fun_prop)
  have dyn : total (chartState C) =ᶠ[𝓝 y] fun t => P.rhs (chartState C t) (chartInput C t) := by
    filter_upwards [M4.Lower.target_mem C hy] with z hz
    exact ((timeLine_curve z).toMotion P C.toChartMaps (C.inverse_smooth z hz) (C.dynamics z hz)).state.deriv
  filter_upwards [hs.near,hr.near,vert_congr dyn (k+1) u] with z os oraw ez
  have eq := (vert_total _ os k u).symm.trans ez
  have hpair := (os.vert_deriv (k+1) u).prodMk (oraw.vert_deriv (k+1) u)
  have hd := (P.contDiff_rhs.differentiable (by simp) (chartState C z,chartInput C z)).hasFDerivAt.comp_hasDerivAt_of_eq
    0 hpair (by simp [verticalLine])
  change _ = vert (k+1) u (fun t => P.rhs (chartState C t) (chartInput C t)) z at eq
  rw [show vert (k+1) u (fun t => P.rhs (chartState C t) (chartInput C t)) z =
    rawJac P (chartState C z,chartInput C z)
      (vert (k+1) u (chartState C) z,vert (k+1) u (chartInput C) z) from hd.deriv,jac_split] at eq
  apply Eq.trans _ (eq_sub_of_add_eq eq).symm
  change _ - _ + _ = _ + (∑ i, inputSlot C u (k+1) i z • chartCol C 0 i z) - _
  abel

/-- A finite representative on a neighborhood has zero vertical coefficient above its actual arity. -/
private theorem high_slot {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {y : OutputJet} {L k : ℕ} (u : Four) {f : OutputJet → E} (g : FreeLevel L → E)
    (he : f =ᶠ[𝓝 y] fun z => g (freePrefix L z))
    (hs : ∀ᶠ z in 𝓝 y, ContDiffAt ℝ ∞ g (freePrefix L z)) (hk : L<k) : vert k u f =ᶠ[𝓝 y] 0 := by
  apply (vert_congr he k u).trans
  have slot0 : slot L k u = 0 := by
    refine Prod.ext rfl ?_; funext i
    simp [slot,show i.val≠k by have := i.isLt; omega]
  filter_upwards [hs] with z hz
  exact (vert_rep L k u g z (hz.differentiableAt (by simp))).trans (by simp [slot0])

/-- At every point of the genuine chart, each state coefficient is a finite weighted expression.
The input slot n, its time derivative d and the raw column index k satisfy n = l+1+k+d ≤ L. -/
theorem chart_slot_weighted {L : ℕ} (ho : C.CompleteOrderLE L) {y : OutputJet}
    (hy : C.target.onOutput y) (l : ℕ) (u : Four) :
    WeightedColumns y (chartCol C) (inputSlot C u) L l (vert l u (chartState C)) := by
  obtain ⟨g,hg⟩ := ho
  have rep := (M4.Lower.target_mem C hy).mono (fun z hz => hg z hz)
  have sx (k : ℕ) (hk : L<k) : vert k u (chartState C) =ᶠ[𝓝 y] 0 := by
    apply high_slot u (fun v => (g v).1) _ _ hk
    · exact rep.mono fun z h => congrArg Prod.fst h.2.symm
    · exact rep.mono fun z h => h.1.fst
  have su (k : ℕ) (hk : L<k) : vert k u (chartInput C) =ᶠ[𝓝 y] 0 := by
    apply high_slot u (fun v => (g v).2) _ _ hk
    · exact rep.mono fun z h => congrArg Prod.snd h.2.symm
    · exact rep.mono fun z h => h.1.snd
  have top : WeightedColumns y (chartCol C) (inputSlot C u) L L (vert L u (chartState C)) := by
    apply WeightedColumns.zero.congr
    have vh := sx (L+1) (by omega)
    filter_upwards [vh,total_congr vh,su (L+1) (by omega),chart_slot_step C hy L u] with z hx hd hr he
    rw [hd] at he
    simpa [inputSlot,hx,hr,total] using he
  have hc := chartCol_observable C hy
  have oraw : Observable y (chartInput C) := (M4.Lower.raw_obs C hy).map Prod.snd (by fun_prop)
  have ha (n : ℕ) (i : Fin 4) : Observable y (inputSlot C u n i) :=
    (oraw.vert n u).map (fun v => v i) (by fun_prop)
  have descend (d k : ℕ) (bound : k+d=L) :
      WeightedColumns y (chartCol C) (inputSlot C u) L k (vert k u (chartState C)) := by
    induction d generalizing k with
    | zero =>
      have e : k=L := by omega
      exact e ▸ top
    | succ d ih =>
      have next := ih (k+1) (by omega)
      apply ((next.step (fun z => driftJac P (chartState C z,chartInput C z)) hc ha (chartCol_shift C hy)).add
        (WeightedColumns.inputs (by omega))).congr
      exact chart_slot_step C hy k u
  by_cases hl : l≤L
  · exact descend (L-l) l (by omega)
  · exact WeightedColumns.zero.congr (sx l (by omega)).symm

end RigidBodyFlatness.M6
