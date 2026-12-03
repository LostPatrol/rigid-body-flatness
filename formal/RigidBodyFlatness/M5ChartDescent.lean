/- Descending independent output-derivative slots of the complete inverse for an arbitrary raw plant. -/
module
public import RigidBodyFlatness.M5ChartTransport
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace RigidBodyFlatness.M5
open Matrix Filter M3 M3.Necessary
open scoped Topology ContDiff Matrix.Norms.Elementwise

/-- A raw independent input variation is the sum of its four physical channels. -/
theorem jac_split (P : Plant) (x : State) (u : Four) (dx : State) (du : Four) :
    rawJac P (x,u) (dx,du) = driftJac P (x,u) dx +
      ∑ i, du i • tangentState x (P.varInput x (Pi.single i 1)) := by
  let J := rawJac P (x,u)
  let K := J.comp (ContinuousLinearMap.inr ℝ State Four)
  have decomp : ∑ i, du i • (Pi.single i 1 : Four) = du := by
    ext j; simp [Pi.single_apply]
  change J (dx,du) = J (dx,0) + _
  rw [show (dx,du) = (dx,0) + (0,du) by simp,map_add]
  congr 1
  calc
    J (0,du) = K (∑ i, du i • (Pi.single i 1 : Four)) := by rw [decomp]; rfl
    _ = _ := by simp only [map_sum,map_smul]; refine Finset.sum_congr rfl fun i _ => congrArg (du i • ·) (inputJac_action P x u _)

/-- Every vertical state variation in a genuine inverse chart is locally a finite combination of actual columns. -/
theorem chart_vertical_columns {P : Plant} {j : MotionJet} (C : FlatChart P j)
    {y : OutputJet} (hy : C.target.onOutput y) (u : Four) (l : Fin (C.inverseLevel+1)) :
    Columns y (chartCol C) (vert l.val u (fun t => (C.toChartMaps.toMotion t).state)) := by
  let s := fun t => (C.toChartMaps.toMotion t).state
  let r := fun t => (C.toChartMaps.toMotion t).rotor 0
  let A := fun t => driftJac P (s t,r t)
  have H := M4.Lower.raw_obs C hy
  have hs : Observable y s := H.map Prod.fst (by fun_prop)
  have hr : Observable y r := H.map Prod.snd (by fun_prop)
  have hc := chartCol_observable C hy
  have dyn : total s =ᶠ[𝓝 y] fun t => P.rhs (s t) (r t) := by
    filter_upwards [M4.Lower.target_mem C hy] with t ht
    exact ((timeLine_curve t).toMotion P C.toChartMaps (C.inverse_smooth t ht) (C.dynamics t ht)).state.deriv
  have step (k : ℕ) (ih : Columns y (chartCol C) (vert (k+1) u s)) : Columns y (chartCol C) (vert k u s) := by
    let a (i : Fin 4) (t : OutputJet) := vert (k+1) u r t i
    have ha (i : Fin 4) : Observable y (a i) := (hr.vert (k+1) u).map (fun v => v i) (by fun_prop)
    apply ((ih.step A hc (chartCol_shift C hy)).add (Columns.sum_terms a ha)).congr
    filter_upwards [hs.near,hr.near,vert_congr dyn (k+1) u] with z os oraw ez
    have eq := (vert_total s os k u).symm.trans ez
    have hpair := (os.vert_deriv (k+1) u).prodMk (oraw.vert_deriv (k+1) u)
    have hd := (P.contDiff_rhs.differentiable (by simp) (s z,r z)).hasFDerivAt.comp_hasDerivAt_of_eq 0
      hpair (by simp [verticalLine])
    change _ = vert (k+1) u (fun t => P.rhs (s t) (r t)) z at eq
    rw [show vert (k+1) u (fun t => P.rhs (s t) (r t)) z =
      rawJac P (s z,r z) (vert (k+1) u s z,vert (k+1) u r z) from hd.deriv,jac_split] at eq
    change A z (vert (k+1) u s z) - total (vert (k+1) u s) z +
      (∑ i, a i z • chartCol C 0 i z) = vert k u s z
    apply Eq.trans _ (eq_sub_of_add_eq eq).symm
    change _ = A z _ + (∑ i, a i z • chartCol C 0 i z) - _
    abel
  let q := C.inverseLevel
  have top : Columns y (chartCol C) (vert (q+1) u s) := by
    apply Columns.zero.congr
    filter_upwards [M4.Lower.target_mem C hy] with z hz
    have slot0 : slot q (q+1) u = 0 := by
      refine Prod.ext rfl ?_; funext i; simp [slot,ne_of_lt i.isLt]
    symm
    exact (vert_rep q (q+1) u (fun a => (C.inverse a).1) z
      ((C.inverse_smooth z hz).fst.differentiableAt (by simp))).trans (by simp [slot0])
  have down (d k : ℕ) (h : q+1=k+d) : Columns y (chartCol C) (vert k u s) := by
    induction d generalizing k with
    | zero =>
      have e : k=q+1 := by omega
      exact e ▸ top
    | succ d ih => exact step k (ih (k+1) (by omega))
  exact down (q+1-l.val) l.val (by have := l.isLt; dsimp [q]; omega)

end RigidBodyFlatness.M5
