/- The nonsingular constrained Euler--Lagrange initial data yield actual analytic body histories. -/
module
public import RigidBodyFlatness.M5AnalyticBorder
public import RigidBodyFlatness.M5AnalyticTime
public import RigidBodyFlatness.M3Linearization
public import RigidBodyFlatness.M4ChartNormal
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace RigidBodyFlatness.M5
open Matrix Filter
open scoped Topology Matrix.Norms.Elementwise
open RegularODE
attribute [local fun_prop] analyticAt_fst analyticAt_snd

/-- Dotting the derivative of a vector curve with a fixed body axis. -/
private theorem dot_deriv (a : V3) {f : ℝ → V3} {v : V3} {t : ℝ} (hf : HasDerivAt f v t) :
    HasDerivAt (fun s => a ⬝ᵥ f s) (a ⬝ᵥ v) t := by
  simpa using M4.Chart.derivAt_dot (hasDerivAt_const t a) hf

/-- An analytic body arc exists through each regular physical initial datum, with exactly the
initial multiplier and both levels of the moving constraint preserved on a neighborhood. -/
theorem regular_arc (P : Plant) (μ : ℝ) (h : RegularInitial P μ) : Nonempty (BodyArc P μ) := by
  obtain ⟨n₀,r₀,w₀,v₀,hn,ho,h₁,h₂,hE,hd⟩ := h
  let z₀ : Data := (n₀,r₀,w₀)
  have zero : residual P (z₀,(v₀,μ)) = 0 := by
    apply Prod.ext
    · change -EL P n₀ r₀ w₀ v₀ - μ • (P.axis ⨯₃ n₀) = 0
      calc
        _ = -(EL P n₀ r₀ w₀ v₀ + μ • (P.axis ⨯₃ n₀)) := by abel
        _ = 0 := by rw [hE,neg_zero]
    · exact h₂
  obtain ⟨law,ref,an,root⟩ := solve P (z:=z₀) hn ho hd zero
  let field (z : Data) : Data := (z.2.1-z.2.2 ⨯₃ z.1,-(z.2.2 ⨯₃ z.2.1),(law z).1)
  have poly : AnalyticAt ℝ field z₀ := by unfold field; fun_prop
  obtain ⟨Z,hZ,hA,dZ⟩ := AnalyticODE.exists_analytic_integralCurve field z₀ poly
  let n (s : ℝ) := (Z s).1
  let r (s : ℝ) := (Z s).2.1
  let w (s : ℝ) := (Z s).2.2
  let m (s : ℝ) := (law (Z s)).2
  have ct : Tendsto Z (𝓝 0) (𝓝 z₀) := hZ ▸ hA.continuousAt.tendsto
  have dh : ∀ᶠ t in 𝓝 0, HasDerivAt n (r t - w t ⨯₃ n t) t ∧
      HasDerivAt r (-(w t ⨯₃ r t)) t ∧ HasDerivAt w ((law (Z t)).1) t := by
    filter_upwards [dZ] with t ht
    exact ⟨ht.fst,ht.snd.fst,ht.snd.snd⟩
  have solved := ct.eventually root
  have dzero : ∀ᶠ t in 𝓝 0, HasDerivAt (fun s => P.axis ⬝ᵥ (r s-w s ⨯₃ n s)) 0 t := by
    filter_upwards [dh,solved] with t d e
    have diff := dot_deriv P.axis (d.2.1.sub (M3.deriv_cross d.2.2 d.1))
    have normal := congrArg Prod.snd e
    change P.axis ⬝ᵥ (-(w t ⨯₃ r t) - (law (Z t)).1 ⨯₃ n t - w t ⨯₃ (r t-w t ⨯₃ n t))=0 at normal
    rw [show -(w t ⨯₃ r t) - ((law (Z t)).1 ⨯₃ n t + w t ⨯₃ (r t-w t ⨯₃ n t)) =
      -(w t ⨯₃ r t) - (law (Z t)).1 ⨯₃ n t - w t ⨯₃ (r t-w t ⨯₃ n t) by abel,normal] at diff
    exact diff
  have vzero : ∀ᶠ t in 𝓝 0, P.axis ⬝ᵥ (r t-w t ⨯₃ n t)=0 :=
    (AnalyticODE.locally_constant dzero).mono fun t ht => ht.trans (by simpa [r,w,n,hZ,z₀] using h₁)
  have azero : ∀ᶠ t in 𝓝 0, HasDerivAt (fun s => P.axis ⬝ᵥ n s) 0 t := by
    filter_upwards [dh,vzero] with t d e
    exact e ▸ dot_deriv P.axis d.1
  have pos := AnalyticODE.locally_constant azero
  have alaw : AnalyticAt ℝ (fun s => law (Z s)) 0 := (hZ.symm ▸ an).comp (f:=Z) hA
  refine ⟨⟨n,r,w,m,?_,by simpa [n,hZ,z₀] using hn,by simpa [m,hZ] using congrArg Prod.snd ref,?_⟩⟩
  · filter_upwards [hA.eventually_analyticAt,alaw.eventually_analyticAt] with t ha hl
    exact ⟨analyticAt_fst.comp ha,analyticAt_fst.comp (analyticAt_snd.comp ha),
      analyticAt_snd.comp (analyticAt_snd.comp ha),analyticAt_snd.comp hl⟩
  · filter_upwards [dh,pos,solved] with t d p e
    refine ⟨d.1,d.2.1,?_,?_⟩
    · rw [dotProduct_comm,p]
      simpa [n,hZ,z₀,dotProduct_comm P.axis] using ho
    · rw [d.2.2.deriv]
      have el := congrArg Prod.fst e
      change -(EL P (n t) (r t) (w t) (law (Z t)).1) - m t • (P.axis ⨯₃ n t) = 0 at el
      exact neg_eq_zero.mp ((by abel : -(EL P (n t) (r t) (w t) (law (Z t)).1 +
        m t • (P.axis ⨯₃ n t)) = _).trans el)

end RigidBodyFlatness.M5
