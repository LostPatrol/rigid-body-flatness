/- Analytic motion on the tangent null line, with a free angular slope or a positive null-direction thrust. -/
module
public import RigidBodyFlatness.M5DegNull
public import RigidBodyFlatness.M5DegCircle
public import RigidBodyFlatness.M5AnalyticTime
public import RigidBodyFlatness.M5AnalyticBorder
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace RigidBodyFlatness.M5.Degenerate
open Matrix Filter
open scoped Topology Matrix.Norms.Elementwise
attribute [local fun_prop] analyticAt_fst analyticAt_snd

/-- On the null line the angular speed is affine and the circle angle obeys a scalar analytic
ODE. The signed multiplier is the derivative of the normal momentum minus the axial quadratic. -/
private theorem null_arc (P : Plant) (F : Plane P) {L : V3} (S : SquareAt P L) (x₀ dx μ : ℝ)
    (center : (x₀=0 ∧ dx*rho P L F.i=μ) ∨
      ((∀ n : V3, n ⬝ᵥ n=1 → n ⬝ᵥ P.axis=0 → rho P L n=0) ∧
       x₀^2*((P.axis ⨯₃ F.i) ⬝ᵥ (Mc P *ᵥ nullVec L F.i P.axis))=μ)) : Nonempty (BodyArc P μ) := by
  let x (s : ℝ) := x₀+dx*s
  let f (z : ℝ × ℝ) := x z.1 * (L ⬝ᵥ F.circle z.2)
  have hf : AnalyticAt ℝ f (0,0) := by
    exact ((analyticAt_const.add (analyticAt_const.mul analyticAt_fst)).mul
      (RegularODE.analytic_dot analyticAt_const ((F.circle_analytic _).comp analyticAt_snd)))
  obtain ⟨θ,hθ0,hθ,dθ⟩ := AnalyticODE.exists_analytic_timeCurve f 0 hf
  let n (s : ℝ) := F.circle (θ s)
  let T (s : ℝ) := P.axis ⨯₃ n s
  let v (s : ℝ) := nullVec L (n s) P.axis
  let w (s : ℝ) := x s • v s
  let B (s : ℝ) := x s*rho P L (n s)
  let Z (s : ℝ) := P.axis ⬝ᵥ M4.Q P (v s)
  let m (s : ℝ) := deriv B s-(x s)^2*Z s
  have nu (s : ℝ) := (F.circle_spec (θ s)).1
  have nh (s : ℝ) := (F.circle_spec (θ s)).2
  have n0 : n 0=F.i := by simp [n,hθ0,Plane.circle,Plane.dir]
  have x0 : x 0=x₀ := by simp [x]
  have na : AnalyticAt ℝ n 0 := (F.circle_analytic _).comp hθ
  have xa : AnalyticAt ℝ x 0 := by dsimp [x]; fun_prop
  have va : AnalyticAt ℝ v 0 := by dsimp [v,nullVec]; fun_prop
  have wa : AnalyticAt ℝ w 0 := xa.smul va
  have ra : AnalyticAt ℝ (fun s => rho P L (n s)) 0 :=
    RegularODE.analytic_dot (RegularODE.analytic_cross analyticAt_const na)
      (RegularODE.analytic_mulVec (RegularODE.analytic_hess P na) va)
  have ba : AnalyticAt ℝ B 0 := xa.mul ra
  have za : AnalyticAt ℝ Z 0 := by dsimp [Z]; fun_prop
  have ma : AnalyticAt ℝ m 0 := ba.deriv.sub ((xa.pow 2).mul za)
  have piE (s : ℝ) : momentum P (n s) 0 (w s) = B s • T s := by
    rw [momentum,mulVec_zero,sub_zero]; change hess P (n s) *ᵥ (x s • nullVec L (n s) P.axis) = _
    rw [mulVec_smul,square_null_force S (nu s) (nh s),smul_smul]
  refine ⟨⟨n,fun _ => 0,w,m,?_,nu 0,?_,?_⟩⟩
  · filter_upwards [na.eventually_analyticAt,wa.eventually_analyticAt,ma.eventually_analyticAt] with t a b c
    exact ⟨a,analyticAt_const,b,c⟩
  · rcases center with ⟨h0,hμ⟩|⟨rz,hμ⟩
    · have xd : HasDerivAt x dx 0 := by
        simpa only [x,id_eq,mul_one] using (((hasDerivAt_id (0:ℝ)).const_mul dx).const_add x₀)
      have b0 := (xd.mul ra.differentiableAt.hasDerivAt).deriv
      change deriv B 0 = _ at b0
      simpa [m,b0,x0,h0,n0,mul_comm] using hμ
    · have E : B=fun _ => 0 := funext fun s => by
        have rr : rho P L (n s)=0 := rz _ (nu s) (nh s)
        change x s*rho P L (n s)=0; rw [rr,mul_zero]
      simpa [m,E,x0,Z,v,n0,null_axial] using hμ
  · filter_upwards [dθ,wa.eventually_analyticAt,ba.eventually_analyticAt] with s dth haw hab
    let y := x s*(L ⬝ᵥ n s)
    have dn : HasDerivAt n (y • T s) s := (F.circle_deriv _).scomp s dth
    have Ta : P.axis ⨯₃ T s = -(n s) := by
      change P.axis ⨯₃ (P.axis ⨯₃ n s)=_; rw [cross_cross_eq_smul_sub_smul',dotProduct_comm P.axis (n s),nh s,M2.axis_unit]; simp
    have tA : T s ⨯₃ P.axis=n s := by rw [←cross_anticomm,Ta,neg_neg]
    have tn : T s ⨯₃ n s = -P.axis := by
      change P.axis ⨯₃ n s ⨯₃ n s = _; rw [cross_cross_eq_smul_sub_smul,dotProduct_comm P.axis (n s),nh s,nu s]; simp
    have dt : HasDerivAt T ((-y) • n s) s := by
      have e := M3.deriv_cross (hasDerivAt_const s P.axis) dn
      simpa only [map_zero,LinearMap.zero_apply,zero_add,map_smul,Ta,smul_neg,neg_smul] using e
    have k : 0-w s ⨯₃ n s = y • T s := by
      change 0-(x s • (n s-(L ⬝ᵥ n s) • P.axis)) ⨯₃ n s = _
      simp only [map_smul,map_sub,LinearMap.sub_apply,LinearMap.smul_apply,cross_self,zero_sub,smul_neg,neg_neg,smul_smul]; rfl
    have dp := momentum_deriv (P:=P) dn (hasDerivAt_const s (0:V3)) haw.differentiableAt.hasDerivAt
    have q := hab.differentiableAt.hasDerivAt.smul dt
    have pr : hess P (y • T s) *ᵥ w s + hess P (n s) *ᵥ deriv w s =
       deriv B s • T s + B s • ((-y) • n s) := by
      have q' : HasDerivAt (fun t => B t • T t) (B s • ((-y) • n s)+deriv B s • T s) s := q
      rw [← funext piE] at q'
      have hder := dp.unique q'
      simpa [add_comm] using hder
    refine ⟨k ▸ dn,by simpa using hasDerivAt_const s (0:V3),nh s,?_⟩
    rw [EL,k,piE]
    simp only [map_zero,mulVec_zero,add_zero,sub_zero,pr]
    have cq : M4.Q P (v s) ⨯₃ n s = rho P L (n s) • P.axis + Z s • T s := by
      have qr : M4.Q P (v s) = (-rho P L (n s)) • T s+Z s • P.axis := null_quadratic S (nu s) (nh s)
      rw [qr]; simp only [map_add,map_smul,LinearMap.smul_apply,LinearMap.add_apply,tn]
      simp only [neg_smul,smul_neg,neg_neg]; rfl
    have wc : T s ⨯₃ v s = -P.axis-(L ⬝ᵥ n s) • n s := by
      change T s ⨯₃ (n s-(L ⬝ᵥ n s) • P.axis) = _; rw [map_sub,map_smul,tn,tA]
    rw [show w s=x s • v s from rfl,Q_smul]
    simp only [map_smul,LinearMap.smul_apply,cq,wc]
    change _ + _ - _ + (deriv B s-(x s)^2*Z s) • T s=0
    dsimp only [B,y]
    module

/-- A nonzero remaining normal Hessian coefficient sets any signed center thrust by the initial speed slope. -/
theorem nonzero_rho_arc (P : Plant) {L n : V3} (S : SquareAt P L) (hu : n ⬝ᵥ n=1)
    (ho : n ⬝ᵥ P.axis=0) (hr : rho P L n≠0) (μ : ℝ) : Nonempty (BodyArc P μ) :=
  null_arc P ⟨n,hu,ho⟩ S 0 (μ/rho P L n) μ (Or.inl ⟨rfl,div_mul_cancel₀ _ hr⟩)

/-- When all normal Hessian coefficients vanish, a single positive null direction yields the prescribed thrust. -/
theorem positive_null_arc (P : Plant) {L n : V3} (S : SquareAt P L) (hu : n ⬝ᵥ n=1)
    (ho : n ⬝ᵥ P.axis=0) (hr : ∀ k : V3, k ⬝ᵥ k=1 → k ⬝ᵥ P.axis=0 → rho P L k=0)
    (hp : 0 < (P.axis ⨯₃ n) ⬝ᵥ (Mc P *ᵥ nullVec L n P.axis)) {μ : ℝ} (hμ : 0<μ) : Nonempty (BodyArc P μ) := by
  obtain ⟨x,_,hx⟩ := rescale_positive hp hμ
  exact null_arc P ⟨n,hu,ho⟩ S x 0 μ (Or.inr ⟨hr,hx⟩)

end RigidBodyFlatness.M5.Degenerate
