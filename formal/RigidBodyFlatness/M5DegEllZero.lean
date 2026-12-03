/- The zero-shift degenerate branch: its physical transverse column and the original two signed balance equations. -/
module
public import RigidBodyFlatness.M5DegNullArc
public import RigidBodyFlatness.M5AnalyticCircleFrame
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace RigidBodyFlatness.M5.Degenerate
open Matrix Filter
open scoped Topology Matrix.Norms.Elementwise

/-- Harmonicity of the actual Euler term proves `Q(a)=-a×Ma` in the zero-shift, zero-normal branch. -/
theorem zero_shift_axial {P : Plant} (S : SquareAt P 0) (hd : M4.Q P P.axis ≠ 0)
    (hr : ∀ n : V3, n ⬝ᵥ n=1 → n ⬝ᵥ P.axis=0 → rho P 0 n=0) :
    M4.Q P P.axis = -(P.axis ⨯₃ (Mc P *ᵥ P.axis)) ∧ Mc P *ᵥ P.axis≠0 := by
  let F := Plane.aligned (M4.Q P P.axis) hd (by rw [dotProduct_comm,longitudinal,dot_self_cross,neg_zero])
  have each (u : V3) (hu : u ⬝ᵥ u=1) (ho : u ⬝ᵥ P.axis=0) : Mc P *ᵥ gyro P u=0 := by
    have e := null_quadratic S hu ho
    simp only [nullVec,zero_dotProduct,zero_smul,sub_zero,hr u hu ho,neg_zero,zero_add] at e
    have i := (F.projected_gyro u ho).1
    have j := (F.projected_gyro u ho).2
    have ii : F.i ⬝ᵥ (Mc P *ᵥ gyro P u)=0 := by rw [←i,e,dotProduct_smul,F.horizontal,smul_zero]
    have jj : F.j ⬝ᵥ (Mc P *ᵥ gyro P u)=0 := by rw [←j,e,dotProduct_smul,F.ja_zero,smul_zero]
    simpa only [ii,jj,axis_Mc,zero_smul,zero_add] using F.resolve (Mc P *ᵥ gyro P u)
  have eh := congrArg (Mc P).mulVec F.gyro_harmonic
  simp only [mulVec_add,each _ F.unit F.horizontal,each _ F.j_unit F.ja_zero,zero_add,mulVec_zero] at eh
  have d : M4.Q P P.axis = -(P.axis ⨯₃ (Mc P *ᵥ P.axis)) := by
    change Mc P *ᵥ gyro P P.axis - _ = _; rw [eh,zero_sub]; rfl
  refine ⟨d,fun z => hd ?_⟩
  rw [d,z,map_zero,neg_zero]

/-- The restricted square with zero shift determines the mixed Hessian on every body normal,
including its axial component. -/
theorem zero_shift_mixed {P : Plant} (F : Plane P) (S : SquareAt P 0) : ∃ k : ℝ,
    ∀ n : V3, n ⬝ᵥ P.axis=0 → hess P n *ᵥ P.axis =
      (-k) • (P.axis ⨯₃ n)+(2*(n ⬝ᵥ M4.Q P P.axis)) • P.axis := by
  let B := polarMap P P.axis
  have pure (n : V3) (ho : n ⬝ᵥ P.axis=0) : n ⬝ᵥ B n=0 := by
    change n ⬝ᵥ polar P P.axis n=0; rw [polar_swap]; simpa using (square_coeff S ho).2
  have ii := pure F.i F.horizontal; have jj := pure F.j F.ja_zero
  have ij := pure (F.i+F.j) (by rw [add_dotProduct,F.horizontal,F.ja_zero,add_zero])
  simp only [map_add,add_dotProduct,dotProduct_add,ii,jj,zero_add,add_zero] at ij
  let k := F.j ⬝ᵥ B F.i
  have ji : F.i ⬝ᵥ B F.j = -k := by dsimp [k]; linarith
  have aa : polar P P.axis P.axis=(2:ℝ) • M4.Q P P.axis := by rw [polar,← two_smul ℝ,Q_smul]; module
  have hex (n : V3) : hess P n *ᵥ P.axis = (n ⬝ᵥ B F.i) • F.i + (n ⬝ᵥ B F.j) • F.j +
      (2*(n ⬝ᵥ M4.Q P P.axis)) • P.axis := by
    have e := F.resolve (hess P n *ᵥ P.axis)
    change _=(n ⬝ᵥ polar P P.axis F.i) • F.i+(n ⬝ᵥ polar P P.axis F.j) • F.j+_
    simpa only [hess_pair,polar_swap P F.i P.axis,polar_swap P F.j P.axis,aa,dotProduct_smul,smul_eq_mul] using e
  refine ⟨k,fun n hn => ?_⟩
  obtain ⟨x,y,ne⟩ : ∃ x y, F.dir x y=n := ⟨_,_,(F.expand n hn).symm⟩
  rw [←ne,hex,F.turn_dir]
  simp only [Plane.dir,add_dotProduct,smul_dotProduct,smul_eq_mul,ii,jj,ji,mul_zero,zero_add,add_zero]
  dsimp only [k]; module

/-- S3's axial and tangent multiplier equations are exactly the two nonzero components
of the physical Euler–Lagrange residual at any point of the zero-shift circular ansatz. -/
theorem zero_shift_residual {P : Plant} (S : SquareAt P 0)
    (hr : ∀ n : V3, n ⬝ᵥ n=1 → n ⬝ᵥ P.axis=0 → rho P 0 n=0)
    (hd : M4.Q P P.axis= -(P.axis ⨯₃ (Mc P *ᵥ P.axis))) {k : ℝ}
    (hk : ∀ n : V3, n ⬝ᵥ P.axis=0 → hess P n *ᵥ P.axis =
      (-k) • (P.axis ⨯₃ n)+(2*(n ⬝ᵥ M4.Q P P.axis)) • P.axis)
    (n : V3) (hu : n ⬝ᵥ n=1) (ho : n ⬝ᵥ P.axis=0) (x z dz μ : ℝ) :
    let T := P.axis ⨯₃ n
    let c := Mc P *ᵥ P.axis
    EL P n 0 (x • n + z • P.axis) ((-(x*z)) • T+dz • P.axis) + μ • T =
       (-(2*(T ⬝ᵥ c)*dz + (n ⬝ᵥ c)*z^2)) • P.axis +
       (μ+((T ⬝ᵥ c)*x*z+k*dz-x^2*(T ⬝ᵥ (Mc P *ᵥ n)))) • T := by
  let a := P.axis; let T := P.axis ⨯₃ n; let c := Mc P *ᵥ P.axis
  let D := T ⬝ᵥ c; let G := n ⬝ᵥ c; let A := T ⬝ᵥ (Mc P *ᵥ n)
  have th : T ⬝ᵥ a=0 := (dotProduct_comm _ _).trans (dot_self_cross _ _)
  have tu : T ⬝ᵥ T=1 := by rw [show T=a ⨯₃ n from rfl,cross_dot_cross,M2.axis_unit,hu,ho]; ring
  have ta : T ⨯₃ a=n := by change a ⨯₃ n ⨯₃ a=n; rw [cross_cross_eq_smul_sub_smul,M2.axis_unit,ho]; simp
  have atn : a ⨯₃ T= -n := (cross_anticomm _ _).symm.trans (congrArg Neg.neg ta)
  have tn : T ⨯₃ n= -a := by change a ⨯₃ n ⨯₃ n=_; rw [cross_cross_eq_smul_sub_smul,dotProduct_comm a n,ho,hu]; simp
  have nd : n ⬝ᵥ M4.Q P P.axis=D := by
    rw [hd,dotProduct_neg,triple_product_permutation n P.axis,triple_product_permutation P.axis,
      ← cross_anticomm P.axis n,dotProduct_neg,neg_neg,dotProduct_comm]
  have td : T ⬝ᵥ M4.Q P P.axis= -G := by
    rw [hd,dotProduct_neg,cross_dot_cross,M2.axis_unit,ho,one_mul,mul_zero,sub_zero]
  have null_all (v : V3) (vh : v ⬝ᵥ a=0) : hess P v *ᵥ v=0 := by
    by_cases vz : v=0
    · simp [vz]
    · let r := (M2.length3 v)⁻¹
      have rn : r≠0 := inv_ne_zero (M2.length3_pos vz).ne'
      have vu : (r • v) ⬝ᵥ (r • v)=1 := M2.normalize_unit vz
      have vh' : (r • v) ⬝ᵥ a=0 := by simp [smul_dotProduct,vh]
      have e := square_null_force S vu vh'
      simp only [nullVec,zero_dotProduct,zero_smul,sub_zero,hr _ vu vh',hess_smul,smul_mulVec,mulVec_smul] at e
      exact (smul_eq_zero.mp ((smul_eq_zero.mp e).resolve_left rn)).resolve_left rn
  have m0 := null_all n ho
  have mt := null_all T th
  have mm := null_all (n+T) (by rw [add_dotProduct,ho,th,add_zero])
  simp only [hess_add,add_mulVec,mulVec_add,m0,mt,zero_add,add_zero] at mm
  have Htn : hess P T *ᵥ n = -(hess P n *ᵥ T) := by linear_combination (norm := abel) mm
  have Hn : hess P n *ᵥ a=(-k) • T+(2*D) • a := by rw [hk n ho,nd]
  have Ht : hess P T *ᵥ a=k • n+(-2*G) • a := by rw [hk T th,td,atn]; module
  have qn := null_quadratic S hu ho
  have axn := null_axial P 0 n
  simp only [nullVec,zero_dotProduct,zero_smul,sub_zero,hr n hu ho,neg_zero,zero_add] at qn axn
  have tQn : T ⬝ᵥ M4.Q P n=0 := by rw [qn,dotProduct_smul,th,smul_zero]
  have B : T ⬝ᵥ polar P n a=k := by rw [←hess_pair, Ht,dotProduct_add,dotProduct_smul,dotProduct_smul,hu,ho]; simp
  let w := x • n+z • a
  have aq : a ⬝ᵥ M4.Q P w= -x^2*A-x*z*D := by
    rw [longitudinal,triple_product_permutation P.axis,triple_product_permutation w,dotProduct_comm (Mc P *ᵥ w)]
    dsimp only [w,a,T,c,A,D]
    simp only [map_add,map_smul,cross_self,smul_zero,add_zero,mulVec_add,mulVec_smul,
      smul_dotProduct,dotProduct_add,dotProduct_smul,smul_eq_mul]; ring
  have tq : T ⬝ᵥ M4.Q P w = k*x*z-G*z^2 := by
    rw [show w=x • n+z • P.axis from rfl,Q_add_smul,dotProduct_add,dotProduct_add,
      dotProduct_smul,dotProduct_smul,dotProduct_smul,tQn,B,td]; simp only [smul_eq_mul]; ring
  have Qc : M4.Q P w ⨯₃ n = (-x^2*A-x*z*D) • T-(k*x*z-G*z^2) • a := by
    conv_lhs => rw [plane_components a n (M4.Q P w) (M2.axis_unit P) hu ho]
    change ((_ • n + (T ⬝ᵥ M4.Q P w) • T + (a ⬝ᵥ M4.Q P w) • a) ⨯₃ n) = _
    rw [aq,tq]; simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,cross_self,tn,smul_zero,zero_add,smul_neg]
    abel
  have kin : 0-w ⨯₃ n = (-z) • T := by simp [w,T,map_smul,map_add,LinearMap.add_apply,LinearMap.smul_apply,cross_self,a]
  change EL P n 0 w ((-(x*z)) • T+dz • a)+μ • T = (-(2*D*dz+G*z^2)) • a+(μ+(D*x*z+k*dz-x^2*A)) • T
  rw [EL,kin,Qc]
  simp only [momentum,w,mulVec_zero,sub_zero,map_zero,mulVec_add,mulVec_smul,m0,Hn,Ht,hess_smul,smul_mulVec,Htn,
    LinearMap.smul_apply,LinearMap.add_apply,map_smul,map_add,tn,ta,cross_self,smul_zero,zero_add,add_zero]
  dsimp only [T]; module

/-- An actual unit normal, angular rates and the angular acceleration for the original Case III(a)
equations. No sign condition on the mixed coefficient or the remaining physical horizontal map. -/
theorem zero_shift_choices (P : Plant) (k : ℝ) (hc : Mc P *ᵥ P.axis ≠ 0) {μ : ℝ} (hμ : 0<μ) :
    ∃ (n : V3) (x z dz : ℝ), n ⬝ᵥ n=1 ∧ n ⬝ᵥ P.axis=0 ∧
      (P.axis ⨯₃ n) ⬝ᵥ (Mc P *ᵥ P.axis) ≠ 0 ∧
      2*((P.axis ⨯₃ n) ⬝ᵥ (Mc P *ᵥ P.axis))*dz + (n ⬝ᵥ (Mc P *ᵥ P.axis))*z^2=0 ∧
      x^2*((P.axis ⨯₃ n) ⬝ᵥ (Mc P *ᵥ n))-((P.axis ⨯₃ n) ⬝ᵥ (Mc P *ᵥ P.axis))*x*z-k*dz=μ := by
  let c := Mc P *ᵥ P.axis
  let F := Plane.aligned c hc ((dotProduct_comm _ _).trans (axis_Mc P _))
  let m := M2.length3 c
  have hm : 0<m := M2.length3_pos hc
  have ec : m • F.i=c := Plane.aligned_value (v:=c) hc _
  have g (u v : ℝ) : F.dir u v ⬝ᵥ c=m*u := by rw [←ec,dotProduct_smul,F.first,smul_eq_mul]
  have d (u v : ℝ) : (P.axis ⨯₃ F.dir u v) ⬝ᵥ c=m*(-v) := by rw [F.turn_dir,g]
  have unit (u v : ℝ) : F.dir u v ⬝ᵥ F.dir u v=u^2+v^2 := by
    simp only [Plane.dir,add_dotProduct,dotProduct_add,smul_dotProduct,dotProduct_smul,smul_eq_mul,
      F.unit,F.j_unit,F.ij_zero,(dotProduct_comm F.j F.i).trans F.ij_zero]; ring
  change ∃ n x z dz, _ ∧ _ ∧ (P.axis ⨯₃ n) ⬝ᵥ c ≠ 0 ∧
    2*((P.axis ⨯₃ n) ⬝ᵥ c)*dz+(n ⬝ᵥ c)*z^2=0 ∧ x^2*((P.axis ⨯₃ n) ⬝ᵥ (Mc P *ᵥ n))-((P.axis ⨯₃ n) ⬝ᵥ c)*x*z-k*dz=μ
  by_cases hk : k=0
  · let n := F.dir 0 1
    let A := (P.axis ⨯₃ n) ⬝ᵥ (Mc P *ᵥ n)
    refine ⟨n,1,(A-μ)/(-m),0,by rw [unit]; norm_num,F.dir_horizontal _ _,by simpa [n,d] using hm.ne',?_,?_⟩
    · simp [n,d,g]
    · change 1^2*A-_ * 1 * ((A-μ)/(-m))-k*0=μ
      rw [show (P.axis ⨯₃ n) ⬝ᵥ c= -m by simp [n,d]]; field_simp; ring
  · let r := Real.sqrt (1/2)
    have hr : 0<r := Real.sqrt_pos.2 (by norm_num)
    have hsq : r^2=1/2 := Real.sq_sqrt (by norm_num)
    obtain ⟨u,v,hu,hv,hratio⟩ : ∃ u v : ℝ, u^2+v^2=1 ∧ m*(-v)≠0 ∧ 0<k*(m*u)/(2*(m*(-v))) := by
      rcases lt_or_gt_of_ne hk with h|h
      · exact ⟨r,r,by linarith,mul_ne_zero hm.ne' (neg_ne_zero.mpr hr.ne'),
          div_pos_of_neg_of_neg (mul_neg_of_neg_of_pos h (mul_pos hm hr))
            (mul_neg_of_pos_of_neg (by norm_num) (mul_neg_of_pos_of_neg hm (neg_neg_of_pos hr)))⟩
      · refine ⟨r,-r,by nlinarith,by simp [hr.ne',hm.ne'],?_⟩; rw [neg_neg]; positivity
    obtain ⟨z,_,hz⟩ := rescale_positive hratio hμ
    refine ⟨F.dir u v,0,z,-(m*u)*z^2/(2*(m*(-v))),by rw [unit,hu],F.dir_horizontal _ _,by rw [d]; exact hv,?_,?_⟩
    · have vn : v≠0 := by intro ve; simp [ve] at hv
      rw [d,g]; field_simp [vn,hm.ne']; ring
    · rw [d]; simp only [zero_pow (by decide : 2≠0),zero_mul,mul_zero,sub_zero,zero_sub]
      rw [← hz]; ring

/-- Integrating the two original zero-shift multiplier equations gives a real analytic physical
arc, including when the mixed coefficient vanishes. The nonzero denominator is proved from
the signed choice of the initial normal and persists on a neighborhood of physical time zero. -/
theorem zero_shift_original_arc {P : Plant} (S : SquareAt P 0) (hd : M4.Q P P.axis≠0)
    (hr : ∀ n : V3, n ⬝ᵥ n=1 → n ⬝ᵥ P.axis=0 → rho P 0 n=0)
    {μ : ℝ} (hμ : 0<μ) : Nonempty (BodyArc P μ) := by
  obtain ⟨ha,hc⟩ := zero_shift_axial S hd hr
  let c := Mc P *ᵥ P.axis
  obtain ⟨k,hk⟩ := zero_shift_mixed (Plane.aligned c hc ((dotProduct_comm _ _).trans (axis_Mc P _))) S
  obtain ⟨n₀,x,z₀,dz₀,hu,hh,hn,he,hm⟩ := zero_shift_choices P k hc hμ
  let F : Plane P := ⟨n₀,hu,hh⟩
  have f₀ : F.circle 0=n₀ := by simp [Plane.circle,Plane.dir,F]
  let T (θ : ℝ) := P.axis ⨯₃ F.circle θ
  let D (θ : ℝ) := T θ ⬝ᵥ c
  let G (θ : ℝ) := F.circle θ ⬝ᵥ c
  let A (θ : ℝ) := T θ ⬝ᵥ (Mc P *ᵥ F.circle θ)
  have Ta (θ : ℝ) : AnalyticAt ℝ T θ := RegularODE.analytic_cross analyticAt_const (F.circle_analytic θ)
  have Da (θ : ℝ) : AnalyticAt ℝ D θ := RegularODE.analytic_dot (Ta θ) analyticAt_const
  have Ga (θ : ℝ) : AnalyticAt ℝ G θ := RegularODE.analytic_dot (F.circle_analytic θ) analyticAt_const
  have Aa (θ : ℝ) : AnalyticAt ℝ A θ :=
    RegularODE.analytic_dot (Ta θ) (RegularODE.analytic_mulVec analyticAt_const (F.circle_analytic θ))
  have d₀ : D 0≠0 := by simpa only [D,T,c,f₀] using hn
  let accel (v : ℝ × ℝ) := -(G v.1)*v.2^2/(2*D v.1)
  let field (v : ℝ × ℝ) := (-v.2,accel v)
  have acca : AnalyticAt ℝ accel (0,z₀) := by
    have gg : AnalyticAt ℝ (fun v : ℝ × ℝ => G v.1) (0,z₀) := (Ga _).comp analyticAt_fst
    have dd : AnalyticAt ℝ (fun v : ℝ × ℝ => D v.1) (0,z₀) := (Da _).comp analyticAt_fst
    exact (gg.neg.mul (analyticAt_snd.pow 2)).div (analyticAt_const.mul dd) (mul_ne_zero (by norm_num) d₀)
  obtain ⟨q,q₀,qa,dq⟩ := AnalyticODE.exists_analytic_integralCurve field (0,z₀) (analyticAt_snd.neg.prod acca)
  let θ (s : ℝ) := (q s).1
  let z (s : ℝ) := (q s).2
  let n (s : ℝ) := F.circle (θ s)
  let w (s : ℝ) := x • n s+z s • P.axis
  let thrust (s : ℝ) := x^2*A (θ s)-D (θ s)*x*z s-k*accel (q s)
  have θ₀ : θ 0=0 := congrArg Prod.fst q₀
  have z₀' : z 0=z₀ := congrArg Prod.snd q₀
  have θa : AnalyticAt ℝ θ 0 := analyticAt_fst.comp qa
  have za : AnalyticAt ℝ z 0 := analyticAt_snd.comp qa
  have na : AnalyticAt ℝ n 0 := (F.circle_analytic _).comp θa
  have wa : AnalyticAt ℝ w 0 := by
    exact ((analyticAt_const (v:=x)).smul na).add (za.smul (analyticAt_const (v:=P.axis)))
  have ma : AnalyticAt ℝ thrust 0 :=
    ((analyticAt_const.mul ((Aa _).comp θa)).sub ((((Da _).comp θa).mul analyticAt_const).mul za)).sub
      (analyticAt_const.mul ((q₀.symm ▸ acca).comp qa))
  have den : ∀ᶠ t in 𝓝 0, D (θ t) ≠ 0 := by
    apply (((Da _).comp θa).continuousAt).eventually_ne
    change D (θ 0)≠0; rwa [θ₀]
  have acc₀ : accel (0,z₀)=dz₀ := by
    apply (div_eq_iff (mul_ne_zero (by norm_num) d₀)).2
    change -(G 0)*z₀^2=dz₀*(2*D 0)
    dsimp only [G,D,T,c]; rw [f₀]; linarith
  refine ⟨⟨n,fun _ => 0,w,thrust,?_,(F.circle_spec _).1,?_,?_⟩⟩
  · filter_upwards [na.eventually_analyticAt,wa.eventually_analyticAt,ma.eventually_analyticAt] with t tna twa tma
    exact ⟨tna,analyticAt_const,twa,tma⟩
  · have eq₀ : accel (q 0)=dz₀ := (congrArg accel q₀).trans acc₀
    simpa only [thrust,θ₀,z₀',eq₀,A,D,T,f₀,c] using hm
  · filter_upwards [dq,den] with t qt dt
    have dθ : HasDerivAt θ (-z t) t := qt.fst
    have dz : HasDerivAt z (accel (q t)) t := qt.snd
    have dn : HasDerivAt n ((-z t) • T (θ t)) t := (F.circle_deriv _).scomp t dθ
    have dw : HasDerivAt w ((-(x*z t)) • T (θ t)+accel (q t) • P.axis) t := by
      have dp : HasDerivAt w (x • ((-z t) • T (θ t))+accel (q t) • P.axis) t :=
        (dn.const_smul x).add (dz.smul_const P.axis)
      simpa only [smul_smul,mul_neg] using dp
    have kn : 0-w t ⨯₃ n t=(-z t) • T (θ t) := by
      simp only [w,map_add,LinearMap.add_apply,map_smul,LinearMap.smul_apply,cross_self,smul_zero,
        zero_add,zero_sub,neg_smul]; rfl
    have e (u : ℝ) := zero_shift_residual S hr ha hk (n t) (F.circle_spec _).1 (F.circle_spec _).2
      x (z t) (accel (q t)) u
    have balance : 2*D (θ t)*accel (q t)+G (θ t)*(z t)^2=0 := by
      change 2*D (θ t)*(-(G (θ t))*(z t)^2/(2*D (θ t)))+G (θ t)*(z t)^2=0
      field_simp [dt]; ring
    refine ⟨kn ▸ dn,by simpa using hasDerivAt_const t (0:V3),(F.circle_spec _).2,?_⟩
    rw [dw.deriv,e]
    change (-(2*D (θ t)*accel (q t)+G (θ t)*(z t)^2)) • P.axis+
      (thrust t+(D (θ t)*x*z t+k*accel (q t)-x^2*A (θ t))) • T (θ t)=0
    rw [balance]; dsimp only [thrust]; module

end RigidBodyFlatness.M5.Degenerate
