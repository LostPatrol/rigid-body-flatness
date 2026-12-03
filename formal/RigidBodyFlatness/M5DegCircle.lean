/- Exact angular circle kinematics and the axis-spin witness for the degenerate zero-axial case. -/
module
public import RigidBodyFlatness.M5DegReduction
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace RigidBodyFlatness.M5.Degenerate
open Matrix Filter
open scoped Topology Matrix.Norms.Elementwise

/-- The oriented horizontal unit circle given by the physical frame, with the given body time unchanged. -/
def Plane.circle {P : Plant} (F : Plane P) (t : ℝ) := F.dir (Real.cos t) (Real.sin t)

/-- The quarter-turn acting on either vector of the physical plane. -/
theorem Plane.turn_dir {P : Plant} (F : Plane P) (x y : ℝ) :
    P.axis ⨯₃ F.dir x y = F.dir (-y) x := by
  have e : P.axis ⨯₃ F.j = -F.i := by
    rw [Plane.j,cross_cross_eq_smul_sub_smul',dotProduct_comm P.axis F.i,F.horizontal,M2.axis_unit]; simp
  simp only [Plane.dir,map_add,map_smul,e,smul_neg,neg_smul]; exact add_comm _ _

/-- Every point of the rotating normal stays in the actual horizontal unit circle. -/
theorem Plane.circle_spec {P : Plant} (F : Plane P) (t : ℝ) : F.circle t ⬝ᵥ F.circle t=1 ∧
    F.circle t ⬝ᵥ P.axis=0 := by
  refine ⟨?_,F.dir_horizontal _ _⟩
  have ij : F.i ⬝ᵥ F.j=0 := dot_cross_self _ _
  have ji : F.j ⬝ᵥ F.i=0 := (dotProduct_comm _ _).trans ij
  simp only [Plane.circle,Plane.dir,dotProduct_add,add_dotProduct,dotProduct_smul,smul_dotProduct,
    smul_eq_mul,F.unit,F.j_unit,ij,ji,mul_zero,add_zero,zero_add,mul_one]
  nlinarith [Real.sin_sq_add_cos_sq t]

/-- The exact derivative of the oriented body circle is the physical quarter-turn. -/
theorem Plane.circle_deriv {P : Plant} (F : Plane P) (t : ℝ) :
    HasDerivAt F.circle (P.axis ⨯₃ F.circle t) t := by
  rw [Plane.circle,F.turn_dir]
  exact ((Real.hasDerivAt_cos t).smul_const F.i).add ((Real.hasDerivAt_sin t).smul_const F.j)

/-- The horizontal spin uses analytic trigonometric maps. -/
theorem Plane.circle_analytic {P : Plant} (F : Plane P) (t : ℝ) : AnalyticAt ℝ F.circle t := by
  unfold Plane.circle Plane.dir; fun_prop

/-- In Case II the physical restrictions on the Hessian force the same single mixed coefficient
at every horizontal normal. The scalar is computed in any physical horizontal frame. -/
theorem caseII_mixed (P : Plant) (F : Plane P) (deg : TangentDegenerate P)
    (hz : M4.Q P P.axis=0) : ∃ k : ℝ, ∀ n : V3, n ⬝ᵥ P.axis=0 →
    hess P n *ᵥ P.axis = (-k) • (P.axis ⨯₃ n) := by
  let B := polarMap P P.axis
  have pure (n : V3) (h : n ⬝ᵥ P.axis=0) : n ⬝ᵥ B n=0 := by
    have d := degenerate_discriminant P deg n h
    rw [hz,dotProduct_zero,mul_zero,polar_swap P n P.axis] at d
    change n ⬝ᵥ polar P P.axis n=0; nlinarith
  have ii := pure F.i F.horizontal
  have jh : F.j ⬝ᵥ P.axis=0 := by rw [dotProduct_comm]; exact dot_self_cross _ _
  have jj := pure F.j jh
  have ij := pure (F.i+F.j) (by rw [add_dotProduct,F.horizontal,jh,add_zero])
  simp only [map_add,dotProduct_add,add_dotProduct,ii,jj,zero_add,add_zero] at ij
  have aa : B P.axis=0 := by
    change M4.Q P (P.axis+P.axis)-M4.Q P P.axis-M4.Q P P.axis=0
    rw [← two_smul ℝ,Q_smul,hz]; simp
  let k := F.j ⬝ᵥ B F.i
  have xy : F.i ⬝ᵥ B F.j = -k := by dsimp [k]; linarith
  refine ⟨k,fun n hn => ?_⟩
  have Ni := F.expand n hn
  have ijt : F.i ⬝ᵥ F.j=0 := dot_cross_self _ _
  have jit : F.j ⬝ᵥ F.i=0 := (dotProduct_comm _ _).trans ijt
  have e (v : V3) : v ⬝ᵥ (hess P n *ᵥ P.axis) = v ⬝ᵥ ((-k) • (P.axis ⨯₃ n)) := by
    rw [hess_pair,polar_swap P v P.axis]
    change n ⬝ᵥ B v = _
    let x := F.i ⬝ᵥ n; let y := F.j ⬝ᵥ n
    have nv : F.dir x y = n := Ni.symm
    let a := F.i ⬝ᵥ v; let b := F.j ⬝ᵥ v; let c := P.axis ⬝ᵥ v
    have vv : a • F.i+b • F.j+c • P.axis=v := (plane_components _ _ _ (M2.axis_unit P) F.unit F.horizontal).symm
    calc
      n ⬝ᵥ B v = F.dir x y ⬝ᵥ B (a • F.i+b • F.j+c • P.axis) := by rw [vv,nv]
      _ = (a • F.i+b • F.j+c • P.axis) ⬝ᵥ ((-k) • (P.axis ⨯₃ F.dir x y)) := by
        rw [F.turn_dir]
        simp only [Plane.dir,map_add,map_smul,aa,smul_zero,add_zero,add_dotProduct,dotProduct_add,
          smul_dotProduct,dotProduct_smul,smul_eq_mul,ii,jj,xy,ijt,jit,F.unit,F.j_unit,
          dotProduct_comm P.axis F.i,F.horizontal,dotProduct_comm P.axis F.j,jh]
        dsimp only [k]; ring
      _ = _ := by rw [vv,nv]
  funext i; simpa using e (Pi.single i 1)

/-- An axis spin with freely prescribed slope gives an analytic body arc and the exact signed center thrust. -/
theorem axis_slope_arc (P : Plant) (F : Plane P) {k : ℝ} (hk : k ≠ 0) (hz : M4.Q P P.axis=0)
    (mixed : ∀ n : V3, n ⬝ᵥ P.axis=0 → hess P n *ᵥ P.axis=(-k) • (P.axis ⨯₃ n)) (μ : ℝ) :
    Nonempty (BodyArc P μ) := by
  let c := -μ/k
  let z (t : ℝ) := c*t
  let θ (t : ℝ) := -c*t^2/2
  let n (t : ℝ) := F.circle (θ t)
  have nder (t : ℝ) : HasDerivAt n ((-z t) • (P.axis ⨯₃ n t)) t := by
    have th : HasDerivAt θ (-z t) t := by
      convert ((((hasDerivAt_id t).pow 2).const_mul (-c)).div_const 2) using 1 <;> simp [θ,z]; ring
    exact (F.circle_deriv (θ t)).scomp t th
  have wder (t : ℝ) : HasDerivAt (fun s => z s • P.axis) (c • P.axis) t := by
    simpa [z] using ((hasDerivAt_id t).const_mul c).smul_const P.axis
  refine ⟨⟨n,fun _ => 0,fun t => z t • P.axis,fun _ => μ,?_,(F.circle_spec _).1,rfl,?_⟩⟩
  · apply Filter.Eventually.of_forall; intro t
    exact ⟨(F.circle_analytic _).comp (by dsimp [θ]; fun_prop),analyticAt_const,
      by dsimp [z]; fun_prop,analyticAt_const⟩
  · apply Filter.Eventually.of_forall; intro t
    let T := P.axis ⨯₃ n t
    have nh : n t ⬝ᵥ P.axis=0 := (F.circle_spec _).2
    have th : T ⬝ᵥ P.axis=0 := by rw [dotProduct_comm]; exact dot_self_cross _ _
    have Et : P.axis ⨯₃ T = -(n t) := by
      change P.axis ⨯₃ (P.axis ⨯₃ n t) = _
      rw [cross_cross_eq_smul_sub_smul',dotProduct_comm P.axis (n t),nh,M2.axis_unit]; simp
    have tA : T ⨯₃ P.axis=n t := by rw [←cross_anticomm,Et,neg_neg]
    have dN : 0-(z t • P.axis) ⨯₃ n t=(-z t) • T := by simp [T,map_smul,LinearMap.smul_apply]
    refine ⟨dN ▸ nder t,by simpa using hasDerivAt_const t (0:V3),nh,?_⟩
    have mn := mixed (n t) nh; change _=(-k) • T at mn
    have mt := mixed T th; rw [Et] at mt
    rw [(wder t).deriv,EL,dN]
    simp only [momentum,Q_smul,hz,smul_zero,map_zero,LinearMap.zero_apply,mulVec_zero,sub_zero,
      map_smul,LinearMap.smul_apply,mulVec_smul,hess_smul,smul_mulVec,add_zero,zero_add,mn,mt,tA,smul_smul,smul_neg]
    dsimp only [T] at *
    funext i; simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,Pi.neg_apply,Pi.zero_apply,smul_eq_mul]
    dsimp only [c]; field_simp; ring

end RigidBodyFlatness.M5.Degenerate
