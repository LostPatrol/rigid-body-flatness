/- Regular initial data for both residual planar multiplier formulas in round9 §5.2 and S2. -/
module
public import RigidBodyFlatness.M5Hessian
public import RigidBodyFlatness.M5NondegMoments
import Mathlib.Tactic

@[expose] public section
noncomputable section
open Matrix
open scoped Matrix.Norms.Elementwise
namespace RigidBodyFlatness.M5

/-- Axis projection occurring in the isotropic horizontal block. -/
def projection (a : V3) : Mat3 := 1-vecMulVec a a

/-- An isotropic transverse block with a possible signed skew component, written in original axes. -/
def isotropic (a : V3) (α β : ℝ) : Mat3 := α • projection a + β • hat a

namespace Residual
variable {P : Plant} (F : M4.PlanarFrame P)

/-- The actual Q in the mass-adapted frame for a scalar plus skew horizontal block. -/
def q (α β : ℝ) (w : V3) : V3 :=
  let f := F.δ*w 0*w 2+F.ε*((w 0)^2-(w 2)^2)
  ![β*f,-α*f,-β*((w 0)^2+(w 1)^2)]

/-- The complete Hessian of n·Q in this same frame, including directions off the constraint. -/
def H (α β : ℝ) (n : V3) : Mat3 :=
  let b := β*n 0-α*n 1
  !![2*F.ε*b-2*β*n 2,0,F.δ*b;0,-2*β*n 2,0;F.δ*b,0,-2*F.ε*b]

/-- Original physical coordinates and the explicit mass-frame quadratic commute. -/
theorem q_physical {α β : ℝ} (h : Mc P=isotropic P.axis α β) (w : V3) :
    M4.Q P (F.E *ᵥ w) = F.E *ᵥ q F α β w := by
  let m := fun x : V3 => α • (x-(x 2) • M4.e3)+β • (M4.e3 ⨯₃ x)
  have mc (x : V3) : Mc P *ᵥ (F.E *ᵥ x) = F.E *ᵥ m x := by
    rw [h,isotropic,add_mulVec,smul_mulVec,smul_mulVec,projection,sub_mulVec,one_mulVec,
      vecMulVec_mulVec,M4.hat_action,←F.axis,M2.rotation_dot F.proper,←M4.rotation_cross F.proper]
    simp [m,M4.e3,mulVec_add,mulVec_smul,mulVec_sub,op_smul_eq_smul]
  have eu := F.euler_coordinates (F.E *ᵥ w)
  rw [mulVec_mulVec _ F.Eᵀ F.E,F.proper.1,one_mulVec] at eu
  have eg : P.inertia⁻¹ *ᵥ ((F.E *ᵥ w) ⨯₃ (P.inertia *ᵥ (F.E *ᵥ w))) = F.E *ᵥ F.eulerCoordinates w := by
    have eq := congrArg (F.E *ᵥ ·) eu
    rwa [mulVec_mulVec,show F.E*F.Eᵀ=1 from (M2.rotation_transpose F.proper).1,one_mulVec] at eq
  change Mc P *ᵥ _ - (F.E *ᵥ w) ⨯₃ (Mc P *ᵥ (F.E *ᵥ w)) = _
  rw [eg,mc,mc,←M4.rotation_cross F.proper,←mulVec_sub]
  apply congrArg (F.E *ᵥ ·)
  funext i
  fin_cases i <;> simp [m,q,M4.PlanarFrame.eulerCoordinates,M4.PlanarFrame.δ,M4.PlanarFrame.ε,M4.e3,
    cross_apply,vecHead,vecTail,Pi.smul_apply] <;> field_simp [F.sum_pos.ne'] <;> ring

/-- This Hessian belongs to the original polarized Q, including the actual angular acceleration coefficient. -/
theorem h_physical {α β : ℝ} (h : Mc P=isotropic P.axis α β) (n w : V3) :
    hess P (F.E *ᵥ n) *ᵥ (F.E *ᵥ w) = F.E *ᵥ (H F α β n *ᵥ w) := by
  have pol (u : V3) : polar P (F.E *ᵥ u) (F.E *ᵥ w) =
      F.E *ᵥ (q F α β (u+w)-q F α β u-q F α β w) := by
    rw [polar,←mulVec_add,q_physical F h,q_physical F h,q_physical F h,mulVec_sub,mulVec_sub]
  have bil (u : V3) : u ⬝ᵥ (H F α β n *ᵥ w) = n ⬝ᵥ (q F α β (u+w)-q F α β u-q F α β w) := by
    simp [H,q,mulVec,dotProduct,Fin.sum_univ_three];ring
  have read (u : V3) : (F.E *ᵥ u) ⬝ᵥ (hess P (F.E *ᵥ n) *ᵥ (F.E *ᵥ w)) =
      (F.E *ᵥ u) ⬝ᵥ (F.E *ᵥ (H F α β n *ᵥ w)) := by
    rw [hess_pair,pol,M2.rotation_dot F.proper,M2.rotation_dot F.proper,bil]
  funext i
  have e := read (F.Eᵀ *ᵥ (Pi.single i 1))
  rw [mulVec_mulVec,show F.E*F.Eᵀ=1 from (M2.rotation_transpose F.proper).1,one_mulVec] at e
  simpa using e

/-- The constrained two-by-two determinant for a horizontal adjoint, with no angular velocity restriction. -/
theorem det_at {α β : ℝ} (h : Mc P=isotropic P.axis α β) (c s : ℝ) :
    detK P (F.E *ᵥ ![c,s,0]) = -c^2*(β*c-α*s)^2*(F.δ^2+4*F.ε^2) := by
  rw [detK,←F.axis,h_physical F h,h_physical F h,M2.rotation_dot F.proper,M2.rotation_dot F.proper,
    M2.rotation_dot F.proper]
  simp [H,M4.e3,mulVec,dotProduct,Fin.sum_univ_three];ring

/-- The constant-inertial-adjoint residual, with its acceleration term separated. -/
def drive (α β μ : ℝ) (n w : V3) : V3 :=
  q F α β w ⨯₃ n + ((H F α β n *ᵥ w) ⨯₃ w) + H F α β (w ⨯₃ n) *ᵥ w + μ • (M4.e3 ⨯₃ n)

/-- The residual and multiplier calculation is covariant under the actual mass frame. -/
theorem drive_eq {α β : ℝ} (h : Mc P=isotropic P.axis α β) (μ : ℝ) (n w d : V3) :
    EL P (F.E *ᵥ n) 0 (F.E *ᵥ w) (F.E *ᵥ d)+μ • (P.axis ⨯₃ (F.E *ᵥ n)) =
    F.E *ᵥ (drive F α β μ n w-H F α β n *ᵥ d) := by
  have negH (n : V3) : hess P (-n) = -hess P n := (hessMap P).map_neg n
  rw [EL,momentum,mulVec_zero,sub_zero,map_zero,sub_zero,map_zero,mulVec_zero,add_zero,zero_sub,
    negH,neg_mulVec,←M4.rotation_cross F.proper,←F.axis,←M4.rotation_cross F.proper,
    q_physical F h,h_physical F h,h_physical F h,h_physical F h,
    ←M4.rotation_cross F.proper,←M4.rotation_cross F.proper]
  simp only [drive,mulVec_sub,mulVec_add,mulVec_smul];abel

/-- Solving the two free acceleration components and the constraint leaves exactly the displayed multiplier. -/
theorem spin_initial {α β : ℝ} (h : Mc P=isotropic P.axis α β) (μ c s u v : ℝ)
    (hu : c^2+s^2=1) (hc : c≠0) (hb : β*c-α*s≠0) (hs : u*s=0)
    (hm : μ*c=β*u^2*c+(β*c-α*s)*(-F.δ*u^2+4*F.ε*u*v+F.δ*v^2)) : RegularInitial P μ := by
  let n : V3 := ![c,s,0]
  let w : V3 := ![u,0,v]
  let b := β*c-α*s
  let a := 2*F.ε
  let k := a^2+F.δ^2
  have hd := F.δ_pos
  have hk : k ≠ 0 := by dsimp [k]; positivity
  have bne : b ≠ 0 := hb
  let g := drive F α β μ n w
  let x := (a*g 0+F.δ*g 2)/(b*k)
  let z := (F.δ*g 0-a*g 2)/(b*k)
  let y := (s*x-u*v*c)/c
  let d : V3 := ![x,y,z]
  have gy : g 1 = 0 := by
    simp [g,drive,n,w,q,H,M4.e3,cross_apply,vecHead,vecTail]
    linear_combination hm
  have sx : a*b*x+F.δ*b*z=g 0 := by
    dsimp only [x,z];field_simp [bne,hk];dsimp only [k];ring
  have sz : F.δ*b*x-a*b*z=g 2 := by
    dsimp only [x,z];field_simp [bne,hk];dsimp only [k];ring
  have solve : H F α β n *ᵥ d = g := by
    funext i
    fin_cases i
    · change (H F α β n *ᵥ d) 0=g 0
      simpa [H,n,d,a,b,mulVec,dotProduct,Fin.sum_univ_three] using sx
    · simpa [H,n,d,mulVec,dotProduct,Fin.sum_univ_three] using gy.symm
    · change (H F α β n *ᵥ d) 2=g 2
      simpa [H,n,d,a,b,mulVec,dotProduct,Fin.sum_univ_three,sub_eq_add_neg] using sz
  refine ⟨F.E *ᵥ n,0,F.E *ᵥ w,F.E *ᵥ d,?_,?_,?_,?_,?_,?_⟩
  · rw [M2.rotation_dot F.proper]; simpa [n,dotProduct,Fin.sum_univ_three,pow_two] using hu
  · rw [←F.axis,M2.rotation_dot F.proper];simp [n,M4.e3]
  · rw [zero_sub,←M4.rotation_cross F.proper,←F.axis,dotProduct_neg,M2.rotation_dot F.proper]
    simp [n,w,M4.e3,cross_apply,hs]
  · have cs : -s*x+c*y+u*v*c=0 := by dsimp [y];field_simp [hc];ring
    simp only [map_zero,neg_zero,zero_sub,map_neg,←M4.rotation_cross F.proper,
      dotProduct_sub,dotProduct_neg,←F.axis,M2.rotation_dot F.proper]
    simp [n,w,d,M4.e3,cross_apply]
    linear_combination cs
  · rw [drive_eq F h,solve,show drive F α β μ n w=g from rfl,sub_self,mulVec_zero]
  · rw [show n=![c,s,0] from rfl,det_at F h]
    exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ hc)) (pow_ne_zero _ hb))
      (by positivity : F.δ^2+4*F.ε^2 ≠ 0)

include F
/-- A nonzero scalar block permits the prescribed multiplier through the azimuth of a pure spin. -/
theorem scalar_initial {α β μ : ℝ} (h : Mc P=isotropic P.axis α β) (ha : α≠0) (hm : 0<μ) : RegularInitial P μ := by
  let t := (β-1)/α
  let N := Real.sqrt (1+t^2)
  let c := N⁻¹
  let s := t*c
  let v := Real.sqrt (μ/F.δ)
  have hn : 0<N := by dsimp [N]; positivity
  have n2 : N^2 = 1+t^2 := Real.sq_sqrt (by positivity)
  have unit : c^2+s^2=1 := by dsimp only [c,s]; field_simp [hn.ne']; linarith only [n2]
  have hc : c≠0 := inv_ne_zero hn.ne'
  have eb : β*c-α*s=c := by dsimp only [s,t];field_simp [ha];ring
  have v2 : v^2 = μ/F.δ := Real.sq_sqrt (div_nonneg hm.le F.δ_pos.le)
  apply spin_initial F h μ c s 0 v unit hc (by rwa [eb]) (zero_mul _)
  rw [eb,v2];field_simp [F.δ_pos.ne'];ring

/-- With a purely skew horizontal block, rescaling the selected angular direction realizes the exact thrust. -/
theorem skew_initial {β μ : ℝ} (h : Mc P=isotropic P.axis 0 β) (hb : β≠0) (hm : 0<μ)
    (hf : ¬Geometric P μ) (hr : P.massMoment.rank=2) (ha : P.axis∈Set.range P.massMoment.mulVec) :
    RegularInitial P μ := by
  have hMc : P.mass⁻¹ • (P.coupling*P.inertia)=β • hat P.axis := by simpa [Mc,isotropic] using h
  let poly := fun x z : ℝ => (1-F.δ)*x^2+4*F.ε*x*z+F.δ*z^2
  have chooseDir : ∃ x z, 0<β*poly x z := by
    rcases planar_failure F β μ hr ha hMc hb hm hf with hpos|⟨x,z,hneg⟩
    · exact ⟨0,1,by simpa [poly] using mul_pos hpos F.δ_pos⟩
    · by_cases bp : 0<β
      · exact ⟨0,1,by simpa [poly] using mul_pos bp F.δ_pos⟩
      · exact ⟨x,z,mul_pos_of_neg_of_neg (lt_of_le_of_ne (le_of_not_gt bp) hb) hneg⟩
  obtain ⟨x,z,hp⟩ := chooseDir
  let L := Real.sqrt (μ/(β*poly x z))
  have ls : L^2 = μ/(β*poly x z) := Real.sq_sqrt (div_pos hm hp).le
  have val : L^2*(β*poly x z)=μ := by rw [ls,div_mul_cancel₀ _ hp.ne']
  apply spin_initial F h μ 1 0 (L*x) (L*z) (by norm_num) one_ne_zero (by simpa using hb) (mul_zero _)
  dsimp only [poly] at val
  linear_combination -val

end Residual
end RigidBodyFlatness.M5
