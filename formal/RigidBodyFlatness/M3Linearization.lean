/- Differentiate the original plant and identify the body-coordinate twelve-state variational system. -/
module
public import RigidBodyFlatness.Statements
public import RigidBodyFlatness.M2Kinematics
public import RigidBodyFlatness.Prolongation
import RigidBodyFlatness.M3NecessaryCalc
import Mathlib.Tactic

@[expose] public section
noncomputable section
open Matrix
open scoped Matrix.Norms.Elementwise
namespace RigidBodyFlatness.M3

/-- Embed body perturbation ξ by δR=R hat ξ and retain all other raw state variations. -/
def tangentState (x : State) (v : Variation) : State :=
  (v.1,(x.2.1 * hat v.2.1,v.2.2))

/-- The moving body-coordinate frame contributes DR hat ξ to the raw attitude variation rate. -/
def tangentRate (P : Plant) (x : State) (u : Four) (v vd : Variation) : State :=
  (vd.1,((P.rhs x u).2.1 * hat v.2.1 + x.2.1 * hat vd.2.1, vd.2.2))

/-- The finite-dimensional fixed matrix acts as a genuine continuous linear map. -/
private theorem deriv_const_mulVec {n m : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {f : ℝ → Fin n → ℝ} {df : Fin n → ℝ} {t : ℝ} (h : HasDerivAt f df t) :
    HasDerivAt (fun s => A *ᵥ f s) (A *ᵥ df) t :=
  A.mulVecLin.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t h

/-- The ordinary product rule for a moving matrix acting on a moving vector. -/
theorem deriv_mulVec {f : ℝ → Mat3} {g : ℝ → V3} {a : Mat3} {b : V3} {t : ℝ}
    (hf : HasDerivAt f a t) (hg : HasDerivAt g b t) :
    HasDerivAt (fun s => f s *ᵥ g s) (a *ᵥ g t + f t *ᵥ b) t := by
  apply hasDerivAt_pi.mpr
  intro i
  change HasDerivAt (fun s => ∑ k, f s i k * g s k) _ t
  convert HasDerivAt.fun_sum (u:=Finset.univ) (fun k _ =>
    (hasDerivAt_pi.mp (hasDerivAt_pi.mp hf i) k).mul (hasDerivAt_pi.mp hg k)) using 1
  simp [mulVec, dotProduct, Finset.sum_add_distrib]

/-- Cross product differentiates in each factor with its usual sign. -/
theorem deriv_cross {f g : ℝ → V3} {a b : V3} {t : ℝ}
    (hf : HasDerivAt f a t) (hg : HasDerivAt g b t) :
    HasDerivAt (fun s => f s ⨯₃ g s) (a ⨯₃ g t + f t ⨯₃ b) t := by
  apply hasDerivAt_pi.mpr
  intro i
  have d (i j k l : Fin 3) := ((hasDerivAt_pi.mp hf i).mul (hasDerivAt_pi.mp hg j)).sub
    ((hasDerivAt_pi.mp hf k).mul (hasDerivAt_pi.mp hg l))
  fin_cases i
  · convert d 1 2 2 1 using 1 <;> first | rfl | (simp [cross_apply]; ring)
  · convert d 2 0 0 2 using 1 <;> first | rfl | (simp [cross_apply]; ring)
  · convert d 0 1 1 0 using 1 <;> first | rfl | (simp [cross_apply]; ring)

/-- Hat is a fixed linear function of its three body angular coordinates. -/
private theorem deriv_hat {f : ℝ → V3} {a : V3} {t : ℝ} (hf : HasDerivAt f a t) :
    HasDerivAt (fun s => hat (f s)) (hat a) t := by
  apply hasDerivAt_pi.mpr
  intro i
  apply hasDerivAt_pi.mpr
  intro j
  fin_cases i <;> fin_cases j <;> first
    | exact hasDerivAt_const _ 0
    | exact (hasDerivAt_pi.mp hf _).neg
    | exact hasDerivAt_pi.mp hf _

/-- The body frame commutator is the cross product in the original orientation. -/
private theorem body_comm (w ξ : V3) : hat w * hat ξ - hat ξ * hat w = hat (w ⨯₃ ξ) := by
  ext i l
  fin_cases i <;> fin_cases l <;> simp [hat,cross_apply] <;> ring

/-- Addition and subtraction agree before and after hat. -/
private theorem hat_sub (v w : V3) : hat (v-w) = hat v - hat w := by
  ext i k; fin_cases i <;> fin_cases k <;> simp [hat] <;> abel

/-- Hat acts on a vector by its physical cross product. -/
theorem hat_action (v w : V3) : hat v *ᵥ w = v ⨯₃ w := by
  ext i; fin_cases i <;> simp [hat,mulVec,dotProduct,Fin.sum_univ_three,cross_apply] <;> ring

/-- Differentiating an arbitrary raw state/input perturbation whose attitude tangent is R hat ξ
recovers the drift and input variation and the moving-frame correction. -/
theorem variational_rhs_hasDeriv (P : Plant) {x : ℝ → State} {u : ℝ → Four} {t : ℝ}
    (v : Variation) (du : Four) (hx : HasDerivAt x (tangentState (x t) v) t)
    (hu : HasDerivAt u du t) :
    HasDerivAt (fun s => P.rhs (x s) (u s))
      (tangentRate P (x t) (u t) v (P.varDrift (x t) (u t) v + P.varInput (x t) du)) t := by
  have pos : HasDerivAt (fun s => (x s).1.2) v.1.2 t := hx.fst.snd
  have hr : HasDerivAt (fun s => (x s).2.1) ((x t).2.1 * hat v.2.1) t := hx.snd.fst
  have hw : HasDerivAt (fun s => (x s).2.2) v.2.2 t := hx.snd.snd
  have force := deriv_mulVec hr (deriv_const_mulVec P.force hu)
  have accel := (force.const_smul P.mass⁻¹).const_add P.gravity
  have rot := M2.derivAt_matMul hr (deriv_hat hw)
  have gyro := deriv_cross hw (deriv_const_mulVec P.inertia hw)
  have ang := deriv_const_mulVec P.inertia⁻¹ ((deriv_const_mulVec P.moment hu).sub gyro)
  let q : State := ((v.1.2,P.mass⁻¹ • (((x t).2.1 * hat v.2.1) *ᵥ (P.force *ᵥ u t) +
      (x t).2.1 *ᵥ (P.force *ᵥ du))),
    (((x t).2.1 * hat v.2.1) * hat (x t).2.2 + (x t).2.1 * hat v.2.2,
      P.inertia⁻¹ *ᵥ (P.moment *ᵥ du -
        (v.2.2 ⨯₃ (P.inertia *ᵥ (x t).2.2) + (x t).2.2 ⨯₃ (P.inertia *ᵥ v.2.2)))))
  have trueRate : HasDerivAt (fun s => P.rhs (x s) (u s)) q t :=
    (pos.prodMk accel).prodMk (rot.prodMk ang)
  suffices he : tangentRate P (x t) (u t) v (P.varDrift (x t) (u t) v + P.varInput (x t) du) = q by
    rw [he]; exact trueRate
  apply Prod.ext
  · apply Prod.ext
    · exact add_zero _
    · change P.mass⁻¹ • ((x t).2.1 *ᵥ (v.2.1 ⨯₃ (P.force *ᵥ u t))) +
        P.mass⁻¹ • ((x t).2.1 *ᵥ (P.force *ᵥ du)) =
        P.mass⁻¹ • (((x t).2.1 * hat v.2.1) *ᵥ (P.force *ᵥ u t) + (x t).2.1 *ᵥ (P.force *ᵥ du))
      rw [smul_add,← mulVec_mulVec,hat_action]
  · apply Prod.ext
    · change ((x t).2.1 * hat (x t).2.2) * hat v.2.1 +
        (x t).2.1 * hat (v.2.2 - (x t).2.2 ⨯₃ v.2.1 + 0) =
        ((x t).2.1 * hat v.2.1) * hat (x t).2.2 + (x t).2.1 * hat v.2.2
      rw [add_zero,hat_sub,← body_comm]; noncomm_ring
    · change P.inertia⁻¹ *ᵥ (-(v.2.2 ⨯₃ (P.inertia *ᵥ (x t).2.2)) - (x t).2.2 ⨯₃ (P.inertia *ᵥ v.2.2)) +
        P.inertia⁻¹ *ᵥ (P.moment *ᵥ du) = P.inertia⁻¹ *ᵥ
        (P.moment *ᵥ du - (v.2.2 ⨯₃ (P.inertia *ᵥ (x t).2.2) + (x t).2.2 ⨯₃ (P.inertia *ᵥ v.2.2)))
      rw [← mulVec_add]
      congr 1
      abel

/-- The fixed drift and four original input directions are the true Jacobian of the unmodified
Newton--Euler field expressed in body coordinates, with no assumption on the coupling. -/
theorem variational_rhs_fderiv (P : Plant) (x : State) (u : Four) (v : Variation) (du : Four) :
    fderiv ℝ (fun z : State × Four => P.rhs z.1 z.2) (x,u) (tangentState x v,du) =
      tangentRate P x u v (P.varDrift x u v + P.varInput x du) := by
  let xc := fun t : ℝ => x + t • tangentState x v
  let uc := fun t : ℝ => u + t • du
  have xe : xc 0 = x := by simp [xc]
  have ue : uc 0 = u := by simp [uc]
  have hx : HasDerivAt xc (tangentState x v) 0 := Necessary.affine_deriv _ _
  have hu : HasDerivAt uc du 0 := Necessary.affine_deriv _ _
  have he : (x,u) = (xc 0,uc 0) := Prod.ext xe.symm ue.symm
  have hf : HasFDerivAt (fun z : State × Four => P.rhs z.1 z.2)
      (fderiv ℝ (fun z : State × Four => P.rhs z.1 z.2) (x,u)) (x,u) :=
    (P.contDiff_rhs.contDiffAt.differentiableAt (by simp)).hasFDerivAt
  have h := hf.comp_hasDerivAt_of_eq 0 (hx.prodMk hu) he
  have h' := variational_rhs_hasDeriv P (x:=xc) v du (by simpa only [xe] using hx) hu
  rw [xe,ue] at h'
  exact h.unique h'

end RigidBodyFlatness.M3
