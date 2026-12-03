/- The regular bordered Hessian computes the initial multiplier and forces S2's three identities if it cannot be tuned. -/
module
public import RigidBodyFlatness.M5Bordered
import Mathlib.Tactic

@[expose] public section
noncomputable section
open Matrix
open scoped Matrix.Norms.Elementwise
namespace RigidBodyFlatness.M5

/-- The trace-adjusted matrix in the affine-adjoint part of the Euler residual. -/
def L (P : Plant) (v : V3) : V3 := Mc P *ᵥ v + (Mc P)ᵀ *ᵥ v - (Mc P).trace • v

/-- At a nonsingular tangent Hessian the original constrained angular acceleration and the normal multiplier can both be solved. -/
theorem bordered_solve (P : Plant) {n : V3} (hn : n ⬝ᵥ n=1) (h : n ⬝ᵥ P.axis=0)
    (hd : detK P n≠0) (y : V3) (s : ℝ) : ∃ (v : V3) (m : ℝ), hess P n *ᵥ v-m • (P.axis ⨯₃ n)=y ∧ (P.axis ⨯₃ n) ⬝ᵥ v=s := by
  let t := P.axis ⨯₃ n
  let B : V3 × ℝ →ₗ[ℝ] V3 × ℝ := {
    toFun := fun z => (hess P n *ᵥ z.1-z.2 • t,t ⬝ᵥ z.1)
    map_add' := fun z z' => by
      apply Prod.ext <;> simp [mulVec_add,add_smul,dotProduct_add];abel
    map_smul' := fun r z => by
      apply Prod.ext <;> simp [mulVec_smul,dotProduct_smul,smul_sub,smul_smul] }
  have inj : Function.Injective B := LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr fun x hx => by
    obtain ⟨v,m⟩ := x
    obtain ⟨v0,m0⟩ := bordered_kernel P hn h hd (congrArg Prod.fst hx) (congrArg Prod.snd hx)
    exact Prod.ext v0 m0)
  obtain ⟨⟨v,m⟩,hm⟩ := LinearMap.injective_iff_surjective.mp inj (y,s)
  exact ⟨v,m,congrArg Prod.fst hm,congrArg Prod.snd hm⟩

/-- The trace identity for an arbitrary transverse real matrix, before the constraint is used. -/
theorem matrix_cross_identity (M : Mat3) (w v : V3) :
    -((M *ᵥ w) ⨯₃ v)-((Mᵀ *ᵥ v) ⨯₃ w)-Mᵀ *ᵥ (w ⨯₃ v) = w ⨯₃ (M *ᵥ v+Mᵀ *ᵥ v-M.trace • v) := by
  funext i
  fin_cases i <;> simp [mulVec,dotProduct,Fin.sum_univ_three,Matrix.trace,Matrix.diag,cross_apply,vecHead,vecTail] <;> ring

/-- Increment of the physical constrained residual when the affine slope is changed horizontally. -/
theorem EL_shift (P : Plant) (n r w v : V3) (s : ℝ) :
    EL P n (r+s • v) w 0 = EL P n r w 0 + s • (w ⨯₃ L P v-hess P v *ᵥ w) := by
  have expr : r+s • v-w ⨯₃ n=(r-w ⨯₃ n)+s • v := by abel
  rw [EL,EL,expr,hess_add,hess_smul,L,←matrix_cross_identity]
  simp only [momentum,mulVec_zero,add_zero,mulVec_add,mulVec_smul,add_mulVec,smul_mulVec,
    map_add,LinearMap.add_apply,map_smul,LinearMap.smul_apply,map_sub,LinearMap.sub_apply,
    smul_sub,smul_neg,mulVec_smul];abel

/-- Required normal acceleration is the real second derivative of the affine-axis constraint. -/
def normalAccel (P : Plant) (n r w : V3) : ℝ := P.axis ⬝ᵥ (w ⨯₃ r + w ⨯₃ (r-w ⨯₃ n))

/-- Constraint and physical Euler equations hold iff the projected scalar equation of the bordered system holds. -/
theorem initial_of_projection (P : Plant) {n ν : V3} {χ μ : ℝ} (hn : n ⬝ᵥ n=1)
    (ha : n ⬝ᵥ P.axis=0) (hd : detK P n≠0) (ht : ν ⬝ᵥ (P.axis ⨯₃ n)=1)
    (hν : hess P n *ᵥ ν=χ • (P.axis ⨯₃ n)) (r w : V3) (hc : P.axis ⬝ᵥ (r-w ⨯₃ n)=0)
    (he : χ*normalAccel P n r w-ν ⬝ᵥ EL P n r w 0=μ) : RegularInitial P μ := by
  obtain ⟨d,m,eq,ed⟩ := bordered_solve P hn ha hd (EL P n r w 0) (normalAccel P n r w)
  have pi := congrArg (ν ⬝ᵥ ·) eq
  rw [dotProduct_sub,dotProduct_smul,ht,smul_eq_mul,mul_one,hess_pair,polar_swap P ν d,←hess_pair,
    hν,dotProduct_smul,dotProduct_comm d,ed,smul_eq_mul] at pi
  have em : m=μ := by linarith
  refine ⟨n,r,w,d,hn,ha,hc,?_,?_,hd⟩
  · have z : P.axis ⬝ᵥ (d ⨯₃ n) = -((P.axis ⨯₃ n) ⬝ᵥ d) := by
      rw [triple_product_permutation,←cross_anticomm n P.axis,neg_dotProduct,neg_neg,dotProduct_comm]
    simp only [dotProduct_sub,dotProduct_neg,z,ed,normalAccel,dotProduct_add]
    ring
  · have split : EL P n r w d=EL P n r w 0-hess P n *ᵥ d := by simp only [EL,mulVec_zero,add_zero];abel
    rw [split,←eq,em];abel

/-- Failure to hit a prescribed multiplier forces (S2) at each nonsingular horizontal direction, for the actual Hessian. -/
theorem multiplier_alternative (P : Plant) (μ : ℝ) {n : V3} (hn : n ⬝ᵥ n=1)
    (ha : n ⬝ᵥ P.axis=0) (hd : detK P n≠0) (hf : ¬RegularInitial P μ) :
    ∃ ν : V3, ν ⬝ᵥ (P.axis ⨯₃ n)=1 ∧ hess P n *ᵥ ν=0 ∧ ν ⨯₃ L P n=0 ∧
      hess P (P.axis ⨯₃ n) *ᵥ ν = L P (P.axis ⨯₃ n) ⨯₃ ν := by
  let t := P.axis ⨯₃ n
  obtain ⟨ν,χ,νχ,un⟩ := bordered_solve P hn ha hd 0 1
  have hν := sub_eq_zero.mp νχ
  have ht : ν ⬝ᵥ t = 1 := (dotProduct_comm _ _).trans un
  have eqH (v : V3) (hv : P.axis ⬝ᵥ v=0) : hess P v *ᵥ ν = L P v ⨯₃ ν - (2*χ) • (v ⨯₃ P.axis) := by
    have read (w : V3) : w ⬝ᵥ (hess P v *ᵥ ν)=w ⬝ᵥ (L P v ⨯₃ ν-(2*χ) • (v ⨯₃ P.axis)) := by
      let r := w ⨯₃ n
      let b := χ*normalAccel P n r w - ν ⬝ᵥ EL P n r w 0
      let k := 2*χ*(P.axis ⬝ᵥ (w ⨯₃ v))-ν ⬝ᵥ (w ⨯₃ L P v-hess P v *ᵥ w)
      have hk : k=0 := by
        by_contra nz
        let s := (μ-b)/k
        have step : normalAccel P n (r+s • v) w = normalAccel P n r w+2*s*(P.axis ⬝ᵥ (w ⨯₃ v)) := by
          simp [normalAccel,r,map_add,map_smul,dotProduct_add,dotProduct_smul];ring
        apply hf (initial_of_projection P hn ha hd ht hν (r+s • v) w ?_ ?_)
        · simp [r,add_sub_cancel_left,dotProduct_smul,hv]
        · rw [step,EL_shift,dotProduct_add,dotProduct_smul,smul_eq_mul]
          calc
            _ = b+s*k := by dsimp only [b,k];ring
            _ = μ := by dsimp only [s];field_simp [nz];ring
      dsimp only [k] at hk
      rw [dotProduct_sub,triple_product_permutation ν w,triple_product_permutation P.axis w,hess_pair,polar_swap P ν w,←hess_pair] at hk
      rw [dotProduct_sub,dotProduct_smul,smul_eq_mul]
      linarith
    funext i
    simpa using read (Pi.single i 1)
  have en := eqH n ((dotProduct_comm _ _).trans ha)
  rw [hν,←cross_anticomm P.axis n,smul_neg,sub_neg_eq_add] at en
  have χ0 : χ=0 := by
    have eq := congrArg (ν ⬝ᵥ ·) en
    rw [dotProduct_smul,dotProduct_add,dot_cross_self,dotProduct_smul,ht] at eq
    simpa [smul_eq_mul] using (show χ=0 by change χ*1=0+(2*χ)*1 at eq;linarith)
  have nt : ν ⨯₃ L P n=0 := by
    rw [χ0,zero_smul,mul_zero,zero_smul,add_zero] at en
    rw [←cross_anticomm,en.symm,neg_zero]
  exact ⟨ν,ht,by simpa [χ0] using hν,nt,by simpa [χ0] using eqH t (dot_self_cross _ _)⟩

end RigidBodyFlatness.M5
