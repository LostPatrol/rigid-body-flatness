/- The rotation-invariant quadratic coefficient norm bound and harmonicity in round9 §5.2. -/
module
public import RigidBodyFlatness.M5NondegInertia
import Mathlib.Tactic

@[expose] public section
noncomputable section
open Matrix
open scoped Matrix.Norms.Elementwise
namespace RigidBodyFlatness.M5

/-- Squared coefficient Frobenius norm of one real scalar quadratic. -/
def froSq (S : Mat3) : ℝ := (Sᵀ * S).trace

/-- A proper orthogonal congruence preserves both trace and the Frobenius norm. -/
theorem congr_invariants (R S : Mat3) (h : ProperRotation R) :
    (Rᵀ*S*R).trace = S.trace ∧ froSq (Rᵀ*S*R) = froSq S := by
  have ri : R*Rᵀ = 1 := (M2.rotation_transpose h).1
  have tr (T : Mat3) : (Rᵀ*T*R).trace = T.trace := by
    rw [trace_mul_comm,←Matrix.mul_assoc,ri,one_mul]
  refine ⟨tr _,?_⟩
  unfold froSq
  rw [transpose_mul,transpose_mul,transpose_transpose]
  have e : Rᵀ*(Sᵀ*R)*(Rᵀ*S*R) = Rᵀ*(Sᵀ*S)*R := by
    calc
      _ = Rᵀ*(Sᵀ*((R*Rᵀ)*S))*R := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [ri,one_mul]
  rw [e,tr]

/-- Symmetric coefficient matrices are determined by evaluation of their quadratic at real vectors. -/
theorem quadratic_ext {A B : Mat3} (ha : Aᵀ=A) (hb : Bᵀ=B)
    (h : ∀ x : V3, x ⬝ᵥ (A *ᵥ x) = x ⬝ᵥ (B *ᵥ x)) : A=B := by
  have bil (x y : V3) : x ⬝ᵥ (A *ᵥ y) = x ⬝ᵥ (B *ᵥ y) := by
    have sym (M : Mat3) (hm : Mᵀ=M) : y ⬝ᵥ (M *ᵥ x) = x ⬝ᵥ (M *ᵥ y) := by
      calc
        _ = (M *ᵥ y) ⬝ᵥ x := by rw [dotProduct_mulVec,←mulVec_transpose,hm]
        _ = _ := dotProduct_comm _ _
    have hh := h (x+y)
    simp only [mulVec_add,dotProduct_add,add_dotProduct,sym A ha,sym B hb] at hh
    linarith only [h x,h y,hh]
  ext i j
  simpa [mulVec_single_one] using bil (Pi.single i 1) (Pi.single j 1)

/-- Off-diagonal symmetric coefficient matrix; a monomial xy has squared norm one half. -/
def offDiag (v : V3) : Mat3 := !![0,v 2/2,v 1/2;v 2/2,0,v 0/2;v 1/2,v 0/2,0]

/-- The actual scalar gyro readout is harmonic and has its Frobenius coefficient bound in every oriented frame. -/
theorem physical_quadratic_norm (P : Plant) (hp : P.massMoment.PosSemidef) (b : V3) (R A : Mat3)
    (hR : ProperRotation R) (hA : Aᵀ=A) (hform : ∀ x : V3, x ⬝ᵥ (A *ᵥ x) =
      b ⬝ᵥ (P.inertia⁻¹ *ᵥ ((R *ᵥ x) ⨯₃ (P.inertia *ᵥ (R *ᵥ x))))) :
    A.trace=0 ∧ 2*froSq A ≤ b ⬝ᵥ b := by
  obtain ⟨F⟩ := principal_frame P
  let V := Rᵀ*F.E
  let b' := F.Eᵀ *ᵥ b
  let c := fun i => b' i*F.k i
  have rv : R * V = F.E := by rw [show V=Rᵀ*F.E from rfl,←Matrix.mul_assoc,
    show R*Rᵀ=1 from (M2.rotation_transpose hR).1,one_mul]
  have hv : ProperRotation V := M2.rotation_mul (M2.rotation_transpose hR) F.proper
  have mat : Vᵀ*A*V=offDiag c := by
    apply quadratic_ext (by simp [transpose_mul,hA,Matrix.mul_assoc]) (by ext i j;fin_cases i <;> fin_cases j <;> rfl)
    intro x
    have eq := hform (V *ᵥ x)
    rw [mulVec_mulVec _ R V,rv,F.euler] at eq
    calc
      _ = (V *ᵥ x) ⬝ᵥ (A *ᵥ (V *ᵥ x)) := by rw [←mulVec_mulVec,←mulVec_mulVec,dotProduct_transpose_mulVec,dotProduct_comm]
      _ = _ := eq
      _ = b' ⬝ᵥ (fun i => F.k i*x (i+1)*x (i+2)) := by
        rw [show b'=F.Eᵀ *ᵥ b from rfl,dotProduct_comm (F.Eᵀ *ᵥ b),dotProduct_transpose_mulVec,dotProduct_comm]
      _ = _ := by simp [c,offDiag,mulVec,dotProduct,Fin.sum_univ_three]; ring
  have inv := congr_invariants V A hv
  rw [mat] at inv
  have nm : 2*froSq (offDiag c) = ∑ i, (b' i * F.k i)^2 := by
    simp [froSq,offDiag,Matrix.trace,Matrix.diag,Matrix.mul_apply,Fin.sum_univ_three,c];ring
  have hn (i : Fin 3) : (b' i*F.k i)^2 ≤ (b' i)^2 := by
    have hl := abs_le.mp (F.abs_k_le hp i)
    have hk : (F.k i)^2 ≤ 1 := by nlinarith only [mul_nonneg (sub_nonneg.mpr hl.2) (by linarith only [hl.1] : 0 ≤ 1+F.k i)]
    rw [mul_pow]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hk (sq_nonneg (b' i))
  constructor
  · rw [←inv.1]; simp [Matrix.trace,Matrix.diag,offDiag,Fin.sum_univ_three]
  · rw [←inv.2,nm,←M2.rotation_dot (M2.rotation_transpose F.proper) b b]
    simpa only [dotProduct,pow_two] using Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hn i)

end RigidBodyFlatness.M5
