/- Fourth-layer and repeated third-layer coefficient identities for the two transverse force equations. -/
module
public import RigidBodyFlatness.M4LowerVertical
public import RigidBodyFlatness.M3CompletionObservation
import Mathlib.Tactic

@[expose] public section
noncomputable section
open Filter Matrix
open scoped Topology ContDiff Matrix.Norms.Elementwise
namespace RigidBodyFlatness.M4.Lower
open M3 M3.Necessary M3Completion
variable {y : OutputJet}

/-- The exact quadratic form of a transverse row in the two adapted angular components. -/
def binary {A : Type*} [CommRing A] (a b x z : A) : A := a * (x*z) + b * (x*x-z*z)

/-- Test one actual transverse force row with the independent fourth derivative and then twice
with the independent third derivative. All equalities are identities of finite smooth germs. -/
theorem transverse_coefficients (W : Four) (n p : Fin 3 → FreeObs y) (g : V3)
    (hn : ∀ i, freeGeometry.HasLevel y (n i).val 2) (hp : ∀ i, freeGeometry.HasLevel y (p i).val 2)
    (a b : ℝ) (x z : FreeObs y)
    (hx4 : V y 4 W x=0) (hz4 : V y 4 W z=0)
    (hx3 : V y 3 W (V y 3 W x)=0) (hz3 : V y 3 W (V y 3 W z)=0)
    (eq : n ⬝ᵥ (fun i => freeGeometry.D y (freeGeometry.D y (p i)) - algebraMap ℝ _ (g i)) =
      binary (algebraMap ℝ _ a) (algebraMap ℝ _ b) x z) :
    n ⬝ᵥ dVec (V y 2 W) p = 0 ∧ dVec (V y 2 W) n ⬝ᵥ dVec (V y 2 W) p =
      -binary (algebraMap ℝ _ a) (algebraMap ℝ _ b) (V y 3 W x) (V y 3 W z) := by
  let acc : Fin 3 → FreeObs y := fun i => freeGeometry.D y (freeGeometry.D y (p i)) - algebraMap ℝ _ (g i)
  have zeroN (k : ℕ) (hk : 2 < k) : dVec (V y k W) n = 0 := funext fun i => V_high _ (hn i) hk W
  have highAcc : dVec (V y 4 W) acc = dVec (V y 2 W) p := by
    funext i; simp [dVec,acc,fourth_coeff _ (hp i)]
  have e := congrArg (V y 4 W) eq
  change (V y 4 W) (n ⬝ᵥ acc) = _ at e
  rw [d_dot,zeroN 4 (by decide),zero_dotProduct,zero_add,highAcc] at e
  have one : n ⬝ᵥ dVec (V y 2 W) p = 0 := e.trans (by
    simp [binary,Derivation.leibniz,hx4,hz4])
  refine ⟨one,?_⟩
  have sqAcc : dVec (V y 3 W) (dVec (V y 3 W) acc) =
      (2 : FreeObs y) • dVec (V y 2 W) (dVec (V y 2 W) p) := by
    funext i; simp [dVec,acc,third_square _ (hp i)]
  have read (v : Fin 3 → FreeObs y) : V y 3 W (n ⬝ᵥ v) = n ⬝ᵥ dVec (V y 3 W) v := by
    rw [d_dot,zeroN 3 (by decide),zero_dotProduct,zero_add]
  have e2 := congrArg (fun v => V y 3 W (V y 3 W v)) eq
  change V y 3 W (V y 3 W (n ⬝ᵥ acc)) = _ at e2
  rw [read,read,sqAcc,dotProduct_smul,smul_eq_mul] at e2
  have hq : V y 3 W (V y 3 W (binary (algebraMap ℝ _ a) (algebraMap ℝ _ b) x z)) =
      2 * binary (algebraMap ℝ _ a) (algebraMap ℝ _ b) (V y 3 W x) (V y 3 W z) := by
    simp [binary,Derivation.leibniz,smul_eq_mul,hx3,hz3]; ring
  rw [hq] at e2
  have two : IsUnit (2 : FreeObs y) := by
    have hh := (isUnit_iff_ne_zero.mpr (two_ne_zero : (2:ℝ)≠0)).map (algebraMap ℝ (FreeObs y))
    norm_num only [map_ofNat] at hh
    exact hh
  have hess := (two.mul_right_inj).mp e2
  have d1 := congrArg (V y 2 W) one
  rw [d_dot,map_zero,hess] at d1
  exact eq_neg_of_add_eq_zero_left d1

/-- Componentwise angular coordinates and their skew generators over any actual observable ring. -/
def hatR {A : Type*} [CommRing A] (x : Fin 3 → A) : Matrix (Fin 3) (Fin 3) A :=
  !![0,-x 2,x 1; x 2,0,-x 0; -x 1,x 0,0]

/-- Read the independent off-diagonal entries of the skew angular velocity or tangent. -/
def veeR {A : Type*} (R : Matrix (Fin 3) (Fin 3) A) : Fin 3 → A := ![R 2 1,R 0 2,R 1 0]

@[simp] theorem vee_hatR {A : Type*} [CommRing A] (x : Fin 3 → A) : veeR (hatR x) = x := by
  ext i; fin_cases i <;> rfl

@[simp] theorem veeR_zero {A : Type*} [Zero A] : veeR (0 : Matrix (Fin 3) (Fin 3) A) = 0 := by
  funext i; fin_cases i <;> rfl

/-- The componentwise derivation commutes with reading the axial entries of a skew matrix. -/
theorem d_veeR {A : Type*} [CommRing A] [Algebra ℝ A] (D : Derivation ℝ A A)
    (r : Matrix (Fin 3) (Fin 3) A) : dVec D (veeR r) = veeR (dMat D r) := by
  funext i; fin_cases i <;> rfl

/-- Matrix differentiation uses the entrywise derivation and the ordinary product rule. -/
theorem d_mul {A : Type*} [CommRing A] [Algebra ℝ A] (D : Derivation ℝ A A)
    (r s : Matrix (Fin 3) (Fin 3) A) : dMat D (r*s) = dMat D r * s + r*dMat D s := by
  ext i j; exact d_dot D (r i) (fun l => s l j)

/-- The entries of hat are linear in the actual angular coordinates. -/
theorem d_hatR {A : Type*} [CommRing A] [Algebra ℝ A] (D : Derivation ℝ A A) (w : Fin 3 → A) :
    dMat D (hatR w) = hatR (dVec D w) := by
  ext i l; fin_cases i <;> fin_cases l <;> simp [dMat,hatR,dVec]

/-- When R has order two, the affine dependence of angular velocity on the third-order free
jet comes from the actual equation D R = R hat omega. -/
theorem angular_coefficients (W : Four) (R : Matrix (Fin 3) (Fin 3) (FreeObs y)) (w : Fin 3 → FreeObs y)
    (hR : ∀ i l, freeGeometry.HasLevel y (R i l).val 2) (orth : R.transpose * R = 1)
    (kin : dMat (freeGeometry.D y) R = R * hatR w) :
    dVec (V y 4 W) w=0 ∧
    dVec (V y 3 W) w = veeR (R.transpose * dMat (V y 2 W) R) ∧
    dVec (V y 3 W) (dVec (V y 3 W) w)=0 := by
  have hn (k : ℕ) (hk : 2<k) : dMat (V y k W) R = 0 := by
    apply Matrix.ext; intro i l; exact V_high _ (hR i l) hk W
  have top (k : ℕ) (hk : 2 ≤ k) :
      dMat (V y k W) R = R * hatR (dVec (V y (k+1) W) w) := by
    have hd := congrArg (dMat (V y (k+1) W)) kin
    rw [d_mul,hn (k+1) (by omega),Matrix.zero_mul,zero_add,d_hatR] at hd
    refine Eq.trans ?_ hd
    apply Matrix.ext; intro i l
    change _ = V y (k+1) W (freeGeometry.D y (R i l))
    rw [V_D,V_high _ (hR i l) (by omega : 2 < k+1),map_zero,add_zero]; rfl
  have read (k : ℕ) (hk : 2≤k) :
      dVec (V y (k+1) W) w = veeR (R.transpose * dMat (V y k W) R) := by
    rw [top k hk,←Matrix.mul_assoc,orth,one_mul,vee_hatR]
  have h4 := read 3 (by decide)
  have h3 := read 2 (by decide)
  rw [hn 3 (by decide),Matrix.mul_zero,veeR_zero] at h4
  refine ⟨h4,h3,?_⟩
  have zero2 : dMat (V y 3 W) (dMat (V y 2 W) R) = 0 := by
    apply Matrix.ext; intro i l; change V y 3 W (V y 2 W (R i l))=0
    rw [V_comm,V_high _ (hR i l) (by decide : 2<3),map_zero]
  have ht : dMat (V y 3 W) R.transpose = 0 := congrArg Matrix.transpose (hn 3 (by decide))
  rw [h3,d_veeR,d_mul,ht,zero2,Matrix.zero_mul,Matrix.mul_zero,add_zero,veeR_zero]

end RigidBodyFlatness.M4.Lower
