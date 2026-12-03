/- The two-channel weighted obstruction as a finite Cartan jet calculation in a differential ring. -/
module
public import RigidBodyFlatness.M3Observable
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace RigidBodyFlatness.M6.Weighted
open Matrix
variable {R : Type*} [CommRing R] [Algebra ℝ R] {D : Derivation ℝ R R} {ev : R →+* ℝ}

/-- The first d derivative values vanish, starting with the value at order zero. -/
def JetZero (D : Derivation ℝ R R) (ev : R →+* ℝ) (d : ℕ) (f : R) : Prop :=
  ∀ n<d, ev (D^[n] f)=0

namespace JetZero

/-- Truncation preserves an initial zero segment. -/
theorem mono {d e : ℕ} {f : R} (h : JetZero D ev d f) (le : e≤d) : JetZero D ev e f :=
  fun _ hk => h _ (lt_of_lt_of_le hk le)

/-- Split off the value and shift the remaining derivatives by one. -/
theorem succ_iff {n : ℕ} {f : R} : JetZero D ev (n+1) f ↔ ev f=0 ∧ JetZero D ev n (D f) := by
  constructor
  · intro h
    exact ⟨h 0 (by omega),fun d hd => by simpa only [Function.iterate_succ_apply] using h (d+1) (by omega)⟩
  · rintro ⟨h0,hs⟩ k hk
    cases k with
    | zero => exact h0
    | succ k => simpa only [Function.iterate_succ_apply] using hs k (by omega)

/-- Zero has a zero jet of every order. -/
theorem zero (d : ℕ) : JetZero D ev d (0 : R) := by
  induction d with
  | zero => simp [JetZero]
  | succ d ih => simpa only [succ_iff,map_zero,true_and] using ih

/-- Vanishing jets are closed under subtraction. -/
theorem sub {d : ℕ} {f g : R} (hf : JetZero D ev d f) (hg : JetZero D ev d g) :
    JetZero D ev d (f-g) := by
  induction d generalizing f g with
  | zero => simp [JetZero]
  | succ d ih =>
    obtain ⟨h0,h⟩ := succ_iff.mp hf
    obtain ⟨g0,g'⟩ := succ_iff.mp hg
    exact succ_iff.mpr ⟨by rw [map_sub,h0,g0,sub_zero], by simpa only [map_sub] using ih h g'⟩

/-- Vanishing jets are closed under addition. -/
theorem add {d : ℕ} {f g : R} (hf : JetZero D ev d f) (hg : JetZero D ev d g) :
    JetZero D ev d (f+g) := by
  simpa using hf.sub ((zero d).sub hg)

/-- Vanishing to a fixed order is an ideal condition. Leibniz's rule allows arbitrary smooth multipliers. -/
theorem mul {d : ℕ} {f : R} (hf : JetZero D ev d f) (g : R) : JetZero D ev d (f*g) := by
  induction d generalizing f g with
  | zero => simp [JetZero]
  | succ d ih =>
    obtain ⟨h0,hd⟩ := succ_iff.mp hf
    apply succ_iff.mpr
    refine ⟨by rw [map_mul,h0,zero_mul],?_⟩
    rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,mul_comm g]
    exact (ih (hf.mono (by omega)) (D g)).add (ih hd g)

/-- A sum of finitely many terms with a common zero prefix also has that prefix. -/
theorem sum {d : ℕ} {ι : Type*} (s : Finset ι) (f : ι → R) (h : ∀ i∈s, JetZero D ev d (f i)) :
    JetZero D ev d (∑ i∈s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero (D:=D) (ev:=ev) d
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (by simp)).add (ih (fun j hj => h j (by simp [hj])))

/-- Any matrix of finite germs preserves a vector's common zero prefix. -/
theorem mulVec {d : ℕ} (M : Matrix (Fin 3) (Fin 3) R) {v : Fin 3 → R}
    (hv : ∀ i, JetZero D ev d (v i)) (i : Fin 3) : JetZero D ev d ((M *ᵥ v) i) := by
  change JetZero D ev d (∑ s, M i s*v s)
  apply sum
  intro s _
  simpa only [mul_comm] using (hv s).mul (M i s)

/-- A smooth invertible frame change preserves the entire finite vector zero prefix in both directions. -/
theorem mulVec_iff {d : ℕ} (M : Matrix (Fin 3) (Fin 3) R) (hM : IsUnit M.det) (v : Fin 3 → R) :
    (∀ i, JetZero D ev d ((M *ᵥ v) i)) ↔ ∀ i, JetZero D ev d (v i) := by
  refine ⟨fun h i => ?_, fun h i => mulVec M h i⟩
  simpa only [mulVec_mulVec,nonsing_inv_mul M hM,one_mulVec] using mulVec M⁻¹ h i

end JetZero

/-- The true raw column readout recurrence uses the thrust coefficient at depth q and the
angular coefficient at depth q−2: the zeroth column has identically zero angular displacement. -/
theorem readout_prefix (D : Derivation ℝ R R) (ev : R →+* ℝ) (q : ℕ) (μ : R) (H : Fin 3 → R)
    (I : ℕ → R) (ξ : ℕ → Fin 3 → R) (τ : ℝ)
    (h0 : I 0=τ • μ) (step : ∀ k, I (k+1)=(∑ s, H s * ξ k s) - D (I k))
    (tilt0 : ∀ s, ξ 0 s=0) (hμ : JetZero D ev q μ) (hη : ∀ s, JetZero D ev (q-2) (H s)) :
    ∀ k, JetZero D ev (q-k) (I k) := by
  intro k
  induction k with
  | zero =>
    rw [h0,Nat.sub_zero,Algebra.smul_def,mul_comm]
    exact hμ.mul _
  | succ k ih =>
    by_cases hk : k+1<q
    · rw [step]
      apply JetZero.sub
      · cases k with
        | zero =>
          simp only [tilt0,mul_zero,Finset.sum_const_zero]
          exact JetZero.zero _
        | succ k =>
          apply JetZero.sum
          intro i _
          exact ((hη i).mono (by omega)).mul _
      · have h : JetZero D ev ((q-(k+1))+1) (I k) := ih.mono (by omega)
        exact (JetZero.succ_iff.mp h).2
    · have hz : q-(k+1)=0 := by omega
      simp [hz,JetZero]

end RigidBodyFlatness.M6.Weighted
