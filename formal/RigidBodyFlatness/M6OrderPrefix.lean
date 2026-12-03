/- Exact dependence of the original raw columns on the rotor prefix and the N+3 order lower bound. -/
module
public import RigidBodyFlatness.M6Order
public import RigidBodyFlatness.M5Certificate
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace RigidBodyFlatness.M6
open Filter M3
open scoped Topology ContDiff Matrix.Norms.Elementwise

/-- Two Cartan probe values of the same true column have equal derivatives when the
column agrees along the probes. Smoothness is the original unrestricted column theorem. -/
private theorem columnD_congr (P : Plant) (i : Fin 4) (k : ℕ) (x y : MotionData)
    (h : ∀ t, varColumn P i k (motionPrefix k (ambientProbe P x t)) =
      varColumn P i k (motionPrefix k (ambientProbe P y t))) :
    plantD P k (varColumn P i k) (motionPrefix (k+1) x) =
      plantD P k (varColumn P i k) (motionPrefix (k+1) y) := by
  have hv (z : MotionData) := (ambientProbe_curve P z).deriv k (varColumn P i k)
    ((smooth_varColumn P i k z).differentiableAt (by simp))
  exact (hv x).unique ((hv y).congr_of_eventuallyEq (.of_forall h))

/-- Raw column k depends only on state and rotor derivatives of index b with b+2 ≤ k.
In particular, columns zero and one use no rotor data, and no column needs the initial time. -/
theorem varColumn_prefix (P : Plant) (i : Fin 4) (k : ℕ) (x y : MotionData)
    (hs : x.state=y.state) (hr : ∀ b, b+2≤k → x.rotor b=y.rotor b) :
    varColumn P i k (motionPrefix k x) = varColumn P i k (motionPrefix k y) := by
  induction k generalizing x y with
  | zero => simp only [varColumn,motionPrefix,hs]
  | succ k ih =>
    change P.varDrift x.state (x.rotor 0) (varColumn P i k (motionPrefix k x)) -
        plantD P k (varColumn P i k) (motionPrefix (k+1) x) =
      P.varDrift y.state (y.rotor 0) (varColumn P i k (motionPrefix k y)) -
        plantD P k (varColumn P i k) (motionPrefix (k+1) y)
    cases k with
    | zero =>
      congr 1
      · simp [varColumn,motionPrefix,Plant.varDrift,Plant.varInput,hs]
      · apply columnD_congr
        intro t
        have hR : (ambientProbe P x t).state.2.1=(ambientProbe P y t).state.2.1 := by
          change x.state.2.1+t • (x.state.2.1 * hat x.state.2.2) =
            y.state.2.1+t • (y.state.2.1 * hat y.state.2.2)
          rw [hs]
        simp only [varColumn,motionPrefix,Plant.varInput,hR]
    | succ k =>
      have ru := hr 0 (by omega)
      have hprev := ih x y hs (fun b hb => hr b (by omega))
      rw [hs,ru,hprev]
      congr 1
      apply columnD_congr
      intro t
      apply ih
      · simp only [ambientProbe,hs,ru]
      · intro b hb
        simp only [ambientProbe,hr b (by omega),hr (b+1) (by omega)]

/-- Matching a state and the first N raw input layers preserves a survivor through column N+1.
The resulting flat jet has minimum complete inverse order at least N+3. -/
theorem prefix_order_lower (P : Plant) (j₀ j : MotionJet) (N : ℕ)
    (hs : j.val.state=j₀.val.state) (hr : ∀ b<N, j.val.rotor b=j₀.val.rotor b)
    (cert : M5.RankCertificate P j₀) (hf : FlatAt P j) :
    ((N+3 : ℕ) : WithTop ℕ)≤qMin P j := by
  obtain ⟨A,hn,hA⟩ := cert
  have hz (k : ℕ) (hk : k<N+2) (i : Fin 4) : A (varColumn P i k (motionPrefix k j.val))=0 := by
    rw [varColumn_prefix P i k j.val j₀.val hs (fun b hb => hr b (by omega))]
    exact hA i k
  have gt := covector_lt_qMin P j (N+2) A hn hz hf
  obtain ⟨q,_,eq,_,_⟩ := qMin_spec hf
  rw [eq] at gt ⊢
  exact_mod_cast Nat.succ_le_of_lt (WithTop.coe_lt_coe.mp gt)

end RigidBodyFlatness.M6
