/- The pure-thrust raw input produces all exact six-state axis columns, even with transverse coupling. -/
module
public import RigidBodyFlatness.M6Certificate
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace RigidBodyFlatness.M6
open Matrix M3 Filter
open scoped Matrix.Norms.Elementwise Topology

/-- Linearization of the raw drift in the physical variation. -/
def driftLinear (P : Plant) (x : State) (u : Four) : Variation →ₗ[ℝ] Variation where
  toFun := P.varDrift x u
  map_add' v z := by
    apply Prod.ext <;> apply Prod.ext <;> funext i <;> fin_cases i <;>
      simp [Plant.varDrift,Matrix.mulVec,dotProduct,Fin.sum_univ_three,cross_apply] <;> ring
  map_smul' s v := by
    apply Prod.ext <;> apply Prod.ext <;> funext i <;> fin_cases i <;>
      simp [Plant.varDrift,Matrix.mulVec,dotProduct,Fin.sum_univ_three,cross_apply,vecHead,vecTail] <;> ring

/-- A raw rotor direction enters the tangent dynamics linearly at every plant state. -/
def inputLinear (P : Plant) (x : State) : Four →ₗ[ℝ] Variation where
  toFun := P.varInput x
  map_add' u v := by simp [Plant.varInput,mulVec_add,smul_add]
  map_smul' s v := by simp [Plant.varInput,mulVec_smul,smul_comm s (P.mass⁻¹)]

/-- The original raw direction carrying unit signed thrust and zero body torque. -/
def pureThrust (P : Plant) : Four := (M2.controlEquiv P).symm (1,0)

/-- Evaluating the original allocation proves both properties of this raw input direction. -/
theorem pureThrust_spec (P : Plant) : P.thrust (pureThrust P)=1 ∧ P.moment *ᵥ pureThrust P=0 := by
  have e := (M2.controlEquiv P).apply_symm_apply (1,0)
  exact ⟨congrArg Prod.fst e,congrArg Prod.snd e⟩

/-- Every genuine raw-column iterate in the zero-torque thrust direction is the isolated axis column. -/
theorem pureThrust_column (P : Plant) (k : ℕ) (j : MotionData) :
    ∑ i : Fin 4, pureThrust P i • varColumn P i k (motionPrefix k j) =
      (axisColumn P k (motionPrefix k j),(0,0)) := by
  induction k generalizing j with
  | zero =>
    let u := pureThrust P
    have decomp : ∑ i, u i • (Pi.single i (1:ℝ) : Four) = u := by
      funext l; simp [Finset.sum_apply,Pi.smul_apply,Pi.single_apply]
    change ∑ i, u i • inputLinear P j.state (Pi.single i 1)=_
    simp_rw [←map_smul (inputLinear P j.state)]
    rw [←map_sum,decomp]
    have spec := pureThrust_spec P
    change P.thrust u=1 ∧ P.moment *ᵥ u=0 at spec
    have f := M5.force_per_mass P u
    rw [spec.1,spec.2,mulVec_zero,mulVec_zero,one_smul,add_zero] at f
    change ((0,P.mass⁻¹ • (j.state.2.1 *ᵥ (P.force *ᵥ u))),(0,P.inertia⁻¹ *ᵥ (P.moment *ᵥ u)))=_
    rw [←mulVec_smul,f,spec.2,mulVec_zero]; rfl
  | succ k ih =>
    let γ := M3.ambientProbe P j
    have curve := M3.ambientProbe_curve P j
    have deriv (i : Fin 4) : HasDerivAt (fun t => varColumn P i k (motionPrefix k (γ t)))
        (plantD P k (varColumn P i k) (motionPrefix (k+1) j)) 0 :=
      curve.deriv _ _ ((M3.smooth_varColumn P i k j).differentiableAt (by simp))
    have dh := HasDerivAt.fun_sum (u:=Finset.univ) (fun i (_ : i ∈ Finset.univ) => (deriv i).const_smul (pureThrust P i))
    have ax := curve.deriv _ _ ((M3.smooth_axisColumn P k j).differentiableAt (by simp))
    have ds := dh.unique ((ax.prodMk (hasDerivAt_const 0 ((0,0) : V3 × V3))).congr_of_eventuallyEq
      (Eventually.of_forall fun t => ih (γ t)))
    let A := driftLinear P j.state (j.rotor 0)
    change ∑ i, pureThrust P i • (A (varColumn P i k (motionPrefix k j))-
      plantD P k (varColumn P i k) (motionPrefix (k+1) j)) = _
    simp only [smul_sub,Finset.sum_sub_distrib]
    simp_rw [←map_smul A]
    rw [←map_sum,ih j,ds]
    change ((_,_),(_,_)) - (_,0) = ((_,_) - _,(0,0))
    simp
    rfl

/-- The genuine input readout `hμ=(λ₀+sλ₁)·b` vanishes as an entire Taylor series. -/
theorem AffineRow.thrust_zero {P : Plant} {j : MotionJet} (W : AffineRow P j) :
    M3.affineSignal W.center W.slope (M3.axisSeries P j.val)=0 := by
  apply (M3.axis_affine_zero_iff _ _ _ _).2
  intro k
  rw [←W.translations,←pureThrust_column P k j.val,map_sum]
  simp [W.columns]

end RigidBodyFlatness.M6
