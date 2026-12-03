/- Two finite-dimensional implicit branches on open physical-time neighborhoods. -/
module
public import RigidBodyFlatness.M4ChartAngle
public import RigidBodyFlatness.M4Implicit
public import RigidBodyFlatness.M3AttitudeSignal
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace RigidBodyFlatness.M4.Chart
open Matrix Filter M3
open scoped Topology ContDiff Matrix.Norms.Elementwise

variable {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup U] [NormedSpace ℝ U] [CompleteSpace U]

/-- A chosen local root of the concrete implicit equation together with the open-neighborhood identities. -/
structure Branch (H : E × U → U) (a : E) (b : U) where
  solve : E → U
  center : solve a = b
  smooth : ∀ᶠ x in 𝓝 a, ContDiffAt ℝ ∞ solve x
  root : ∀ᶠ x in 𝓝 a, H (x,solve x) = 0
  unique : ∀ᶠ z in 𝓝 (a,b), H z = 0 ↔ solve z.1 = z.2

/-- Obtain all branch properties from its actual reference residual and partial differential. -/
def branchOf (H : E × U → U) (a : E) (b : U)
    (hH : ∀ᶠ z in 𝓝 (a,b), ContDiffAt ℝ ∞ H z) (h0 : H (a,b) = 0)
    (hi : Function.Bijective (fderiv ℝ (fun v => H (a,v)) b)) : Branch H a b := by
  let ex := implicit_branch H a b hH h0 hi
  exact ⟨ex.choose,ex.choose_spec.1,ex.choose_spec.2.1,ex.choose_spec.2.2.1,ex.choose_spec.2.2.2⟩

/-- The first implicit branch exists for every genuine nonzero force perpendicular to its unit normal. -/
def normalBranch (F n : V3) (hunit : n ⬝ᵥ n = 1) (hn : F ≠ 0) (hp : F ⬝ᵥ n = 0) :
    Branch (normalResidual (gauge F n)) (F,gauge F n ⬝ᵥ n) n :=
  branchOf _ _ _ (.of_forall fun _ => (normal_smooth _).contDiffAt) (normal_solved hunit hp _)
    (normal_bijective F n _ hunit hn hp)

/-- The second Cayley reference is the original proper rotation at zero axial spin. -/
theorem spinTarget_center (S : Mat3) (hS : ProperRotation S) : (col S 1,0) ∈ M2.spinTarget massNormal S := by
  have h := (M2.reference_in_source unit_massNormal hS).2
  change M2.axisDen massNormal S (col S 1) ≠ 0
  rwa [← mulVec_massNormal S]

/-- The nonzero scalar Jacobian tested on the physical motion supplies the second implicit branch. -/
def angleBranch (β δ ε : ℝ) (S : Mat3) (F dn : V3) (hS : ProperRotation S)
    (hz : spinEquation β δ ε F dn S = 0) (hn : angleGradient β δ ε F dn S ≠ 0) :
    Branch (angleResidual β δ ε S) (F,col S 1,dn) 0 := by
  let a := (F,col S 1,dn)
  have ht : ∀ᶠ z : (V3 × V3 × V3) × ℝ in 𝓝 (a,0), (z.1.2.1,z.2) ∈ M2.spinTarget massNormal S :=
    (by fun_prop : Continuous (fun z : (V3 × V3 × V3) × ℝ => (z.1.2.1,z.2))).continuousAt.tendsto.eventually
      ((M2.spinTarget_open massNormal S).mem_nhds (spinTarget_center S hS))
  refine branchOf _ _ _ (ht.mono fun z hx => angle_smooth β δ ε S z hx) ?_ ?_
  · change spinEquation β δ ε F dn (M2.decodeAttitude massNormal S (col S 1,0)) = 0
    rw [center_fiber S hS,zero_smul,M2.cayley_zero,mul_one]; exact hz
  · let g := 2 * angleGradient β δ ε F dn S
    have hg : g ≠ 0 := mul_ne_zero (by norm_num) hn
    have hd := (angle_deriv S hS β δ ε F dn).hasFDerivAt.fderiv
    have hmul (x : ℝ) : fderiv ℝ (fun s => angleResidual β δ ε S ((F,col S 1,dn),s)) 0 x = x * g := by
      rw [hd]; rfl
    constructor
    · intro x y he
      exact mul_right_cancel₀ hg ((hmul x).symm.trans (he.trans (hmul y)))
    · exact fun x => ⟨x/g,(hmul _).trans (div_mul_cancel₀ _ hg)⟩

namespace Branch
variable {H : E × U → U} {a : E} {b : U}
variable {J B : Type*} [TopologicalSpace J] [NormedAddCommGroup B] [NormedSpace ℝ B]
  {G : Geometry J B} {j : J}

/-- Applying an implicit branch to finite free data preserves the precise representative order. -/
def signal (B : Branch H a b) (v : Signal G j E) (ha : v.val j = a) : Signal G j U :=
  v.map B.solve ((ha ▸ v.continuousAt.tendsto).eventually B.smooth)

omit [CompleteSpace E] [CompleteSpace U] in
/-- The reconstructed unknown solves all the implicit constraints on the output neighborhood. -/
theorem signal_root (B : Branch H a b) (v : Signal G j E) (ha : v.val j = a) :
    ∀ᶠ x in 𝓝 j, H (v.val x,(B.signal v ha).val x) = 0 :=
  (ha ▸ v.continuousAt.tendsto).eventually B.root

omit [CompleteSpace E] [CompleteSpace U] in
/-- An admissible nearby physical solution is recovered by the same implicit branch. -/
theorem solution {Z : Type*} [TopologicalSpace Z] {z : Z} (B : Branch H a b)
    {v : Z → E} {w : Z → U} (hv : Tendsto v (𝓝 z) (𝓝 a)) (hw : Tendsto w (𝓝 z) (𝓝 b))
    (h : ∀ᶠ x in 𝓝 z, H (v x,w x) = 0) : (fun x => B.solve (v x)) =ᶠ[𝓝 z] w :=
  ((hv.prodMk_nhds hw).eventually B.unique).mp (h.mono fun _ hx hu => hu.mp hx)

end Branch
end RigidBodyFlatness.M4.Chart
