/- Cayley spin around the adapted mass normal, and the actual scalar Jacobian for the second implicit solve. -/
module
public import RigidBodyFlatness.M4ChartNormal
import all RigidBodyFlatness.AttitudePatch
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace RigidBodyFlatness.M4.Chart
open Matrix Filter
open scoped Topology ContDiff Matrix.Norms.Elementwise

/-- Second standard coordinate in the adapted, oriented mass basis. -/
abbrev massNormal : V3 := Pi.single (1 : Fin 3) 1

/-- An inertial axis is a column of the adapted attitude matrix. -/
def col (S : Mat3) (i : Fin 3) : V3 := fun l => S l i

/-- The second column is the image of the unit body normal. -/
theorem mulVec_massNormal (S : Mat3) : S *ᵥ massNormal = col S 1 := by
  funext l; simp [massNormal,mulVec_single,col]

/-- The adapted mass normal has the sphere constraint used by the attitude patch. -/
theorem unit_massNormal : massNormal ⬝ᵥ massNormal = 1 := by simp [massNormal,dotProduct_single]

/-- Holding the inertial normal fixed at its center reduces the patch to an axial Cayley rotation. -/
theorem center_fiber (S : Mat3) (hS : ProperRotation S) (s : ℝ) :
    M2.decodeAttitude massNormal S (col S 1,s) = S * M2.cayley (s • massNormal) := by
  have hu : Sᵀ *ᵥ col S 1 = massNormal := by
    rw [← mulVec_massNormal,mulVec_mulVec,hS.1,one_mulVec]
  change S * M2.cayley (M2.axisSpin massNormal (Sᵀ *ᵥ col S 1) s) = _
  rw [hu]
  congr 2
  rw [M2.axisSpin,unit_massNormal,cross_self,zero_add,smul_add]
  funext l; simp only [Pi.smul_apply,Pi.add_apply,smul_eq_mul]; ring

/-- The Cayley scalar is zero at the physical reference attitude. -/
theorem center_spin (S : Mat3) (hS : ProperRotation S) : M2.encodeSpin massNormal S S = 0 := by
  simp [M2.encodeSpin,M2.relative,hS.1,M2.invCayley,M2.vee,dotProduct,Fin.sum_univ_three]

/-- The actual derivative of the axial Cayley map is twice the body rotation generator. -/
private theorem cayley_direction (a : V3) : HasDerivAt (fun s : ℝ => M2.cayley (s • a)) (2 • hat a) 0 := by
  let Q (s : ℝ) := M2.cayley (s • a)
  have hq0 : Q 0 = 1 := by simp [Q]
  have hz : hat ((0 : ℝ) • a) = 0 := by rw [M2.hat_smul]; simp
  have dh : HasDerivAt (fun s : ℝ => hat (s • a)) (hat a) 0 := by
    apply hasDerivAt_pi.mpr; intro i
    apply hasDerivAt_pi.mpr; intro k
    simpa [M2.hat_smul,smul_eq_mul] using (hasDerivAt_id (0 : ℝ)).mul_const (hat a i k)
  have dq : HasDerivAt Q (deriv Q 0) 0 :=
    (M2.smoothCayley (by fun_prop : ContDiffAt ℝ ∞ (fun s : ℝ => s • a) 0)).differentiableAt (by simp) |>.hasDerivAt
  have dleft : HasDerivAt (fun s : ℝ => M2.minusHat (s • a)) (0 - hat a) 0 := (hasDerivAt_const _ _).sub dh
  have dright : HasDerivAt (fun s : ℝ => M2.plusHat (s • a)) (0 + hat a) 0 := (hasDerivAt_const _ _).add dh
  have he := (M2.derivAt_matMul dleft dq).unique
    (dright.congr_of_eventuallyEq (.of_forall fun s => M2.cayley_left (s • a)))
  rw [hq0,M2.minusHat,hz,sub_zero,mul_one,one_mul,zero_sub,zero_add] at he
  have deriv_eq : deriv Q 0 = 2 • hat a := by
    ext i k
    have h := congrFun (congrFun he i) k
    simp [two_smul] at h ⊢
    linarith
  exact deriv_eq ▸ dq

/-- At fixed normal, spin differentiates the adapted orientation matrix by the true axial generator. -/
theorem spin_curve (S : Mat3) (hS : ProperRotation S) :
    HasDerivAt (fun s : ℝ => M2.decodeAttitude massNormal S (col S 1,s)) (S * (2 • hat massNormal)) 0 := by
  simpa [center_fiber S hS] using M2.derivAt_matMul (hasDerivAt_const 0 S) (cayley_direction massNormal)

/-- The scalar equation for the missing orientation, using the actual normal velocity. -/
def spinEquation (β δ ε : ℝ) (F dn : V3) (S : Mat3) : ℝ :=
  let w₁ := col S 2 ⬝ᵥ dn
  let w₃ := -(col S 0 ⬝ᵥ dn)
  F ⬝ᵥ col S 0 - β * (δ*w₁*w₃ + ε*(w₁^2-w₃^2))

/-- Free parameter data and the unknown local Cayley spin for the second solve. -/
def angleResidual (β δ ε : ℝ) (S₀ : Mat3) (z : (V3 × V3 × V3) × ℝ) : ℝ :=
  spinEquation β δ ε z.1.1 z.1.2.2 (M2.decodeAttitude massNormal S₀ (z.1.2.1,z.2))

/-- Angular derivative in the manuscript's radian convention. The actual Cayley derivative
includes the coordinate factor two computed below. -/
def angleGradient (β δ ε : ℝ) (F dn : V3) (S : Mat3) : ℝ :=
  let w₁ := col S 2 ⬝ᵥ dn
  let w₃ := -(col S 0 ⬝ᵥ dn)
  show ℝ from -(F ⬝ᵥ col S 2) - β * (δ * (w₁^2 - w₃^2) - 4*ε*w₁*w₃)

/-- The scalar residual is jointly smooth on the actual open rotation patch. -/
theorem angle_smooth (β δ ε : ℝ) (S : Mat3) (z : (V3 × V3 × V3) × ℝ)
    (h : (z.1.2.1,z.2) ∈ M2.spinTarget massNormal S) : ContDiffAt ℝ ∞ (angleResidual β δ ε S) z := by
  have dr := (M2.decode_smooth massNormal S h).comp (f := fun z : (V3 × V3 × V3) × ℝ => (z.1.2.1,z.2))
    z (by fun_prop)
  have op : ContDiff ℝ ∞ (fun x : (V3 × V3) × Mat3 => spinEquation β δ ε x.1.1 x.1.2 x.2) := by
    simp [spinEquation,col,dotProduct]; fun_prop
  have hpair : ContDiffAt ℝ ∞ (fun z : (V3 × V3 × V3) × ℝ => (z.1.1,z.1.2.2)) z := by fun_prop
  exact op.contDiffAt.comp (f := fun z : (V3 × V3 × V3) × ℝ =>
    ((z.1.1,z.1.2.2),M2.decodeAttitude massNormal S (z.1.2.1,z.2))) z (hpair.prodMk dr)

/-- The two moving columns of a frame with the normal held fixed have the correct signed tangents. -/
private theorem col_tangent (S : Mat3) :
    col (S * (2 • hat massNormal)) 0 = (-2 : ℝ) • col S 2 ∧
    col (S * (2 • hat massNormal)) 2 = (2 : ℝ) • col S 0 := by
  constructor <;> funext l <;> simp [col,massNormal,Matrix.mul_apply,hat,Fin.sum_univ_three] <;> ring

/-- Actual derivative of the second physical residual with respect to its scalar unknown. -/
theorem angle_deriv (S : Mat3) (hS : ProperRotation S) (β δ ε : ℝ) (F dn : V3) :
    HasDerivAt (fun s => angleResidual β δ ε S ((F,col S 1,dn),s))
      (2 * angleGradient β δ ε F dn S) 0 := by
  let A := fun s : ℝ => M2.decodeAttitude massNormal S (col S 1,s)
  have A0 : A 0 = S := by simp [A,center_fiber S hS]
  have hd := spin_curve S hS
  have hc (i : Fin 3) : HasDerivAt (fun s => col (A s) i) (col (S * (2 • hat massNormal)) i) 0 :=
    hasDerivAt_pi.mpr fun l => hasDerivAt_pi.mp (hasDerivAt_pi.mp hd l) i
  have dc₁ := hc 0
  have dc₃ := hc 2
  rw [(col_tangent S).1] at dc₁
  rw [(col_tangent S).2] at dc₃
  let w (s : ℝ) := col (A s) 2 ⬝ᵥ dn
  let v (s : ℝ) := -(col (A s) 0 ⬝ᵥ dn)
  have hw := derivAt_dot dc₃ (hasDerivAt_const 0 dn)
  have hv := (derivAt_dot dc₁ (hasDerivAt_const 0 dn)).neg
  have hF := derivAt_dot (hasDerivAt_const 0 F) dc₁
  have hg := hF.sub ((((hw.const_mul δ).mul hv).add (((hw.pow 2).sub (hv.pow 2)).const_mul ε)).const_mul β)
  convert hg using 1
  · rfl
  · simp [angleGradient,A0,smul_dotProduct,dotProduct_smul,smul_eq_mul]
    ring

end RigidBodyFlatness.M4.Chart
