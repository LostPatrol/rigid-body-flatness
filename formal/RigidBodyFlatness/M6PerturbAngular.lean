/- Finite agreement of rotations through N+2 gives agreement of the original four rotor
inputs through N after reading angular speed, Euler moment and the true control allocation. -/
module
public import RigidBodyFlatness.M6PerturbTaylor
public import RigidBodyFlatness.M3AttitudeSource
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace RigidBodyFlatness.M6
open Matrix Filter
open scoped Topology ContDiff Matrix.Norms.Elementwise

/-- Body angular velocity read from a differentiable physical rotation. -/
def angularRead (q : Mat3 × Mat3) := M2.vee (q.1.transpose*q.2)

/-- Original rotor allocation from thrust, angular velocity and angular acceleration. -/
def rotorRead (P : Plant) (q : ℝ × (V3 × V3)) : Four :=
  (M2.controlEquiv P).symm (q.1,M2.eulerTorque P q.2.1 q.2.2)

/-- Actual angular speed and raw rotor histories read off along a rotation path. -/
def omegaPath (R : ℝ → Mat3) (t : ℝ) := angularRead (R t,deriv R t)

/-- Angular derivatives and prescribed physical thrust give the four original control moments. -/
def rotorPath (P : Plant) (m : ℝ → ℝ) (R : ℝ → Mat3) (t : ℝ) :=
  rotorRead P (m t,omegaPath R t,deriv (omegaPath R) t)

private theorem smooth_angular : ContDiff ℝ ∞ angularRead := by
  apply contDiff_pi.mpr; intro i; fin_cases i <;> simp [angularRead,M2.vee,Matrix.mul_apply] <;> fun_prop

private theorem smooth_rotor (P : Plant) : ContDiff ℝ ∞ (rotorRead P) := by
  have ht : ContDiff ℝ ∞ (fun q : ℝ × (V3 × V3) => M2.eulerTorque P q.2.1 q.2.2) := by
    apply contDiff_pi.mpr; intro i; fin_cases i <;> simp [M2.eulerTorque,cross_apply,mulVec,dotProduct] <;> fun_prop
  exact (M2.controlEquiv P).symm.toContinuousLinearMap.contDiff.comp (contDiff_fst.prodMk ht)

/-- Smoothness of the reconstructed speed at each interior time. -/
theorem omega_smooth {R : ℝ → Mat3} {t : ℝ} (hr : ContDiffAt ℝ ∞ R t) :
    ContDiffAt ℝ ∞ (omegaPath R) t :=
  smooth_angular.contDiffAt.comp (f := fun s => (R s,deriv R s)) t (hr.prodMk (hr.derivWithin (by simp)))

/-- Smoothness of original rotor allocation at each interior time. -/
theorem rotor_smooth (P : Plant) {m : ℝ → ℝ} {R : ℝ → Mat3} {t : ℝ}
    (hm : ContDiffAt ℝ ∞ m t) (hr : ContDiffAt ℝ ∞ R t) : ContDiffAt ℝ ∞ (rotorPath P m R) t :=
  (smooth_rotor P).contDiffAt.comp (f := fun s => (m s,omegaPath R s,deriv (omegaPath R) s)) t
    (hm.prodMk ((omega_smooth hr).prodMk ((omega_smooth hr).derivWithin (by simp))))

/-- A shared finite rotation jet loses only one derivative on reconstruction of angular speed. -/
theorem omega_congr {n : ℕ} {R S : ℝ → Mat3} (h : JetEq (n+1) R S)
    (hR : ContDiffAt ℝ ∞ R 0) (hS : ContDiffAt ℝ ∞ S 0) : JetEq n (omegaPath R) (omegaPath S) :=
  ((h.lower (by omega)).pair h.dt hR hS (hR.derivWithin (by simp)) (hS.derivWithin (by simp))).map
    angularRead smooth_angular.contDiffAt (hR.prodMk (hR.derivWithin (by simp))) (hS.prodMk (hS.derivWithin (by simp)))

/-- Euler control inversion has order two on attitude, including for every derivative of the four raw rotors. -/
theorem rotor_congr (P : Plant) {n : ℕ} {m : ℝ → ℝ} {R S : ℝ → Mat3} (h : JetEq (n+2) R S)
    (hm : ContDiffAt ℝ ∞ m 0) (hR : ContDiffAt ℝ ∞ R 0) (hS : ContDiffAt ℝ ∞ S 0) :
    JetEq n (rotorPath P m R) (rotorPath P m S) := by
  have w := omega_congr h hR hS
  have r := omega_smooth hR; have s := omega_smooth hS
  have eq := (w.lower (by omega)).pair w.dt r s (r.derivWithin (by simp)) (s.derivWithin (by simp))
  exact ((show JetEq n m m from fun _ _ => rfl).pair eq hm hm
    (r.prodMk (r.derivWithin (by simp))) (s.prodMk (s.derivWithin (by simp)))).map (rotorRead P)
      (smooth_rotor P).contDiffAt (hm.prodMk (r.prodMk (r.derivWithin (by simp))))
      (hm.prodMk (s.prodMk (s.derivWithin (by simp))))

/-- The true four rotor values recovered from the physical angular equations agree on a neighborhood. -/
theorem original_rotors (P : Plant) (R : ℝ → Mat3) (w : ℝ → V3) (u : ℝ → Four)
    (hp : ∀ᶠ t in 𝓝 0, ProperRotation (R t))
    (hr : ∀ᶠ t in 𝓝 0, HasDerivAt R (R t*hat (w t)) t)
    (ha : ∀ᶠ t in 𝓝 0, HasDerivAt w (P.inertia⁻¹ *ᵥ (P.moment *ᵥ u t-w t ⨯₃ (P.inertia *ᵥ w t))) t) :
    omegaPath R =ᶠ[𝓝 0] w ∧ rotorPath P (fun t => P.thrust (u t)) R =ᶠ[𝓝 0] u := by
  have wo : omegaPath R =ᶠ[𝓝 0] w := by
    filter_upwards [hp,hr] with t p d
    change M2.vee ((R t).transpose * deriv R t)=w t
    calc
      _ = M2.vee ((R t).transpose * (R t*hat (w t))) := congrArg (fun D : Mat3 => M2.vee ((R t).transpose * D)) d.deriv
      _ = _ := by rw [←Matrix.mul_assoc,p.1,one_mul,M2.vee_hat]
  refine ⟨wo,?_⟩
  filter_upwards [eventually_eventually_nhds.mpr wo,wo,ha] with t hw hv ha'
  have e : omegaPath R =ᶠ[𝓝 t] w := hw
  rw [rotorPath,rotorRead,e.deriv_eq,hv,ha'.deriv]
  have q := M3.AttitudeObs.torque_source P ((0,0),(R t,w t)) (u t)
  change M2.eulerTorque P (w t) (P.inertia⁻¹ *ᵥ _) = P.moment *ᵥ u t at q
  rw [q]; exact (M2.controlEquiv P).symm_apply_apply _

/-- For arbitrary smoothly reconstructed proper rotations the Euler and attitude equations of
the original system hold with the raw controls read above. -/
theorem angular_equations (P : Plant) (R : ℝ → Mat3) (m : ℝ → ℝ)
    (hs : ∀ᶠ t in 𝓝 0, ContDiffAt ℝ ∞ R t) (hp : ∀ᶠ t in 𝓝 0, ProperRotation (R t)) :
    (∀ᶠ t in 𝓝 0, HasDerivAt R (R t*hat (omegaPath R t)) t) ∧
    ∀ᶠ t in 𝓝 0, HasDerivAt (omegaPath R) (P.inertia⁻¹ *ᵥ
      (P.moment *ᵥ rotorPath P m R t-omegaPath R t ⨯₃ (P.inertia *ᵥ omegaPath R t))) t := by
  constructor
  · filter_upwards [hs,eventually_eventually_nhds.mpr hp] with t r p
    have d := (r.differentiableAt (by simp)).hasDerivAt
    exact (M2.rotation_tangent d p) ▸ d
  · filter_upwards [hs] with t r
    let w := omegaPath R
    have alloc := congrArg Prod.snd ((M2.controlEquiv P).apply_symm_apply (m t,M2.eulerTorque P (w t) (deriv w t)))
    change P.moment *ᵥ rotorPath P m R t=M2.eulerTorque P (w t) (deriv w t) at alloc
    rw [alloc]; change HasDerivAt w (P.inertia⁻¹ *ᵥ ((_+_)-_)) t
    rw [add_sub_cancel_right,mulVec_mulVec,nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp P.inertia_pos.isUnit),one_mulVec]
    exact ((omega_smooth r).differentiableAt (by simp)).hasDerivAt

end RigidBodyFlatness.M6
