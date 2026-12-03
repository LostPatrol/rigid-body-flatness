/- Naturality of attitude, angular velocity, torque, and original rotors under physical jet maps. -/
module
public import RigidBodyFlatness.M3AttitudeSource
public import RigidBodyFlatness.M3SignalPull
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace RigidBodyFlatness.M3
open Filter Matrix
open scoped Topology ContDiff Matrix.Norms.Elementwise
variable {J E K B V : Type*} [TopologicalSpace J] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace K] [NormedAddCommGroup B] [NormedSpace ℝ B]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  {G : Geometry J E} {H : Geometry K B} {j : J} {y : K} {φ : J → K}

namespace Signal
variable (c : ContactMap G H j y φ)

/-- Detect equality to a pullback by comparing the actual scalar values near the source. -/
theorem pull_scalar_iff (s : Signal H y ℝ) (t : Signal G j ℝ) :
    t.obs = c.pull s.obs ↔ t.val =ᶠ[𝓝 j] fun x => s.val (φ x) :=
  Subtype.ext_iff.trans Germ.coe_eq

/-- Pulling back a scalar germ commutes with choosing its representative up to local equality. -/
theorem pull_ofObs (a : H.observables y) :
    (ofObs (c.pull a)).val =ᶠ[𝓝 j] fun x => (ofObs a).val (φ x) :=
  (pull_scalar_iff c _ _).mp (by rw [obs_ofObs,obs_ofObs])

/-- The corresponding statement for an arbitrary finite tuple uses one common neighborhood. -/
theorem pull_ofTuple {ι : Type*} [Fintype ι] (a : ι → H.observables y) :
    (ofTuple (fun i => c.pull (a i))).val =ᶠ[𝓝 j] fun x => (ofTuple a).val (φ x) := by
  have h (i : ι) : (fun x => (ofTuple (fun l => c.pull (a l))).val x i) =ᶠ[𝓝 j]
      fun x => (ofTuple a).val (φ x) i := by
    apply Germ.coe_eq.mp
    rw [ofTuple_germ]
    change (a i).val.compTendsto φ c.tends = _
    rw [← ofTuple_germ a i]
    rfl
  exact (eventually_all.mpr h).mono fun _ h => funext h

include c in
/-- Scalar signal differentiation commutes with actual jet substitution. -/
theorem pull_dt_scalar {s : Signal H y ℝ} {t : Signal G j ℝ}
    (h : t.val =ᶠ[𝓝 j] fun x => s.val (φ x)) :
    t.dt.val =ᶠ[𝓝 j] fun x => s.dt.val (φ x) := by
  apply (pull_scalar_iff c _ _).mp
  rw [dt_obs,dt_obs,(pull_scalar_iff c _ _).mpr h,c.pull_D]

/-- A fixed scalar continuous-linear projection of a finite vector signal. -/
def linearRead (s : Signal G j V) (L : V →L[ℝ] ℝ) : Signal G j ℝ :=
  s.map L (.of_forall fun _ => L.contDiff.contDiffAt)

/-- Every scalar linear read of the derivative is the derivative of the corresponding read. -/
theorem dt_linearRead (s : Signal G j V) (L : V →L[ℝ] ℝ) :
    (s.linearRead L).dt.val =ᶠ[𝓝 j] fun x => L (s.dt.val x) := by
  filter_upwards [(s.linearRead L).probe_deriv,s.probe_deriv] with x hx hs
  exact hx.unique (L.hasFDerivAt.comp_hasDerivAt 0 hs)

include c in
/-- A finite separating family of coordinates suffices to pull back a vector total derivative. -/
theorem pull_dt {ι : Type*} [Fintype ι] (read : ι → V →L[ℝ] ℝ)
    (_sep : Function.Injective (fun v : V => fun i => read i v))
    {s : Signal H y V} {t : Signal G j V} (h : t.val =ᶠ[𝓝 j] fun x => s.val (φ x)) :
    t.dt.val =ᶠ[𝓝 j] fun x => s.dt.val (φ x) :=
  (ContactMap.SignalRel.dt (c:=c) (t:=s) (s:=t) h.symm).symm

/-- Every coordinate of a pulled finite vector is the corresponding pulled scalar germ. -/
theorem coord_pull {ι : Type*} [Fintype ι] {s : Signal H y (ι → ℝ)} {t : Signal G j (ι → ℝ)}
    (h : t.val =ᶠ[𝓝 j] fun x => s.val (φ x)) (k : ι) : t.coord k = c.pull (s.coord k) :=
  (pull_scalar_iff c _ _).mpr (h.mono fun _ e => congrFun e k)
end Signal

namespace AttitudeObs
variable (c : ContactMap G H j y φ)

/-- Local matrix reconstruction commutes with substitution of its two slopes and the spin. -/
theorem rotation_pull (P : Plant) {R₀ : Mat3} (A : M2.AttitudePatch P.axis R₀) (i : Fin 3) (side : Bool)
    {f : Signal H y Two} {χ : Signal H y ℝ} {u : Signal G j Two} {v : Signal G j ℝ}
    (h : (slopeAxis i side (f.val y),χ.val y) ∈ A.target)
    (q : (slopeAxis i side (u.val j),v.val j) ∈ A.target)
    (hf : u.val =ᶠ[𝓝 j] fun x => f.val (φ x)) (hv : v.val =ᶠ[𝓝 j] fun x => χ.val (φ x)) :
    (rotation P A i side u v q).val =ᶠ[𝓝 j] fun x => (rotation P A i side f χ h).val (φ x) := by
  filter_upwards [hf,hv] with x eq eq'
  change A.decode (slopeAxis i side (u.val x),v.val x) = A.decode (slopeAxis i side (f.val (φ x)),χ.val (φ x))
  rw [eq,eq']

include c in
/-- The original body angular velocity, including its derivative of R, is substitution-natural. -/
theorem angular_pull {r : Signal H y Mat3} {t : Signal G j Mat3}
    (h : t.val =ᶠ[𝓝 j] fun x => r.val (φ x)) :
    (angular t).val =ᶠ[𝓝 j] fun x => (angular r).val (φ x) := by
  have hdt := (ContactMap.SignalRel.dt (c:=c) (t:=r) (s:=t) h.symm).symm
  filter_upwards [h,hdt] with x hx hd
  exact congrArg₂ (fun (a b : Mat3) => M2.vee (a.transpose * b)) hx hd

include c in
/-- The differentiated angular velocity in the Euler torque is also substitution-natural. -/
theorem torque_pull (P : Plant) {w : Signal H y V3} {v : Signal G j V3}
    (h : v.val =ᶠ[𝓝 j] fun x => w.val (φ x)) :
    (torque P v).val =ᶠ[𝓝 j] fun x => (torque P w).val (φ x) := by
  have hdt := (ContactMap.SignalRel.dt (c:=c) (t:=w) (s:=v) h.symm).symm
  filter_upwards [h,hdt] with x hx hd
  exact congrArg₂ (M2.eulerTorque P) hx hd

/-- The four raw rotor values are natural under substitution of the thrust and body torque. -/
theorem raw_pull (P : Plant) {m : Signal H y ℝ} {u : Signal G j ℝ}
    {τ : Signal H y V3} {v : Signal G j V3}
    (hm : u.val =ᶠ[𝓝 j] fun x => m.val (φ x)) (ht : v.val =ᶠ[𝓝 j] fun x => τ.val (φ x)) :
    (raw P u v).val =ᶠ[𝓝 j] fun x => (raw P m τ).val (φ x) := by
  filter_upwards [hm,ht] with x hx ht
  exact congrArg (M2.controlEquiv P).symm (Prod.ext hx ht)

/-- Along a contact map out of the physical source, recovered target rotation and scalar thrust
force recovery of the target angular velocity, torque, and four unmodified physical rotor values. -/
theorem from_rotation_pull (P : Plant) {z : MotionJet} {φ : MotionJet → K}
    (C : ContactMap (plantGeometry P) H z y φ) (r : Signal H y Mat3) (m : Signal H y ℝ)
    (hr : (fun x => r.val (φ x)) =ᶠ[𝓝 z] fun x => x.val.state.2.1)
    (hm : (fun x => m.val (φ x)) =ᶠ[𝓝 z] fun x => P.thrust (x.val.rotor 0)) :
    let w := angular r
    let τ := torque P w
    (fun x => w.val (φ x)) =ᶠ[𝓝 z] (fun x => x.val.state.2.2) ∧
      (fun x => τ.val (φ x)) =ᶠ[𝓝 z] (fun x => P.moment *ᵥ x.val.rotor 0) ∧
      (fun x => (raw P m τ).val (φ x)) =ᶠ[𝓝 z] (fun x => x.val.rotor 0) := by
  let rs := plantRotation P z
  let ms := Signal.ofObs (C.pull m.obs)
  have hp : ms.val =ᶠ[𝓝 z] fun x => m.val (φ x) :=
    (Signal.pull_scalar_iff C m ms).mp (Signal.obs_ofObs _)
  have hw := angular_pull C (t:=rs) hr.symm
  have ht := torque_pull C P hw
  have hu := raw_pull P hp ht
  have physical := from_rotation P z rs ms (.of_forall fun _ => rfl) (hp.trans hm)
  exact ⟨hw.symm.trans physical.1,ht.symm.trans physical.2.1,hu.symm.trans physical.2.2⟩

end AttitudeObs
end RigidBodyFlatness.M3
