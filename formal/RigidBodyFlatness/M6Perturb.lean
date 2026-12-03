/- Full-rank flat perturbations through every prescribed original actuator prefix.
No sign, thrust nonvanishing or mass-second-moment constraint enters this construction. -/
module
public import RigidBodyFlatness.M6PerturbSlope
public import RigidBodyFlatness.M6PerturbAngular
public import RigidBodyFlatness.M6PerturbMotion
public import RigidBodyFlatness.M6Realization
public import RigidBodyFlatness.M3AxisChart
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace RigidBodyFlatness.M6
open Matrix Filter M3
open scoped Topology ContDiff Matrix.Norms.Elementwise

/-- The same finite time/state/raw-rotor prefix is attained by a local original Newton--Euler
motion with full axis rank. Time parametrization uses ordinary elapsed physical time. -/
theorem full_axis_path (P : Plant) (j : MotionJet) (N : ℕ) :
    ∃ L : RawPath P, motionPrefix N L.center.val=motionPrefix N j.val ∧ axisRank P L.center=6 := by
  obtain ⟨base,hbase,I,X,U,hI,hi,hs,hu,hx,hrot,eq⟩ := analytic_same_prefix P j N
  let t₀ := base.val.time
  let R (s : ℝ) := (X (s+t₀)).2.1
  let w (s : ℝ) := (X (s+t₀)).2.2
  let u (s : ℝ) := U (s+t₀)
  let m (s : ℝ) := P.thrust (u s)
  have near : ∀ᶠ s : ℝ in 𝓝 0, s+t₀∈I :=
    (show ContinuousAt (fun s : ℝ => s+t₀) 0 by fun_prop) (by simpa [t₀] using hI.mem_nhds hi)
  have a : ∀ᶠ s in 𝓝 0, ProperRotation (R s) ∧ ContDiffAt ℝ ∞ R s ∧ ContDiffAt ℝ ∞ m s ∧
      HasDerivAt R (R s * hat (w s)) s ∧
      HasDerivAt w (P.inertia⁻¹ *ᵥ (P.moment *ᵥ u s-w s ⨯₃ (P.inertia *ᵥ w s))) s := by
    filter_upwards [near] with s hs₀
    have xs : ContDiffAt ℝ ∞ (fun s => X (s+t₀)) s := (hs _ hs₀).contDiffAt.comp (f:=fun s : ℝ => s+t₀) s (by fun_prop)
    have us : ContDiffAt ℝ ∞ u s := (hu _ hs₀).contDiffAt.comp (f:=fun s : ℝ => s+t₀) s (by fun_prop)
    have mass : ContDiff ℝ ∞ (fun x : Four => P.thrust x) := by simp [Plant.thrust,dotProduct,mulVec]; fun_prop
    obtain ⟨pr,dx⟩ := eq _ hs₀
    have dr : HasDerivAt (fun t => (X t).2.1) (R s*hat (w s)) (s+t₀) := dx.snd.fst
    have dw : HasDerivAt (fun t => (X t).2.2)
        (P.inertia⁻¹ *ᵥ (P.moment *ᵥ u s-w s ⨯₃ (P.inertia *ᵥ w s))) (s+t₀) := dx.snd.snd
    exact ⟨pr,xs.snd.fst,mass.contDiffAt.comp s us,dr.comp_add_const s t₀,dw.comp_add_const s t₀⟩
  obtain ⟨S,shared,reg,rankS⟩ := perturb_rotation P R (N+2) (by omega) (a.mono fun _ h => h.1)
    (a.mono fun _ h => h.2.1)
  have baseRs := a.self_of_nhds.2.1
  have baseMs := a.self_of_nhds.2.2.1
  have newRs := reg.self_of_nhds.2
  obtain ⟨ow,ou⟩ := original_rotors P R w u (a.mono fun _ h => h.1) (a.mono fun _ h => h.2.2.2.1)
    (a.mono fun _ h => h.2.2.2.2)
  have er := angular_equations P S m (reg.mono fun _ h => h.2) (reg.mono fun _ h => h.1)
  obtain ⟨L,ht,hpv,hrw,ur⟩ := realize_rotation P t₀ base.val.state.1.1 base.val.state.1.2 S (omegaPath S)
    (rotorPath P m S) ((reg.and a).mono fun _ h => rotor_smooth P h.2.2.2.1 h.1.2) (reg.mono fun _ h => h.1) er.1 er.2
  have oldcenter : (R 0,w 0)=base.val.state.2 := by simp only [R,w,zero_add,t₀,hx]
  have w0 : omegaPath S 0=w 0 := (omega_congr (n:=0) (shared.lower (by omega)) newRs baseRs).value.trans ow.self_of_nhds
  have state : L.x 0=base.val.state := Prod.ext hpv ((hrw 0).trans ((Prod.ext shared.value w0).trans oldcenter))
  have co : JetEq N (rotorPath P m S) (rotorPath P m R) := rotor_congr P (shared.lower (by omega)) baseMs newRs baseRs
  have raw (k : ℕ) (hk : k≤N) : iteratedDeriv k L.u 0=base.val.rotor k := by
    rw [ur,co k hk,(ou.iteratedDeriv k).self_of_nhds]
    simpa only [u,iteratedDeriv_comp_add_const,zero_add,t₀] using hrot k
  refine ⟨L,Eq.trans ?_ hbase,rankS _ (fun i => ?_)⟩
  · change ((L.time+0,L.x 0),fun k : Fin (N+1) => iteratedDeriv k L.u 0) = _
    rw [ht,add_zero,state]; exact Prod.ext rfl (funext fun k => raw k.val (by omega))
  · rw [L.axis_taylor]; apply congrArg timeTaylor; funext t
    rw [hrw]

/-- Every original jet and every requested finite raw actuator prefix, including order zero,
admit another original jet of full physical axis rank and a genuine M3 flat chart. -/
theorem full_axis_same_prefix (P : Plant) (j : MotionJet) (N : ℕ) :
    ∃ z : MotionJet, motionPrefix N z.val=motionPrefix N j.val ∧ axisRank P z=6 ∧ FlatAt P z := by
  obtain ⟨L,eq,hr⟩ := full_axis_path P j N
  exact ⟨L.center,eq,hr,M3.axis_flat P L.center hr⟩

end RigidBodyFlatness.M6
