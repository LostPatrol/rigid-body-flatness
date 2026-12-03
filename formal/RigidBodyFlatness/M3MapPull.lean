/- The actual prolonged forward and inverse jet maps act on local observables by differential substitutions. -/
module
public import RigidBodyFlatness.M3Pull
public import RigidBodyFlatness.M3LocalMaps
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace RigidBodyFlatness.M3
open Filter Set Prolongation
open scoped ContDiff Topology Matrix.Norms.Elementwise

/-- Drop higher derivatives when evaluating a list of finite representatives at a common order. -/
def cutLevel {B : Type*} {m n : ℕ} (h : m ≤ n) (x : Level B n) : Level B m :=
  (x.1,fun i => x.2 ⟨i.val,by omega⟩)

/-- Truncation is a smooth finite coordinate projection. -/
theorem smooth_cutLevel {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] {m n : ℕ}
    (h : m ≤ n) : ContDiff ℝ ∞ (cutLevel (B := B) h) := by unfold cutLevel; fun_prop

/-- The chosen plant probe satisfies the original differential equation and all input shifts. -/
theorem plantGeometry_curve (P : Plant) (z : MotionJet) :
    PlantCurveAt P (fun t => ((plantGeometry P).probe z t).val) z.val :=
  Classical.choose_spec (exists_physical_probe P z)

/-- Prolonging the forward representative gives a local finite smooth contact map. -/
theorem forwardContact (M : ChartMaps) (P : Plant) (j : MotionJet)
    (hs : ∀ᶠ z : MotionJet in 𝓝 j, ContDiffAt ℝ ∞ M.forward (motionPrefix M.forwardLevel z.val)) :
    ContactMap (plantGeometry P) freeGeometry j (M.toOutput P j.val) (fun z => M.toOutput P z.val) where
  center := rfl
  tends := (forward_continuousAt M P j hs.self_of_nhds).tendsto
  finite n := by
    let m := M.forwardLevel+n
    let le (i : Fin (n+1)) : M.forwardLevel+i.val ≤ m := by dsimp [m]; omega
    let q : MotionLevel m → FreeLevel n := fun x =>
      (x.1.1,fun i => plantIter P M.forwardLevel M.forward i.val (cutLevel (le i) x))
    refine ⟨m,q,?_,.rfl⟩
    filter_upwards [hs] with z hz
    exact (by fun_prop : ContDiffAt ℝ ∞ (fun x : MotionLevel m => x.1.1) _).prodMk
      (contDiffAt_pi.mpr fun i => (smooth_plantIter P _ _ z.val hz i.val).comp
        (f := cutLevel (le i)) _ (smooth_cutLevel _).contDiffAt)
  tangent n := hs.mono fun z h => by
    have a := (plantGeometry_curve P z).toOutput M h
    exact a.time.prodMk (hasDerivAt_pi.mpr fun i : Fin (n+1) => a.output i.val)

/-- Pull back a free finite observable along the actual output jet of the plant. -/
abbrev forwardPull (M : ChartMaps) (P : Plant) (j : MotionJet)
    (hs : ∀ᶠ z : MotionJet in 𝓝 j, ContDiffAt ℝ ∞ M.forward (motionPrefix M.forwardLevel z.val)) :
    FreeObs (M.toOutput P j.val) →ₐ[ℝ] SourceObs P j := (forwardContact M P j hs).pull

/-- The prolonged output substitution takes each free time derivative to its physical derivative. -/
theorem forwardPull_D (M : ChartMaps) (P : Plant) (j : MotionJet)
    (hs : ∀ᶠ z : MotionJet in 𝓝 j, ContDiffAt ℝ ∞ M.forward (motionPrefix M.forwardLevel z.val))
    (a : FreeObs (M.toOutput P j.val)) :
    forwardPull M P j hs (freeGeometry.D _ a) = (plantGeometry P).D j (forwardPull M P j hs a) :=
  (forwardContact M P j hs).pull_D a

/-- The local inverse prolongation is a contact map whenever its finite reconstructed state obeys
the original plant field and its attitude is proper on the free neighborhood. -/
theorem inverseContact (M : ChartMaps) (P : Plant) (j : MotionJet) (y : OutputJet)
    (he : M.toMotion y = j.val)
    (hs : ∀ᶠ z in 𝓝 y, ContDiffAt ℝ ∞ M.inverse (freePrefix M.inverseLevel z))
    (hp : ∀ᶠ z in 𝓝 y, ProperRotation (M.toMotion z).state.2.1)
    (hd : ∀ᶠ z in 𝓝 y, freeD M.inverseLevel (fun q => (M.inverse q).1) (freePrefix (M.inverseLevel+1) z) =
      P.rhs (M.toMotion z).state ((M.toMotion z).rotor 0)) :
    ContactMap freeGeometry (plantGeometry P) y j (fun z => physicalize j (M.toMotion z)) := by
  have hj : physicalize j (M.toMotion y) = j := Subtype.ext ((physicalize_val j hp.self_of_nhds).trans he)
  have hc := physicalize_tends (j := j) hs.self_of_nhds hp
  rw [hj] at hc
  refine ⟨hj,hc,?_,?_⟩
  · intro n
    let m := M.inverseLevel+n
    let le (i : Fin (n+1)) : M.inverseLevel+i.val ≤ m := by dsimp [m]; omega
    let hle : M.inverseLevel ≤ m := Nat.le_add_right _ _
    let q : FreeLevel m → MotionLevel n := fun x => ((x.1,(M.inverse (cutLevel hle x)).1),
      fun i => freeIter M.inverseLevel (fun u => (M.inverse u).2) i.val (cutLevel (le i) x))
    refine ⟨m,q,?_,hp.mono fun x hx => ?_⟩
    · filter_upwards [hs] with x hx
      apply ContDiffAt.prodMk
      · apply contDiffAt_fst.prodMk
        exact (hx.comp (f := cutLevel hle) (freeGeometry.pref m x) (smooth_cutLevel _).contDiffAt).fst
      · exact contDiffAt_pi.mpr fun i => (smooth_freeIter _ _ x hx.snd i.val).comp
          (f := cutLevel (le i)) _ (smooth_cutLevel _).contDiffAt
    · change motionPrefix n (M.toMotion x) = motionPrefix n (physicalize j (M.toMotion x)).val
      rw [physicalize_val j hx]
  · intro n
    filter_upwards [hs,hp.eventually_nhds,hd] with x hx hp' hdx
    have hp0 := physicalize_val j hp'.self_of_nhds
    have a := (freeProbe_curve x).toMotion P M hx hdx
    have h := (a.time.prodMk a.state).prodMk (hasDerivAt_pi.mpr fun i : Fin (n+1) => a.rotor i.val)
    change HasDerivAt (fun t => motionPrefix n (physicalize j (M.toMotion (freeProbe x t))).val)
      ((1, P.rhs (physicalize j (M.toMotion x)).val.state ((physicalize j (M.toMotion x)).val.rotor 0)),
        fun i => (physicalize j (M.toMotion x)).val.rotor (i.val+1)) 0
    rw [hp0]
    exact h.congr_of_eventuallyEq (((freeGeometry.tends x).eventually hp').mono fun t ht =>
      congrArg (motionPrefix n) (physicalize_val j ht))

/-- Pull back a source observable along the finite reconstructed dynamics on the free side. -/
abbrev inversePull (M : ChartMaps) (P : Plant) (j : MotionJet) (y : OutputJet)
    (he : M.toMotion y = j.val)
    (hs : ∀ᶠ z in 𝓝 y, ContDiffAt ℝ ∞ M.inverse (freePrefix M.inverseLevel z))
    (hp : ∀ᶠ z in 𝓝 y, ProperRotation (M.toMotion z).state.2.1)
    (hd : ∀ᶠ z in 𝓝 y, freeD M.inverseLevel (fun q => (M.inverse q).1) (freePrefix (M.inverseLevel+1) z) =
      P.rhs (M.toMotion z).state ((M.toMotion z).rotor 0)) : SourceObs P j →ₐ[ℝ] FreeObs y :=
  (inverseContact M P j y he hs hp hd).pull

/-- Time differentiation commutes with the reconstructed motion substitution. -/
theorem inversePull_D (M : ChartMaps) (P : Plant) (j : MotionJet) (y : OutputJet)
    (he : M.toMotion y = j.val)
    (hs : ∀ᶠ z in 𝓝 y, ContDiffAt ℝ ∞ M.inverse (freePrefix M.inverseLevel z))
    (hp : ∀ᶠ z in 𝓝 y, ProperRotation (M.toMotion z).state.2.1)
    (hd : ∀ᶠ z in 𝓝 y, freeD M.inverseLevel (fun q => (M.inverse q).1) (freePrefix (M.inverseLevel+1) z) =
      P.rhs (M.toMotion z).state ((M.toMotion z).rotor 0)) (a : SourceObs P j) :
    inversePull M P j y he hs hp hd ((plantGeometry P).D j a) =
      freeGeometry.D y (inversePull M P j y he hs hp hd a) :=
  (inverseContact M P j y he hs hp hd).pull_D a

end RigidBodyFlatness.M3
