/- Extend finite state, rotor, and output identities to both infinite-jet chart identities. -/
module
public import RigidBodyFlatness.FlatChart
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Prod

@[expose] public section
noncomputable section

open Filter Set
open scoped Topology ContDiff Matrix.Norms.Elementwise

namespace RigidBodyFlatness

/-- The unmodified polynomial Newton--Euler field is smooth in state and raw rotor forces. -/
theorem Plant.contDiff_rhs (P : Plant) :
    ContDiff ℝ ∞ (fun z : State × Four => P.rhs z.1 z.2) := by
  have hHat : ContDiff ℝ ∞ (fun z : State × Four => hat z.1.2.2) := by
    apply contDiff_pi.mpr
    intro i
    apply contDiff_pi.mpr
    intro k
    fin_cases i <;> fin_cases k <;> simp [hat] <;> fun_prop
  have hCross : ContDiff ℝ ∞ (fun z : State × Four =>
      crossProduct z.1.2.2 (P.inertia.mulVec z.1.2.2)) := by
    apply contDiff_pi.mpr
    intro i
    fin_cases i <;> simp [cross_apply, Matrix.mulVec, dotProduct] <;> fun_prop
  unfold Plant.rhs
  refine ContDiff.prodMk (ContDiff.prodMk (by fun_prop) ?_) (ContDiff.prodMk ?_ ?_)
  · apply contDiff_pi.mpr
    intro i
    simp only [Pi.add_apply, Pi.smul_apply, Matrix.mulVec, dotProduct]
    fun_prop
  · apply contDiff_pi.mpr
    intro i
    apply contDiff_pi.mpr
    intro k
    simp only [Matrix.mul_apply]
    fun_prop
  · apply contDiff_pi.mpr
    intro i
    simp only [Matrix.mulVec, dotProduct, Pi.sub_apply]
    fun_prop

namespace Prolongation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Every iterated free derivative remains smooth at the corresponding prolonged jet. -/
theorem smooth_freeIter (n : ℕ) (f : FreeLevel n → E) (y : OutputJet)
    (hf : ContDiffAt ℝ ∞ f (freePrefix n y)) (k : ℕ) :
    ContDiffAt ℝ ∞ (freeIter n f k) (freePrefix (n + k) y) := by
  induction k with
  | zero => exact hf
  | succ k ih =>
    let tr : FreeLevel (n + k + 1) → FreeLevel (n + k) :=
      fun z => (z.1, fun i => z.2 i.castSucc)
    have ht : ContDiff ℝ ∞ tr := by unfold tr; fun_prop
    have hd := ih.fderiv_right (m := ∞) (by simp)
    exact (hd.comp (f := tr) _ ht.contDiffAt).clm_apply (by fun_prop)

/-- Every iterated plant derivative remains smooth at its prolonged jet. -/
theorem smooth_plantIter (P : Plant) (n : ℕ) (f : MotionLevel n → E) (j : MotionData)
    (hf : ContDiffAt ℝ ∞ f (motionPrefix n j)) (k : ℕ) :
    ContDiffAt ℝ ∞ (plantIter P n f k) (motionPrefix (n + k) j) := by
  induction k with
  | zero => exact hf
  | succ k ih =>
    let tr : MotionLevel (n + k + 1) → MotionLevel (n + k) :=
      fun z => (z.1, fun i => z.2 i.castSucc)
    have ht : ContDiff ℝ ∞ tr := by unfold tr; fun_prop
    have hd := ih.fderiv_right (m := ∞) (by simp)
    have hrhs : ContDiff ℝ ∞ (fun z : MotionLevel (n + k + 1) => P.rhs z.1.2 (z.2 0)) :=
      P.contDiff_rhs.comp (f := fun z : MotionLevel (n + k + 1) => (z.1.2, z.2 0)) (by fun_prop)
    exact (hd.comp (f := tr) _ ht.contDiffAt).clm_apply
      ((contDiffAt_const.prodMk hrhs.contDiffAt).prodMk (by fun_prop))

/-- A curve through an output jet with its physical-time tangent in every coordinate. -/
structure FreeCurveAt (γ : ℝ → OutputJet) (y : OutputJet) : Prop where
  center : γ 0 = y
  time : HasDerivAt (fun s => (γ s).1) 1 0
  output : ∀ k, HasDerivAt (fun s => (γ s).2 k) (y.2 (k + 1)) 0

/-- A curve through a motion jet with the original Newton--Euler tangent and shifted raw inputs. -/
structure PlantCurveAt (P : Plant) (γ : ℝ → MotionData) (j : MotionData) : Prop where
  center : γ 0 = j
  time : HasDerivAt (fun s => (γ s).time) 1 0
  state : HasDerivAt (fun s => (γ s).state) (P.rhs j.state (j.rotor 0)) 0
  rotor : ∀ k, HasDerivAt (fun s => (γ s).rotor k) (j.rotor (k + 1)) 0

/-- Pulling back a finite free observable differentiates it by the genuine free total derivative. -/
theorem FreeCurveAt.deriv {γ y} (h : FreeCurveAt γ y) (n : ℕ) (f : FreeLevel n → E)
    (hf : DifferentiableAt ℝ f (freePrefix n y)) :
    HasDerivAt (fun s => f (freePrefix n (γ s))) (freeD n f (freePrefix (n + 1) y)) 0 := by
  have hp : HasDerivAt (fun s => freePrefix n (γ s)) (1, fun i => y.2 (i.val + 1)) 0 :=
    h.time.prodMk (hasDerivAt_pi.mpr fun i => h.output i.val)
  exact hf.hasFDerivAt.comp_hasDerivAt_of_eq 0 hp (congrArg (freePrefix n) h.center.symm)

/-- A finite plant observable differentiates by the original vector field on such a curve. -/
theorem PlantCurveAt.deriv {P γ j} (h : PlantCurveAt P γ j) (n : ℕ) (f : MotionLevel n → E)
    (hf : DifferentiableAt ℝ f (motionPrefix n j)) :
    HasDerivAt (fun s => f (motionPrefix n (γ s)))
      (plantD P n f (motionPrefix (n + 1) j)) 0 := by
  have hp : HasDerivAt (fun s => motionPrefix n (γ s))
      ((1, P.rhs j.state (j.rotor 0)), fun i => j.rotor (i.val + 1)) 0 :=
    (h.time.prodMk h.state).prodMk (hasDerivAt_pi.mpr fun i => h.rotor i.val)
  exact hf.hasFDerivAt.comp_hasDerivAt_of_eq 0 hp (congrArg (motionPrefix n) h.center.symm)

/-- Smooth finite output substitution carries plant Cartan tangents to free Cartan tangents. -/
theorem PlantCurveAt.toOutput {P γ j} (h : PlantCurveAt P γ j) (M : ChartMaps)
    (hs : ContDiffAt ℝ ∞ M.forward (motionPrefix M.forwardLevel j)) :
    FreeCurveAt (fun s => M.toOutput P (γ s)) (M.toOutput P j) where
  center := congrArg (M.toOutput P) h.center
  time := h.time
  output k := h.deriv _ (plantIter P M.forwardLevel M.forward k)
    ((smooth_plantIter P _ _ j hs k).differentiableAt (by simp))

/-- Smooth inverse substitution carries the free Cartan tangent to the plant if its recovered
state satisfies the one original differential equation. Raw inputs are prolonged by definition. -/
theorem FreeCurveAt.toMotion {γ y} (h : FreeCurveAt γ y) (P : Plant) (M : ChartMaps)
    (hs : ContDiffAt ℝ ∞ M.inverse (freePrefix M.inverseLevel y))
    (hd : freeD M.inverseLevel (fun z => (M.inverse z).1) (freePrefix (M.inverseLevel + 1) y) =
      P.rhs (M.toMotion y).state ((M.toMotion y).rotor 0)) :
    PlantCurveAt P (fun s => M.toMotion (γ s)) (M.toMotion y) where
  center := congrArg M.toMotion h.center
  time := h.time
  state := hd ▸ h.deriv _ _ (hs.fst.differentiableAt (by simp))
  rotor k := h.deriv _ (freeIter M.inverseLevel (fun z => (M.inverse z).2) k)
    ((smooth_freeIter _ _ y hs.snd k).differentiableAt (by simp))

/-- The source curve stays in any finite open cylinder containing its center, near zero. -/
theorem PlantCurveAt.onMotion {P γ j} (h : PlantCurveAt P γ j) (U : Cylinder MotionLevel)
    (hj : U.onMotion j) : ∀ᶠ s in 𝓝 0, U.onMotion (γ s) := by
  have hp : HasDerivAt (fun s => motionPrefix U.depth (γ s))
      ((1, P.rhs j.state (j.rotor 0)), fun i => j.rotor (i.val + 1)) 0 :=
    (h.time.prodMk h.state).prodMk (hasDerivAt_pi.mpr fun i => h.rotor i.val)
  apply hp.continuousAt.tendsto.eventually (U.isOpen_base.mem_nhds ?_)
  rw [h.center]
  exact hj

/-- The free curve stays in any finite open cylinder containing its center, near zero. -/
theorem FreeCurveAt.onOutput {γ y} (h : FreeCurveAt γ y) (U : Cylinder FreeLevel)
    (hy : U.onOutput y) : ∀ᶠ s in 𝓝 0, U.onOutput (γ s) := by
  have hp : HasDerivAt (fun s => freePrefix U.depth (γ s))
      (1, fun i => y.2 (i.val + 1)) 0 :=
    h.time.prodMk (hasDerivAt_pi.mpr fun i => h.output i.val)
  apply hp.continuousAt.tendsto.eventually (U.isOpen_base.mem_nhds ?_)
  rw [h.center]
  exact hy

/-- Differentiate an identity on physical source jets along a physical curve with the plant
tangent. The forward and inverse observables may have unrelated finite orders. -/
theorem PlantCurveAt.freeD_pullback {P γ j} (h : PlantCurveAt P γ j) (M : ChartMaps)
    (hphys : ∀ᶠ s in 𝓝 0, ProperRotation (γ s).state.2.1) (hj : M.source.onMotion j)
    (hfor : ContDiffAt ℝ ∞ M.forward (motionPrefix M.forwardLevel j))
    {n m : ℕ} (f : FreeLevel n → E) (g : MotionLevel m → E)
    (hf : DifferentiableAt ℝ f (freePrefix n (M.toOutput P j)))
    (hg : DifferentiableAt ℝ g (motionPrefix m j))
    (he : ∀ z : MotionJet, M.source.onMotion z.val →
      f (freePrefix n (M.toOutput P z.val)) = g (motionPrefix m z.val)) :
    freeD n f (freePrefix (n + 1) (M.toOutput P j)) =
      plantD P m g (motionPrefix (m + 1) j) := by
  refine ((h.toOutput M hfor).deriv n f hf).unique ((h.deriv m g hg).congr_of_eventuallyEq ?_)
  filter_upwards [hphys, h.onMotion M.source hj] with s hp hs
  exact he ⟨γ s, hp⟩ hs

/-- A line in free jet coordinates, with the physical-time Cartan vector as its tangent. -/
def freeProbe (y : OutputJet) (s : ℝ) : OutputJet :=
  (y.1 + s, fun k => y.2 k + s • y.2 (k + 1))

/-- Every unrestricted output jet admits the affine Cartan probe. -/
theorem freeProbe_curve (y : OutputJet) : FreeCurveAt (freeProbe y) y where
  center := by simp [freeProbe]
  time := by
    apply (hasDerivAt_const_add_iff y.1).2
    exact hasDerivAt_id _
  output k := by
    apply (hasDerivAt_const_add_iff (y.2 k)).2
    simpa only [id_eq, one_smul] using! (hasDerivAt_id (0 : ℝ)).smul_const (y.2 (k + 1))

end Prolongation

/-- Finite chart checks. Each equality of maps below tests only finitely many derivatives,
independently of the open-cylinder depths. The two base identities concern state plus raw
input and the current output value, respectively. -/
structure ChartMaps.FiniteChecks (M : ChartMaps) (P : Plant) (j : MotionJet) : Prop where
  at_reference : M.source.onMotion j.val
  forward_smooth : ∀ z : MotionJet, M.source.onMotion z.val →
    ContDiffAt ℝ ∞ M.forward (motionPrefix M.forwardLevel z.val)
  inverse_smooth : ∀ y, M.target.onOutput y →
    ContDiffAt ℝ ∞ M.inverse (freePrefix M.inverseLevel y)
  forward_into : ∀ z : MotionJet, M.source.onMotion z.val → M.target.onOutput (M.toOutput P z.val)
  inverse_into : ∀ y, M.target.onOutput y → M.source.onMotion (M.toMotion y)
  physical : ∀ y, M.target.onOutput y → ProperRotation (M.toMotion y).state.2.1
  dynamics : ∀ y, M.target.onOutput y →
    freeD M.inverseLevel (fun z => (M.inverse z).1) (freePrefix (M.inverseLevel + 1) y) =
      P.rhs (M.toMotion y).state ((M.toMotion y).rotor 0)
  motion_zero : ∀ z : MotionJet, M.source.onMotion z.val →
    M.inverse (freePrefix M.inverseLevel (M.toOutput P z.val)) = (z.val.state, z.val.rotor 0)
  output_zero : ∀ y, M.target.onOutput y →
    M.forward (motionPrefix M.forwardLevel (M.toMotion y)) = y.2 0

namespace Prolongation

/-- A physical test curve uses the reconstructed state along the free probe. Its raw rotor
coordinates move with the original shift, including all data beyond the zeroth input. -/
private def sourceProbe (P : Plant) (M : ChartMaps) (z : MotionData) (s : ℝ) : MotionData where
  time := z.time + s
  state := (M.toMotion (freeProbe (M.toOutput P z) s)).state
  rotor k := z.rotor k + s • z.rotor (k + 1)

/-- Equality of the raw time, state, and rotor history determines a motion jet. -/
private theorem motion_ext {x y : MotionData} (ht : x.time = y.time) (hs : x.state = y.state)
    (hu : ∀ k, x.rotor k = y.rotor k) : x = y := by
  cases x
  cases y
  congr
  exact funext hu

/-- At a physical source point the finite checks produce a physical plant tangent probe. -/
private theorem sourceProbe_curve {P M j} (D : ChartMaps.FiniteChecks M P j)
    (z : MotionJet) (hz : M.source.onMotion z.val) :
    PlantCurveAt P (sourceProbe P M z.val) z.val ∧
    ∀ᶠ s in 𝓝 0, ProperRotation (sourceProbe P M z.val s).state.2.1 := by
  let y := M.toOutput P z.val
  have hy := D.forward_into z hz
  have hstate : (M.toMotion y).state = z.val.state := congrArg Prod.fst (D.motion_zero z hz)
  have hrot : (M.toMotion y).rotor 0 = z.val.rotor 0 := congrArg Prod.snd (D.motion_zero z hz)
  have fp := freeProbe_curve y
  have mp := fp.toMotion P M (D.inverse_smooth y hy) (D.dynamics y hy)
  constructor
  · refine ⟨?_, fp.time, ?_, ?_⟩
    · apply motion_ext
      · simp [sourceProbe]
      · change (M.toMotion (freeProbe y 0)).state = _
        rw [fp.center]
        exact hstate
      · intro k; simp [sourceProbe]
    · change HasDerivAt (fun s => (M.toMotion (freeProbe y s)).state)
        (P.rhs z.val.state (z.val.rotor 0)) 0
      simpa only [hstate, hrot] using mp.state
    · intro k
      apply (hasDerivAt_const_add_iff (z.val.rotor k)).2
      simpa only [id_eq, one_smul] using! (hasDerivAt_id (0 : ℝ)).smul_const (z.val.rotor (k + 1))
  · exact (fp.onOutput M.target hy).mono fun s h => D.physical _ h

/-- The raw rotor recovery at order zero propagates to every rotor derivative. -/
theorem recover_motion {P M j} (D : ChartMaps.FiniteChecks M P j) :
    ∀ z : MotionJet, M.source.onMotion z.val → M.toMotion (M.toOutput P z.val) = z.val := by
  have hu (k : ℕ) : ∀ z : MotionJet, M.source.onMotion z.val →
      (M.toMotion (M.toOutput P z.val)).rotor k = z.val.rotor k := by
    induction k with
    | zero => exact fun z hz => congrArg Prod.snd (D.motion_zero z hz)
    | succ k ih =>
      intro z hz
      obtain ⟨probe, hp⟩ := sourceProbe_curve D z hz
      have hy := D.forward_into z hz
      have back := (probe.toOutput M (D.forward_smooth z hz)).toMotion P M
        (D.inverse_smooth _ hy) (D.dynamics _ hy)
      refine (back.rotor k).unique ((probe.rotor k).congr_of_eventuallyEq ?_)
      filter_upwards [hp, probe.onMotion M.source hz] with s hphys hsrc
      exact ih ⟨_, hphys⟩ hsrc
  exact fun z hz => motion_ext rfl (congrArg Prod.fst (D.motion_zero z hz)) (fun k => hu k z hz)

/-- Recovery of the current unrestricted outputs propagates to their whole free jet. -/
theorem recover_output {P M j} (D : ChartMaps.FiniteChecks M P j) :
    ∀ y, M.target.onOutput y → M.toOutput P (M.toMotion y) = y := by
  have hout (k : ℕ) : ∀ y, M.target.onOutput y → (M.toOutput P (M.toMotion y)).2 k = y.2 k := by
    induction k with
    | zero => exact D.output_zero
    | succ k ih =>
      intro y hy
      have fp := freeProbe_curve y
      have mp := fp.toMotion P M (D.inverse_smooth _ hy) (D.dynamics _ hy)
      have back := mp.toOutput M (D.forward_smooth ⟨_, D.physical y hy⟩ (D.inverse_into y hy))
      refine (back.output k).unique ((fp.output k).congr_of_eventuallyEq ?_)
      exact (fp.onOutput M.target hy).mono fun s hs => ih _ hs
  exact fun y hy => Prod.ext rfl (funext fun k => hout k y hy)

end Prolongation

/-- Construct a time-preserving M1 flat chart from finite-order checks of the two actual maps. -/
def ChartMaps.prolongFlatChart (M : ChartMaps) {P : Plant} {j : MotionJet}
    (D : M.FiniteChecks P j) : FlatChart P j where
  toChartMaps := M
  at_reference := D.at_reference
  forward_smooth := D.forward_smooth
  inverse_smooth := D.inverse_smooth
  forward_into := D.forward_into
  inverse_into := D.inverse_into
  physical := D.physical
  dynamics := D.dynamics
  recover_motion := Prolongation.recover_motion D
  recover_output := Prolongation.recover_output D

end RigidBodyFlatness
