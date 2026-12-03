/- Assemble finite signal representatives into the original chart and test the two substitutions locally. -/
module
public import RigidBodyFlatness.M3SignalPull
public import RigidBodyFlatness.M3LocalChart
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace RigidBodyFlatness.M3
open Filter Set Prolongation
open scoped ContDiff Topology Matrix.Norms.Elementwise
variable {P : Plant} {j : MotionJet}

/-- The unconstrained coordinate cylinder used before restricting to a common pair of neighborhoods. -/
def allCylinder (L : ℕ → Type) [∀ n, TopologicalSpace (L n)] : Cylinder L := ⟨0,univ,isOpen_univ⟩

/-- The prolonged four output signals already determine their reference free jet independently of any inverse. -/
def outputSignalJet (F : Signal (plantGeometry P) j Four) (z : MotionJet) : OutputJet :=
  (z.val.time,fun k => plantIter P F.level F.rep k (motionPrefix (F.level+k) z.val))

/-- Use the chosen finite representatives as both maps of the original four-output chart. -/
def signalMaps (F : Signal (plantGeometry P) j Four)
    (X : Signal freeGeometry (outputSignalJet F j) (State × Four)) : ChartMaps :=
  ⟨allCylinder _,allCylinder _,F.level,X.level,F.rep,X.rep⟩

/-- The actual forward prolongation supplies the pullback before choosing the inverse chart. -/
theorem outputSignalContact (F : Signal (plantGeometry P) j Four) :
    ContactMap (plantGeometry P) freeGeometry j (outputSignalJet F j) (outputSignalJet F) := by
  let X : Signal freeGeometry (outputSignalJet F j) (State × Four) :=
    ⟨0,fun _ => 0,.of_forall fun _ => contDiffAt_const⟩
  exact forwardContact (signalMaps F X) P j F.smooth

/-- The four current input values of either geometry are independent finite coordinate signals. -/
def currentInput {J B : Type*} [TopologicalSpace J] [NormedAddCommGroup B] [NormedSpace ℝ B]
    (G : Geometry J B) (j : J) : Signal G j Four :=
  ⟨0,fun q => q.2 0,.of_forall fun _ => by fun_prop⟩

/-- Substituting the forward output recovers the four signals used to define it. -/
theorem outputSignalContact_coords (F : Signal (plantGeometry P) j Four) (i : Fin 4) :
    (outputSignalContact F).pull ((currentInput freeGeometry (outputSignalJet F j)).coord i) = F.coord i :=
  rfl

/-- Forming a pair and taking its actual total derivative commutes up to equality of germs. -/
theorem Signal.dt_prod {J B V W : Type*} [TopologicalSpace J] [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {G : Geometry J B} {j : J} (s : Signal G j V) (t : Signal G j W) :
    (s.prod t).dt.val =ᶠ[𝓝 j] fun x => (s.dt.val x,t.dt.val x) := by
  filter_upwards [(s.prod t).probe_deriv,s.probe_deriv,t.probe_deriv] with x h ds dt
  exact h.unique (ds.prodMk dt)

/-- A nearby state/input recovery of a pair of finite signals gives all raw input derivatives at the center. -/
theorem center_motion_of_signals (F : Signal (plantGeometry P) j Four)
    (X : Signal freeGeometry (outputSignalJet F j) (State × Four))
    (hs : ∀ᶠ z : MotionJet in 𝓝 j, X.val (outputSignalJet F z) = (z.val.state,z.val.rotor 0)) :
    (signalMaps F X).toMotion (outputSignalJet F j) = j.val :=
  center_motion_of_recovery (signalMaps F X) P j (F.smooth.and hs) X.smooth

/-- The derivative of the state projection recovers the exact differential equation in FlatChart. -/
theorem signal_stateD (F : Signal (plantGeometry P) j Four)
    (X : Signal freeGeometry (outputSignalJet F j) (State × Four)) :
    ∀ᶠ y in 𝓝 (outputSignalJet F j),
      freeD X.level (fun q => (X.rep q).1) (freePrefix (X.level+1) y) = (X.dt.val y).1 := by
  filter_upwards [X.smooth,X.probe_deriv] with y hs hx
  exact ((freeProbe_curve y).deriv X.level (fun q => (X.rep q).1)
    (hs.fst.differentiableAt (by simp))).unique hx.fst

/-- A contact inverse for the recovered motion after verifying source recovery and physical dynamics. -/
theorem inverseSignalContact (F : Signal (plantGeometry P) j Four)
    (X : Signal freeGeometry (outputSignalJet F j) (State × Four))
    (hs : ∀ᶠ z : MotionJet in 𝓝 j, X.val (outputSignalJet F z) = (z.val.state,z.val.rotor 0))
    (hp : ∀ᶠ y in 𝓝 (outputSignalJet F j), ProperRotation (X.val y).1.2.1)
    (hd : ∀ᶠ y in 𝓝 (outputSignalJet F j), (X.dt.val y).1 = P.rhs (X.val y).1 (X.val y).2) :
    ContactMap freeGeometry (plantGeometry P) (outputSignalJet F j) j
      (fun y => physicalize j ((signalMaps F X).toMotion y)) :=
  inverseContact (signalMaps F X) P j _ (center_motion_of_signals F X hs) X.smooth hp
    (Filter.EventuallyEq.trans (signal_stateD F X) hd)

/-- On a free neighborhood the inverse's physicalized value has the given finite reconstructed state and input. -/
theorem inverseSignal_value (F : Signal (plantGeometry P) j Four)
    (X : Signal freeGeometry (outputSignalJet F j) (State × Four))
    (hp : ∀ᶠ y in 𝓝 (outputSignalJet F j), ProperRotation (X.val y).1.2.1) :
    ∀ᶠ y in 𝓝 (outputSignalJet F j),
      let z := physicalize j ((signalMaps F X).toMotion y)
      (z.val.state,z.val.rotor 0) = X.val y := by
  filter_upwards [hp] with y hy
  dsimp only
  rw [physicalize_val j (z := (signalMaps F X).toMotion y) hy]
  rfl

/-- Source recovery, the free state equation, proper rotation and free zeroth-order recovery
on neighborhoods certify a physical chart with both infinite identities on finite open cylinders. -/
theorem flat_of_signals (F : Signal (plantGeometry P) j Four)
    (X : Signal freeGeometry (outputSignalJet F j) (State × Four))
    (hs : ∀ᶠ z : MotionJet in 𝓝 j, X.val (outputSignalJet F z) = (z.val.state,z.val.rotor 0))
    (hp : ∀ᶠ y in 𝓝 (outputSignalJet F j), ProperRotation (X.val y).1.2.1)
    (hd : ∀ᶠ y in 𝓝 (outputSignalJet F j), (X.dt.val y).1 = P.rhs (X.val y).1 (X.val y).2)
    (ht : ∀ᶠ y in 𝓝 (outputSignalJet F j),
      F.val (physicalize j ((signalMaps F X).toMotion y)) = y.2 0) : FlatAt P j := by
  apply flat_of_local_maps (signalMaps F X) P j (F.smooth.and hs)
  filter_upwards [X.smooth,hp,signal_stateD F X,hd,ht] with y hx hy hder hode hty
  refine ⟨hx,hy,hder.trans hode,?_⟩
  change F.rep (motionPrefix F.level (physicalize j ((signalMaps F X).toMotion y)).val) = y.2 0 at hty
  rwa [physicalize_val j (z := (signalMaps F X).toMotion y) hy] at hty

end RigidBodyFlatness.M3
