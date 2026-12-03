/- Local, time-preserving two-sided differential charts and their complete inverse order. -/
module
public import RigidBodyFlatness.Model

@[expose] public section
noncomputable section
open scoped Matrix.Norms.Elementwise ContDiff

namespace RigidBodyFlatness

/-- An open cylinder depends on a finite prefix. Its depth is independent of both map orders. -/
structure Cylinder (level : ℕ → Type) [∀ n, TopologicalSpace (level n)] where
  depth : ℕ
  base : Set (level depth)
  isOpen_base : IsOpen base

/-- Membership on the free-output side imposes no equations on further derivatives. -/
def Cylinder.onOutput (U : Cylinder FreeLevel) (y : OutputJet) : Prop :=
  freePrefix U.depth y ∈ U.base

/-- On the plant side the ambient open cylinder is restricted to physical rotations. -/
def Cylinder.onMotion (U : Cylinder MotionLevel) (j : MotionData) : Prop :=
  motionPrefix U.depth j ∈ U.base

/-- Finite representatives of the four outputs and the entire state-and-rotor reconstruction. -/
structure ChartMaps where
  source : Cylinder MotionLevel
  target : Cylinder FreeLevel
  forwardLevel : ℕ
  inverseLevel : ℕ
  forward : MotionLevel forwardLevel → Four
  inverse : FreeLevel inverseLevel → State × Four

/-- Prolong the forward map with the original plant derivative; time is preserved exactly. -/
def ChartMaps.toOutput (M : ChartMaps) (P : Plant) (j : MotionData) : OutputJet :=
  (j.time, fun k => plantIter P M.forwardLevel M.forward k (motionPrefix (M.forwardLevel + k) j))

/-- The inverse jet carries the state and the total derivatives of the recovered raw rotors. -/
def ChartMaps.toMotion (M : ChartMaps) (y : OutputJet) : MotionData where
  time := y.1
  state := (M.inverse (freePrefix M.inverseLevel y)).1
  rotor k := freeIter M.inverseLevel (fun z => (M.inverse z).2) k
    (freePrefix (M.inverseLevel + k) y)

/-- A Lie--Bäcklund chart at a physical jet. Smoothness on the plant is given by a local
ambient extension; the vector field differentiates it only along the rotation manifold. -/
structure FlatChart (P : Plant) (j : MotionJet) extends ChartMaps where
  at_reference : source.onMotion j.val
  forward_smooth : ∀ z : MotionJet, source.onMotion z.val →
    ContDiffAt ℝ ∞ forward (motionPrefix forwardLevel z.val)
  inverse_smooth : ∀ y, target.onOutput y → ContDiffAt ℝ ∞ inverse (freePrefix inverseLevel y)
  forward_into : ∀ z : MotionJet, source.onMotion z.val → target.onOutput (toChartMaps.toOutput P z.val)
  inverse_into : ∀ y, target.onOutput y → source.onMotion (toChartMaps.toMotion y)
  physical : ∀ y, target.onOutput y → ProperRotation (toChartMaps.toMotion y).state.2.1
  dynamics : ∀ y, target.onOutput y →
    freeD inverseLevel (fun z => (inverse z).1) (freePrefix (inverseLevel + 1) y) =
      P.rhs (toChartMaps.toMotion y).state ((toChartMaps.toMotion y).rotor 0)
  recover_motion : ∀ z : MotionJet, source.onMotion z.val →
    toChartMaps.toMotion (toChartMaps.toOutput P z.val) = z.val
  recover_output : ∀ y, target.onOutput y → toChartMaps.toOutput P (toChartMaps.toMotion y) = y

/-- Local flatness at the specified physical jet. -/
def FlatAt (P : Plant) (j : MotionJet) : Prop := Nonempty (FlatChart P j)

/-- Order on the whole inverse domain counts p, v, R, ω and the four original inputs.
A chosen representative can have unused arguments. -/
def FlatChart.CompleteOrderLE {P : Plant} {j : MotionJet} (C : FlatChart P j) (q : ℕ) : Prop :=
  ∃ g : FreeLevel q → State × Four, ∀ y, C.target.onOutput y →
    ContDiffAt ℝ ∞ g (freePrefix q y) ∧ g (freePrefix q y) = C.inverse (freePrefix C.inverseLevel y)

/-- The displayed arity always provides a finite upper bound for the complete inverse order. -/
theorem FlatChart.completeOrderLE_inverseLevel {P : Plant} {j : MotionJet} (C : FlatChart P j) :
    C.CompleteOrderLE C.inverseLevel :=
  ⟨C.inverse, fun y hy => ⟨C.inverse_smooth y hy, rfl⟩⟩

/-- The minimum uses all chart domains through j. The value off the flat locus is ∞. -/
def qMin (P : Plant) (j : MotionJet) : WithTop ℕ :=
  by classical exact if h : ∃ q, ∃ C : FlatChart P j, C.CompleteOrderLE q then ↑(Nat.find h) else ⊤

/-- At a flat jet some chart realizes qMin, and every complete inverse order bounds it below. -/
theorem qMin_spec {P : Plant} {j : MotionJet} (h : FlatAt P j) :
    ∃ (q : ℕ) (C : FlatChart P j), qMin P j = (q : WithTop ℕ) ∧ C.CompleteOrderLE q ∧
      ∀ (k : ℕ) (D : FlatChart P j), D.CompleteOrderLE k → q ≤ k := by
  classical
  obtain ⟨chart⟩ := h
  have ex : ∃ q, ∃ C : FlatChart P j, C.CompleteOrderLE q :=
    ⟨chart.inverseLevel, chart, chart.completeOrderLE_inverseLevel⟩
  obtain ⟨C, hC⟩ := Nat.find_spec ex
  exact ⟨Nat.find ex, C, by simp [qMin, ex], hC, fun k D hk => Nat.find_min' ex ⟨D, hk⟩⟩

/-- On a neighborhood of the given output jet the configuration factors smoothly through J². -/
def FlatChart.ConfigThroughTwoAt {P : Plant} {j : MotionJet} (C : FlatChart P j) (y : OutputJet) : Prop :=
  ∃ (V : Cylinder FreeLevel) (g : FreeLevel 2 → V3 × Mat3), V.onOutput y ∧
    ∀ z, V.onOutput z → C.target.onOutput z ∧ ContDiffAt ℝ ∞ g (freePrefix 2 z) ∧
      g (freePrefix 2 z) = ((C.toChartMaps.toMotion z).state.1.1, (C.toChartMaps.toMotion z).state.2.1)

/-- The first implication of §6.1, proved by `OrderBridge.orderFour_configuration`. -/
def OrderFourConfigurationStatement : Prop :=
  ∀ (P : Plant) (j : MotionJet) (C : FlatChart P j), C.CompleteOrderLE 4 →
    ∀ y, C.target.onOutput y → C.ConfigThroughTwoAt y

end RigidBodyFlatness
