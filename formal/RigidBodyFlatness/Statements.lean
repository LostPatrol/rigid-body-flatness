/- Concrete formal-rank and design tests, and the three candidate propositions from round9. -/
module
public import RigidBodyFlatness.FlatChart

@[expose] public section
noncomputable section
open scoped Matrix.Norms.Elementwise

namespace RigidBodyFlatness

/-- Translational variation (δp, δv) and right-trivialized angular variation (ξ, δω). -/
abbrev Variation := (V3 × V3) × (V3 × V3)

/-- Linearization at fixed raw input, using δR = R hat(ξ) and ξ' = δω − ω × ξ. -/
def Plant.varDrift (P : Plant) (x : State) (u : Four) (v : Variation) : Variation :=
  let R := x.2.1
  let w := x.2.2
  let ξ := v.2.1
  let dw := v.2.2
  ((v.1.2, P.mass⁻¹ • R.mulVec (crossProduct ξ (P.force.mulVec u))),
   (dw - crossProduct w ξ,
    (P.inertia⁻¹).mulVec (-(crossProduct dw (P.inertia.mulVec w)) - crossProduct w (P.inertia.mulVec dw))))

/-- Four original input directions in the twelve-state variational equation. -/
def Plant.varInput (P : Plant) (x : State) (du : Four) : Variation :=
  ((0, P.mass⁻¹ • x.2.1.mulVec (P.force.mulVec du)), (0, (P.inertia⁻¹).mulVec (P.moment.mulVec du)))

/-- One raw-input column of the full time-varying controllability recurrence (A−D). -/
def varColumn (P : Plant) (i : Fin 4) : (k : ℕ) → MotionLevel k → Variation
  | 0, z => P.varInput z.1.2 (Pi.single i 1)
  | k + 1, z =>
    let c := varColumn P i k
    P.varDrift z.1.2 (z.2 0) (c (z.1, fun l => z.2 l.castSucc)) - plantD P k c z

/-- Full formal rank is span of all columns in the twelve physical tangent coordinates. -/
def FullFormalRank (P : Plant) (j : MotionJet) : Prop :=
  Submodule.span ℝ (Set.range fun a : ℕ × Fin 4 => varColumn P a.2 a.1 (motionPrefix a.1 j.val)) = ⊤

/-- Axis columns with the manuscript's scalar-input translation drift and physical time derivative. -/
def axisColumn (P : Plant) : (k : ℕ) → MotionLevel k → V3 × V3
  | 0, z => (0, z.1.2.2.1.mulVec P.axis)
  | k + 1, z =>
    let c := axisColumn P k
    let previous := c (z.1, fun l => z.2 l.castSucc)
    (previous.2, 0) - plantD P k c z

/-- Formal axis rank r of eq:columns, with no chosen truncation. -/
def axisRank (P : Plant) (j : MotionJet) : ℕ :=
  Module.finrank ℝ (Submodule.span ℝ (Set.range fun k => axisColumn P k (motionPrefix k j.val)))

/-- The fixed linear thrust measurement is nonzero at some finite Taylor order. -/
def FiniteThrustOrder (P : Plant) (j : MotionJet) : Prop := ∃ k, P.thrust (j.val.rotor k) ≠ 0

/-- Candidate type of thm:parallel, including both equivalences in eq:flat-locus. -/
def ParallelStatement : Prop := ∀ (P : Plant) (j : MotionJet), P.coupling = 0 →
  (FlatAt P j ↔ FullFormalRank P j) ∧ (FullFormalRank P j ↔ axisRank P j = 6 ∨ FiniteThrustOrder P j)

/-- Mass second moment S_J in eq:phys. -/
def Plant.massMoment (P : Plant) : Mat3 := (P.inertia.trace / 2) • (1 : Mat3) - P.inertia

/-- The ordered in-plane principal moments use orthonormal eigenvectors in im(S_J).
In the rank-two branch these two vectors form a basis, including repeated moments. -/
def Plant.PlaneMoments (P : Plant) (lo hi : ℝ) : Prop :=
  0 < lo ∧ lo ≤ hi ∧ ∃ v w : V3, v ∈ Set.range P.massMoment.mulVec ∧ w ∈ Set.range P.massMoment.mulVec ∧
    dotProduct v v = 1 ∧ dotProduct w w = 1 ∧ dotProduct v w = 0 ∧
    P.inertia.mulVec v = lo • v ∧ P.inertia.mulVec w = hi • w

/-- All conditions in eq:geometric, with the sign tested against the prescribed thrust. -/
def Geometric (P : Plant) (μ : ℝ) : Prop :=
  P.massMoment.rank = 2 ∧ P.axis ∈ Set.range P.massMoment.mulVec ∧
    (∃ lo hi, P.PlaneMoments lo hi ∧ dotProduct P.axis (P.inertia.mulVec P.axis) ≤ 2 * lo * hi / (lo + hi)) ∧
    ∃ β : ℝ, P.mass⁻¹ • (P.coupling * P.inertia) = β • hat P.axis ∧ β * μ < 0

/-- Signed reference thrust is evaluated only at the center, using the original rotor value. -/
def centerThrust (P : Plant) (j : MotionJet) : ℝ := P.thrust (j.val.rotor 0)

/-- The pointwise guarantee can use a different flat chart at each jet. -/
def Guarantee (P : Plant) (μ : ℝ) : Prop := ∀ j : MotionJet, centerThrust P j = μ → FlatAt P j

/-- Candidate type of thm:positive, with the analytic failure witness and both structural corollaries. -/
def SignedThrustStatement : Prop := ∀ P : Plant, P.massMoment.PosSemidef →
  (∀ μ : ℝ, μ ≠ 0 → (Guarantee P μ ↔ P.force.rank = 1 ∨ Geometric P μ) ∧
    (¬ (P.force.rank = 1 ∨ Geometric P μ) →
      ∃ j : MotionJet, centerThrust P j = μ ∧ AnalyticAtJet P j ∧ ¬ FlatAt P j)) ∧
  (P.massMoment.PosDef → ∀ μ : ℝ, μ ≠ 0 → (Guarantee P μ ↔ P.force.rank = 1)) ∧
  (∀ pos neg : ℝ, 0 < pos → neg < 0 → ((Guarantee P pos ∧ Guarantee P neg) ↔ P.force.rank = 1))

/-- Supremum of the pointwise minima on the flat part of the given signed thrust slice. -/
def worstOrder (P : Plant) (μ : ℝ) : WithTop ℕ :=
  ⨆ j : {j : MotionJet // FlatAt P j ∧ centerThrust P j = μ}, qMin P j.val

/-- Local unboundedness quantifies every open cylinder and finite bound with exactly equal center thrust. -/
def LocallyUnbounded (P : Plant) (j : MotionJet) : Prop :=
  ∀ U : Cylinder MotionLevel, U.onMotion j.val → ∀ n : ℕ, ∃ z : MotionJet,
    U.onMotion z.val ∧ FlatAt P z ∧ centerThrust P z = centerThrust P j ∧ (n : WithTop ℕ) < qMin P z

/-- Candidate type of cor:order. The neighborhood assertion needs only the baseline positive inertia. -/
def OptimalOrderStatement : Prop := by
  classical
  exact (∀ P : Plant, P.massMoment.PosSemidef → ∀ μ : ℝ, μ ≠ 0 →
      worstOrder P μ = if P.force.rank = 1 then 4 else if Geometric P μ then 5 else ⊤) ∧
    (∀ (P : Plant) (j : MotionJet), ¬ FullFormalRank P j → LocallyUnbounded P j)

end RigidBodyFlatness
