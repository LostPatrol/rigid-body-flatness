/- Raw rigid-body dynamics and finite jet prolongations for the round9 manuscript. -/
module
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

@[expose] public section
open scoped Matrix.Norms.Elementwise

noncomputable section

namespace RigidBodyFlatness

/-- Inertial or body components in an oriented orthonormal three-frame. -/
abbrev V3 := Fin 3 → ℝ
/-- The four signed rotor forces, or one derivative of the four free outputs. -/
abbrev Four := Fin 4 → ℝ
/-- Ambient coordinates for a rotation or a body tensor. -/
abbrev Mat3 := Matrix (Fin 3) (Fin 3) ℝ
/-- A fixed three-by-four force or moment allocation. -/
abbrev Allocation := Matrix (Fin 3) (Fin 4) ℝ
/-- Ambient state ordered as ((position, velocity), (attitude, body angular velocity)). -/
abbrev State := (V3 × V3) × (Mat3 × V3)

/-- The skew matrix acting by left cross product. -/
def hat (w : V3) : Mat3 :=
  !![0, -w 2, w 1; w 2, 0, -w 0; -w 1, w 0, 0]

/-- Physical attitudes in the ambient nine matrix coordinates. -/
def ProperRotation (R : Mat3) : Prop := R.transpose * R = 1 ∧ R.det = 1

/-- Raw allocation assumptions and the choice of orientation of the torque kernel. -/
structure Plant where
  mass : ℝ
  mass_pos : 0 < mass
  gravity : V3
  inertia : Mat3
  inertia_pos : inertia.PosDef
  force : Allocation
  moment : Allocation
  moment_rank : moment.rank = 3
  wrench_injective : Function.Injective (fun u : Four => (force.mulVec u, moment.mulVec u))
  kernelDirection : Four
  kernel_ne : kernelDirection ≠ 0
  kernel_moment : moment.mulVec kernelDirection = 0

/-- Oriented unit thrust axis, normalized with the Euclidean scalar product. -/
def Plant.axis (P : Plant) : V3 :=
  let f := P.force.mulVec P.kernelDirection
  (Real.sqrt (dotProduct f f))⁻¹ • f

/-- Reference thrust is a measurement of the original rotors in physical units. -/
def Plant.thrust (P : Plant) (u : Four) : ℝ := dotProduct P.axis (P.force.mulVec u) / P.mass

/-- Raw-allocation expression for C in eq:raw-allocation. -/
def Plant.coupling (P : Plant) : Mat3 :=
  let projection : Mat3 := 1 - Matrix.vecMulVec P.axis P.axis
  projection * P.force * P.moment.transpose * (P.moment * P.moment.transpose)⁻¹

/-- Original Newton--Euler vector field, with the four raw actuator inputs. -/
def Plant.rhs (P : Plant) (x : State) (u : Four) : State :=
  let R := x.2.1
  let w := x.2.2
  ((x.1.2, P.gravity + P.mass⁻¹ • R.mulVec (P.force.mulVec u)),
   (R * hat w, (P.inertia⁻¹).mulVec (P.moment.mulVec u - crossProduct w (P.inertia.mulVec w))))

/-- An ambient motion jet stores derivative values (no factorials) of the raw rotors. -/
structure MotionData where
  time : ℝ
  state : State
  rotor : ℕ → Four

/-- A reference jet has a twelve-dimensional physical state; state derivatives follow the ODE. -/
abbrev MotionJet := {j : MotionData // ProperRotation j.state.2.1}

/-- Free outputs have no differential constraints. The sequence starts with the value of y. -/
abbrev OutputJet := ℝ × (ℕ → Four)
/-- Output data through derivative n, with explicit physical time. -/
abbrev FreeLevel (n : ℕ) := ℝ × (Fin (n + 1) → Four)
/-- Plant state, physical time, and raw rotor data through derivative n. -/
abbrev MotionLevel (n : ℕ) := (ℝ × State) × (Fin (n + 1) → Four)

/-- Project the free jet to its finite prefix. -/
def freePrefix (n : ℕ) (y : OutputJet) : FreeLevel n := (y.1, fun i => y.2 i.val)

/-- Project the plant jet to its finite prefix. -/
def motionPrefix (n : ℕ) (j : MotionData) : MotionLevel n :=
  ((j.time, j.state), fun i => j.rotor i.val)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Physical-time total derivative, including the independent next output derivative. -/
def freeD (n : ℕ) (f : FreeLevel n → E) (z : FreeLevel (n + 1)) : E :=
  fderiv ℝ f (z.1, fun i => z.2 i.castSucc) (1, fun i => z.2 i.succ)

/-- Physical-time total derivative on the original plant, using its vector field. -/
def plantD (P : Plant) (n : ℕ) (f : MotionLevel n → E) (z : MotionLevel (n + 1)) : E :=
  fderiv ℝ f (z.1, fun i => z.2 i.castSucc)
    ((1, P.rhs z.1.2 (z.2 0)), fun i => z.2 i.succ)

/-- Repeated total differentiation of an output-jet observable. -/
def freeIter (n : ℕ) (f : FreeLevel n → E) : (k : ℕ) → FreeLevel (n + k) → E
  | 0 => f
  | k + 1 => freeD (n + k) (freeIter n f k)

/-- Repeated total differentiation of a motion observable along the unmodified plant. -/
def plantIter (P : Plant) (n : ℕ) (f : MotionLevel n → E) : (k : ℕ) → MotionLevel (n + k) → E
  | 0 => f
  | k + 1 => plantD P (n + k) (plantIter P n f k)

/-- A genuine analytic motion on a neighborhood with the stated initial state and input Taylor data. -/
def AnalyticAtJet (P : Plant) (j : MotionJet) : Prop :=
  ∃ (I : Set ℝ) (x : ℝ → State) (u : ℝ → Four), IsOpen I ∧ j.val.time ∈ I ∧
    AnalyticOnNhd ℝ x I ∧ AnalyticOnNhd ℝ u I ∧ x j.val.time = j.val.state ∧
    (∀ k, iteratedDeriv k u j.val.time = j.val.rotor k) ∧
    ∀ t ∈ I, ProperRotation (x t).2.1 ∧ HasDerivAt x (P.rhs (x t) (u t)) t

end RigidBodyFlatness
