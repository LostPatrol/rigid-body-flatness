/- The full-axis branch on the actual twelve-state plant, including arbitrary force/torque coupling. -/
module
public import RigidBodyFlatness.M3AxisChartPivot
public import RigidBodyFlatness.M3AxisChartNatural
public import RigidBodyFlatness.M3AttitudeSource
public import RigidBodyFlatness.M3HeightChartSource
import all RigidBodyFlatness.AttitudePatch
import Mathlib.Tactic

@[expose] public section
noncomputable section
open Filter Matrix
open scoped Topology ContDiff Matrix.Norms.Elementwise
namespace RigidBodyFlatness.M3.AxisChart
open HeightChart (sourceSlope sourcePos sourceVel sourceSpin)

variable {J B : Type*} [TopologicalSpace J] [NormedAddCommGroup B] [NormedSpace ℝ B]
  {G : Geometry J B} {x₀ : J}

/-- Affine translational acceleration contributed by gravity and the full moment coupling. -/
def offset (P : Plant) (r : Mat3) (τ : V3) : V3 :=
  P.gravity + P.mass⁻¹ • (r *ᵥ (P.coupling *ᵥ τ))

/-- The affine acceleration stays finite and smooth under arbitrary finite attitude signals. -/
def offsetSignal (P : Plant) (r : Signal G x₀ Mat3) (τ : Signal G x₀ V3) : Signal G x₀ V3 :=
  (r.prod τ).map (fun x => offset P x.1 x.2) (.of_forall fun _ => by
    apply contDiffAt_pi.mpr; intro k; simp [offset,mulVec,dotProduct]; fun_prop)

/-- Quotient along the retained axis in both horizontal slots. -/
def horizontal {R : Type*} [CommRing R] (i : Fin 3) (f : Fin 2 → R) (z : Fin 3 → R) : R × R :=
  (z (i.succAbove 0) - f 0 * z i, z (i.succAbove 1) - f 1 * z i)

/-- Projecting the physical force removes the scalar signed thrust for every raw rotor vector. -/
theorem horizontal_acceleration (P : Plant) (i : Fin 3) (x : State) (u : Four)
    (h : (x.2.1 *ᵥ P.axis) i ≠ 0) :
    horizontal i (slopes i (x.2.1 *ᵥ P.axis)) (P.rhs x u).1.2 =
      horizontal i (slopes i (x.2.1 *ᵥ P.axis)) (offset P x.2.1 (P.moment *ᵥ u)) := by
  let b := x.2.1 *ᵥ P.axis
  have he (l : Fin 2) : b (i.succAbove l) = slopes i b l * b i := by
    change _ = _ / _ * _; exact (div_mul_cancel₀ _ h).symm
  rw [acceleration_split]
  have hrow (l : Fin 2) : (P.gravity + P.thrust u • b + P.mass⁻¹ • (x.2.1 *ᵥ (P.coupling *ᵥ (P.moment *ᵥ u)))) (i.succAbove l) -
      slopes i b l * (P.gravity + P.thrust u • b + P.mass⁻¹ • (x.2.1 *ᵥ (P.coupling *ᵥ (P.moment *ᵥ u)))) i =
      offset P x.2.1 (P.moment *ᵥ u) (i.succAbove l) - slopes i b l * offset P x.2.1 (P.moment *ᵥ u) i := by
    simp only [offset,Pi.add_apply,Pi.smul_apply,smul_eq_mul]; rw [he]; ring
  exact Prod.ext (hrow 0) (hrow 1)

/-- Direct source signal for the actual raw allocated moment. -/
def sourceMoment (P : Plant) (j : MotionJet) : Signal (plantGeometry P) j V3 :=
  ⟨0,fun q => P.moment *ᵥ (q.2 0),.of_forall fun _ => by
    apply contDiffAt_pi.mpr; intro k; simp [mulVec,dotProduct]; fun_prop⟩

/-- The visible affine forcing is computed on the actual original state and its four rotor inputs. -/
def sourceOffset (P : Plant) (j : MotionJet) : Signal (plantGeometry P) j V3 :=
  offsetSignal P (AttitudeObs.plantRotation P j) (sourceMoment P j)

/-- Both projected physical position equations, as identities of finite smooth observables. -/
theorem source_equations (P : Plant) (j : MotionJet) (i : Fin 3)
    (hi : (j.val.state.2.1 *ᵥ P.axis) i ≠ 0) :
    equations ((plantGeometry P).D j) (sourceSlope P j i hi) (unpack i (sourcePos P j)) =
      horizontal i (sourceSlope P j i hi) (sourceOffset P j).coord := by
  have hrow (l : Fin 2) :
      (plantGeometry P).D j ((plantGeometry P).D j (sourcePos P j (i.succAbove l))) -
        sourceSlope P j i hi l * (plantGeometry P).D j ((plantGeometry P).D j (sourcePos P j i)) =
      (sourceOffset P j).coord (i.succAbove l) - sourceSlope P j i hi l * (sourceOffset P j).coord i := by
    simp only [HeightChart.D_sourcePos,HeightChart.D_sourceVel]
    apply Subtype.ext; apply Germ.coe_eq.mpr
    filter_upwards [HeightChart.source_axis_near P j i hi] with x hx
    let b := x.val.state.2.1 *ᵥ P.axis
    let u := x.val.rotor 0
    let a := (P.rhs x.val.state u).1.2
    let g := offset P x.val.state.2.1 (P.moment *ᵥ u)
    change (a (i.succAbove l) - P.gravity (i.succAbove l) + P.gravity (i.succAbove l)) -
      slopes i b l * (a i - P.gravity i + P.gravity i) = g (i.succAbove l) - slopes i b l * g i
    simp only [sub_add_cancel]
    have h := horizontal_acceleration P i x.val.state u hx
    fin_cases l
    · exact congrArg Prod.fst h
    · exact congrArg Prod.snd h
  exact Prod.ext (hrow 0) (hrow 1)

/-- Observable multiplication by a slope recovers its physical horizontal axis component. -/
theorem source_axis_relation (P : Plant) (j : MotionJet) (i : Fin 3)
    (hi : (j.val.state.2.1 *ᵥ P.axis) i ≠ 0) (l : Fin 2) :
    bodyAxisObs P j (i.succAbove l) = sourceSlope P j i hi l * bodyAxisObs P j i := by
  apply Subtype.ext; apply Germ.coe_eq.mpr
  filter_upwards [HeightChart.source_axis_near P j i hi] with x hx
  exact (div_mul_cancel₀ _ hx).symm

/-- The forward ring coordinates retain both slopes and encode two independent horizontal outputs. -/
def four {R : Type*} (f : Fin 2 → R) (y : R × R) : Fin 4 → R := ![f 0, f 1, y.1, y.2]

/-- Retained slopes of any vector of four output coordinates. -/
def visible {R : Type*} (y : Fin 4 → R) : Fin 2 → R := ![y 0,y 1]

/-- The two remaining arbitrary output coordinates. -/
def hidden {R : Type*} (y : Fin 4 → R) : R × R := (y 2,y 3)

@[simp] theorem visible_four {R : Type*} (f : Fin 2 → R) (y : R × R) : visible (four f y) = f := by
  funext l; fin_cases l <;> rfl

@[simp] theorem hidden_four {R : Type*} (f : Fin 2 → R) (y : R × R) : hidden (four f y) = y := rfl

@[simp] theorem four_visible_hidden {R : Type*} (y : Fin 4 → R) : four (visible y) (hidden y) = y := by
  funext l; fin_cases l <;> rfl

/-- Four concrete forward observables in the original rotor coordinates. -/
def sourceFour (P : Plant) (j : MotionJet) (i : Fin 3) (hi : (j.val.state.2.1 *ᵥ P.axis) i ≠ 0)
    (s : StateSlot → ℕ) (A : M2.AttitudePatch P.axis j.val.state.2.1) : Fin 4 → SourceObs P j :=
  let f := sourceSlope P j i hi
  let r := right ((plantGeometry P).D j) (bodyAxisObs P j) s i
  four f (encode r (fun _ => horizontal i f (sourceOffset P j).coord)
    (unpack i (sourcePos P j)) (sourceSpin P j A))

/-- Physical source recovery of all three positions and spin before reconstructing the rotor allocation. -/
theorem recover_source (P : Plant) (j : MotionJet) (i : Fin 3) (hi : (j.val.state.2.1 *ᵥ P.axis) i ≠ 0)
    (s : StateSlot → ℕ) (ok : IsUnit (pivot ((plantGeometry P).D j) (bodyAxisObs P j) s).det)
    (A : M2.AttitudePatch P.axis j.val.state.2.1) :
    let f := sourceSlope P j i hi
    let r := right ((plantGeometry P).D j) (bodyAxisObs P j) s i
    decode ((plantGeometry P).D j) f r (fun _ => horizontal i f (sourceOffset P j).coord)
      (hidden (sourceFour P j i hi s A)) = (unpack i (sourcePos P j),sourceSpin P j A) :=
  decode_encode _ _ _ (right_spec _ _ _ _ ok _ (source_axis_relation P j i hi))
    _ _ _ (source_equations P j i hi)

end RigidBodyFlatness.M3.AxisChart
