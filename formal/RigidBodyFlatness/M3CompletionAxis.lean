/- Full physical axis rank at arbitrary coupling supplies S1's actual finite smooth germ equivalence. -/
module
public import RigidBodyFlatness.M3CompletionGerm
public import RigidBodyFlatness.M3AxisChartPivot
import Mathlib.Tactic

@[expose] public section
noncomputable section
open Matrix
open scoped Matrix.Norms.Elementwise
namespace RigidBodyFlatness.M3Completion

variable {R n μ : Type*} [CommRing R] [Algebra ℝ R] [Fintype n] [Fintype μ]

/-- Largest derivative order actually selected in a finite family of individual input columns. -/
def selectedDepth (s : n ↪ ℕ × μ) : ℕ := Finset.univ.sup (fun j => (s j).1)

/-- Place the selected scalar columns into the decreasing-order companion prefix.
Different input components at one order and gaps between orders are both allowed. -/
def reversedSelection (s : n ↪ ℕ × μ) : n ↪ Slot (selectedDepth s) μ where
  toFun i := (⟨selectedDepth s - (s i).1,by omega⟩,(s i).2)
  inj' := by
    intro i j h
    have hi : (s i).1 ≤ selectedDepth s := Finset.le_sup (f:=fun k => (s k).1) (Finset.mem_univ i)
    have hj : (s j).1 ≤ selectedDepth s := Finset.le_sup (f:=fun k => (s k).1) (Finset.mem_univ j)
    have h1 : selectedDepth s - (s i).1 = selectedDepth s - (s j).1 :=
      congrArg (fun q : Slot (selectedDepth s) μ => q.1.val) h
    exact s.injective (Prod.ext (by omega) (congrArg (fun q : Slot (selectedDepth s) μ => q.2) h))

omit [Fintype μ] in
/-- The embedded minor preserves every entry of the selected physical matrix. -/
theorem reversedSelection_matrix (D : Derivation ℝ R R) (A : Matrix n n R) (B : Matrix n μ R)
    (s : n ↪ ℕ × μ) :
    (chainMatrix D A B (selectedDepth s)).submatrix id (reversedSelection s) = pickedMatrix D A B s := by
  ext i j
  have hj : (s j).1 ≤ selectedDepth s := Finset.le_sup (f:=fun k => (s k).1) (Finset.mem_univ j)
  change columns D A B (selectedDepth s - (selectedDepth s - (s j).1)) i (s j).2 =
    columns D A B (s j).1 i (s j).2
  rw [show selectedDepth s - (selectedDepth s - (s j).1) = (s j).1 by omega]

end RigidBodyFlatness.M3Completion

namespace RigidBodyFlatness.M3.AxisChart
open M3Completion

/-- At any physical reference of full axis rank, the original six-dimensional translation
with arbitrary finite spin-dependent affine forcing is completed in both directions.
The plant, including its torque-force coupling, is unrestricted. -/
def fullAxisCompletion (P : Plant) (j : MotionJet) (hr : axisRank P j = 6)
    (f : SourceObs P j → StateSlot → SourceObs P j) :
    {p : ((StateSlot → SourceObs P j) × (Unit → SourceObs P j)) × SourceObs P j //
      plantOperator ((plantGeometry P).D j) (drift _) (input (bodyAxisObs P j)) p.1 = f p.2} ≃
      (Unit → SourceObs P j) × SourceObs P j := by
  classical
  let s := (exists_unit_pivot P j hr).choose
  let e : StateSlot ↪ ℕ × Unit := ⟨fun i => (s i,()),fun _ _ h => s.injective (congrArg Prod.fst h)⟩
  have he := (exists_unit_pivot P j hr).choose_spec
  change IsUnit (pickedMatrix ((plantGeometry P).D j) (drift _) (input (bodyAxisObs P j)) e).det at he
  apply completionGerm (plantGeometry P) j (ContinuousLinearMap.fst ℝ ℝ State) (fun _ => rfl)
    (drift _) (input (bodyAxisObs P j)) (selectedDepth e) (reversedSelection e) _ f
  rw [reversedSelection_matrix]
  exact (he.map ((plantGeometry P).eval j)).ne_zero

end RigidBodyFlatness.M3.AxisChart
