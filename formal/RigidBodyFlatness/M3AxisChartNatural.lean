/- Both axis-chart shears commute with finite differential substitutions, including the pivot inverse. -/
module
public import RigidBodyFlatness.M3AxisChartShear
public import RigidBodyFlatness.M3HeightChartNatural
import Mathlib.Tactic

@[expose] public section
noncomputable section
open Matrix
namespace RigidBodyFlatness.M3.AxisChart
variable {R S : Type*} [CommRing R] [CommRing S] [Algebra ℝ R] [Algebra ℝ S]
  (D : Derivation ℝ R R) (E : Derivation ℝ S S) (φ : R →+* S)
  (comm : ∀ a, φ (D a) = E (φ a))

/-- Coefficientwise substitution on the two horizontal coordinates. -/
def onPair : R × R →+ S × S := φ.toAddMonoidHom.prodMap φ.toAddMonoidHom

/-- Coefficientwise substitution on the three ordered inertial coordinates. -/
def onTriple : Triple R →+ Triple S := φ.toAddMonoidHom.prodMap (onPair φ)

omit [Algebra ℝ R] [Algebra ℝ S] in
private theorem drift_map : (drift R).map φ = drift S := by
  ext i j; cases i <;> cases j <;> simp [drift,Matrix.one_apply]

omit [Algebra ℝ R] [Algebra ℝ S] in
private theorem input_map (b : Fin 3 → R) : (input b).map φ = input (φ ∘ b) := by
  ext i u; cases i <;> simp [input]

omit [Algebra ℝ R] [Algebra ℝ S] in
private theorem load_map (i : Fin 3) (w : R × R) : φ ∘ load i w = load i (onPair φ w) := by
  funext k; cases k with
  | inl l => simp [load]
  | inr l =>
    refine i.succAboveCases ?_ (fun h => ?_) l
    · simp [load]
    · fin_cases h <;> simp [load,onPair]

include comm

/-- The same selected nonconsecutive columns are obtained after either physical substitution. -/
theorem pivot_map (b : Fin 3 → R) (s : StateSlot → ℕ) :
    (pivot D b s).map φ = pivot E (φ ∘ b) s :=
  (M3Completion.pickedMatrix_map D E φ comm _ _ _).trans (by rw [drift_map,input_map]; rfl)

/-- The three positions obtained from the actual right inverse commute with substitution. -/
theorem right_map (b : Fin 3 → R) (s : StateSlot → ℕ) (i : Fin 3)
    (ok : IsUnit (pivot D b s).det) (w : R × R) :
    onTriple φ (right D b s i w) = right E (φ ∘ b) s i (onPair φ w) := by
  have h := M3Completion.rightInverse_map D E φ comm (drift R) (input b)
    (fun t => (s t, ())) ok (load i w)
  rw [drift_map,input_map,load_map] at h
  exact congrArg (fun v : (StateSlot → S) × (Unit → S) => unpack i (fun k => v.1 (.inl k))) h

/-- A single slope equation commutes with any differential ring substitution. -/
theorem row_map (f : R) (p : R × R) : φ (row D f p) = row E (φ f) (onPair φ p) := by
  simp [row,onPair,comm]

/-- The simultaneous two-row operator commutes with the same substitution. -/
theorem equations_map (f : Fin 2 → R) (p : Triple R) :
    onPair φ (equations D f p) = equations E (φ ∘ f) (onTriple φ p) :=
  Prod.ext (row_map D E φ comm _ _) (row_map D E φ comm _ _)

/-- The forward affine forcing is needed only at the actual source spin. -/
theorem encode_map (b : Fin 3 → R) (s : StateSlot → ℕ) (i : Fin 3)
    (ok : IsUnit (pivot D b s).det) (g : R × R) (p : Triple R) (χ : R) :
    onPair φ (encode (right D b s i) (fun _ => g) p χ) =
      encode (right E (φ ∘ b) s i) (fun _ => onPair φ g) (onTriple φ p) (φ χ) := by
  let x := p - right D b s i g + right D b s i (χ,0)
  have hx : onTriple φ x = onTriple φ p - right E (φ ∘ b) s i (onPair φ g) +
      right E (φ ∘ b) s i (φ χ,0) := by
    simp [x, right_map D E φ comm _ _ _ ok, onPair]
  change onPair φ (x.2 + (right D b s i (0,x.1)).2) = _
  rw [map_add]
  have h := congrArg Prod.snd (right_map D E φ comm b s i ok (0,x.1))
  change onPair φ (right D b s i (0,x.1)).2 = _ at h
  rw [h]
  have ht : onPair φ (0,x.1) = (0,(onTriple φ x).1) := Prod.ext (map_zero φ) rfl
  rw [ht]
  change (onTriple φ x).2 + _ = _
  rw [hx]; rfl

/-- The inverse reads spin before the attitude-dependent forcing is supplied. -/
def decodedSpin (D : Derivation ℝ R R) (f : Fin 2 → R) (r : R × R → Triple R)
    (y : R × R) : R := (decode D f r (fun _ => 0) y).2

omit comm in
/-- The reconstructed spin is independent of the affine forcing at every output. -/
theorem spin_independent (f : Fin 2 → R) (r : R × R → Triple R) (g : R × R) (y : R × R) :
    (decode D f r (fun _ => g) y).2 = decodedSpin D f r y := rfl

/-- Both reconstructed spin and positions commute with substitution, with actual force values. -/
theorem decode_map (b : Fin 3 → R) (s : StateSlot → ℕ) (i : Fin 3)
    (ok : IsUnit (pivot D b s).det) (f : Fin 2 → R) (g y : R × R) :
    Prod.map (onTriple φ) φ (decode D f (right D b s i) (fun _ => g) y) =
      decode E (φ ∘ f) (right E (φ ∘ b) s i) (fun _ => onPair φ g) (onPair φ y) := by
  let a := row D (f 1) y
  let x : Triple R := (a, y - (right D b s i (0,a)).2)
  let χ := (equations D f x).1
  have ha := row_map D E φ comm (f 1) y
  have hm : onPair φ (0,a) = (0,φ a) := Prod.ext (map_zero φ) rfl
  have hx : onTriple φ x =
      (φ a, onPair φ y - (right E (φ ∘ b) s i (0,φ a)).2) := by
    have h := congrArg Prod.snd (right_map D E φ comm b s i ok (0,a))
    change onPair φ (right D b s i (0,a)).2 = _ at h
    refine Prod.ext ?_ ?_
    · rfl
    · change onPair φ (_ - _) = _; rw [map_sub,h,hm]
  have hχ := congrArg Prod.fst (equations_map D E φ comm f x)
  change φ χ = _ at hχ
  rw [hx] at hχ
  change φ a = _ at ha
  rw [ha] at hχ hx
  have hx0 : onPair φ (χ,0) = (φ χ,0) := Prod.ext rfl (map_zero φ)
  change (onTriple φ (x - right D b s i (χ,0) + right D b s i g), φ χ) = _
  rw [map_add,map_sub,right_map D E φ comm _ _ _ ok,right_map D E φ comm _ _ _ ok,hx0,hx,hχ]
  rfl

end RigidBodyFlatness.M3.AxisChart
