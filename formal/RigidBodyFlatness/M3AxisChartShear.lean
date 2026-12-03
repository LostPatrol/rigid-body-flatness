/- Explicit two-sided completion of the two slope equations with the physical spin as spare signal.
The six-state right inverse comes from actual (possibly nonconsecutive) axis columns, round9 §3. -/
module
public import RigidBodyFlatness.M3CompletionRightInverse
public import RigidBodyFlatness.M3Physical
import Mathlib.Tactic

@[expose] public section
noncomputable section
open Matrix

namespace RigidBodyFlatness.M3.AxisChart

variable {R : Type*}

/-- Order the two horizontal positions first and the selected nonzero axis coordinate last. -/
abbrev Triple (R : Type*) := R × (R × R)

/-- Write the ordered three scalar coordinates back into physical Cartesian slots. -/
def assemble (i : Fin 3) (q : Triple R) : Fin 3 → R := i.insertNth q.2.2 ![q.1,q.2.1]

/-- Read a physical Cartesian vector in slope-coordinate order. -/
def unpack (i : Fin 3) (z : Fin 3 → R) : Triple R :=
  (z (i.succAbove 0), z (i.succAbove 1), z i)

@[simp] theorem unpack_assemble (i : Fin 3) (q : Triple R) : unpack i (assemble i q) = q := by
  simp [unpack, assemble]

@[simp] theorem assemble_unpack (i : Fin 3) (z : Fin 3 → R) : assemble i (unpack i z) = z := by
  funext k
  refine i.succAboveCases ?_ (fun l => ?_) k
  · simp [assemble, unpack]
  · fin_cases l <;> simp [assemble, unpack]

variable [CommRing R] [Algebra ℝ R]

/-- One horizontal constraint `D²x − f D²h` is additive at fixed axis slope. -/
def row (D : Derivation ℝ R R) (f : R) : R × R →+ R where
  toFun z := D (D z.1) - f * D (D z.2)
  map_zero' := by simp
  map_add' _ _ := by simp [mul_add]; abel

/-- The two equations share only the height coordinate. -/
def equations (D : Derivation ℝ R R) (f : Fin 2 → R) : Triple R →+ R × R where
  toFun z := (row D (f 0) (z.1,z.2.2), row D (f 1) z.2)
  map_zero' := by simp [row]
  map_add' _ _ := by apply Prod.ext <;> simp [row,mul_add] <;> abel

/-- The translation state is the direct sum of inertial position and velocity. -/
abbrev StateSlot := Fin 3 ⊕ Fin 3

/-- Actual double-integrator drift on the six Cartesian translation variables. -/
def drift (R : Type*) [CommRing R] : Matrix StateSlot StateSlot R := fromBlocks 0 1 0 0

/-- The scalar-input column from the raw thrust axis. -/
def input (b : Fin 3 → R) : Matrix StateSlot Unit R := fun s _ => s.elim (fun _ => 0) b

/-- Selected matrix of actual six-state columns, with no consecutiveness restriction. -/
def pivot (D : Derivation ℝ R R) (b : Fin 3 → R) (s : StateSlot → ℕ) :=
  M3Completion.pickedMatrix D (drift R) (input b) (fun i => (s i, ()))

/-- Insert two independent forcings into the horizontal acceleration slots only. -/
def load (i : Fin 3) (v : R × R) : StateSlot → R :=
  Sum.elim (fun _ => 0) (i.insertNth 0 ![v.1, v.2])

/-- The position part of the original six-state right inverse. -/
def right (D : Derivation ℝ R R) (b : Fin 3 → R) (s : StateSlot → ℕ) (i : Fin 3)
    (w : R × R) : Triple R :=
  let z := M3Completion.rightInverse D (drift R) (input b) (fun t => (s t, ())) (load i w)
  unpack i (fun l => z.1 (.inl l))

omit [Algebra ℝ R] in
theorem drift_pos (z : StateSlot → R) (k : Fin 3) :
    ((drift R) *ᵥ z) (.inl k) = z (.inr k) := by
  simp [drift, mulVec, dotProduct, Fintype.sum_sum_type, Matrix.one_apply]

omit [Algebra ℝ R] in
theorem drift_vel (z : StateSlot → R) (k : Fin 3) :
    ((drift R) *ᵥ z) (.inr k) = 0 := by
  simp [drift, mulVec, dotProduct, Fintype.sum_sum_type]

/-- The returned three positions solve both horizontal acceleration equations simultaneously.
The sole algebraic relation is the definition of the two slopes of the retained axis. -/
theorem right_spec (D : Derivation ℝ R R) (b : Fin 3 → R) (s : StateSlot → ℕ) (i : Fin 3)
    (ok : IsUnit (pivot D b s).det) (f : Fin 2 → R) (hb : ∀ l, b (i.succAbove l) = f l * b i)
    (w : R × R) : equations D f (right D b s i w) = w := by
  let z := M3Completion.rightInverse D (drift R) (input b) (fun t => (s t, ())) (load i w)
  have hz : M3Completion.plantOperator D (drift R) (input b) z = load i w :=
    M3Completion.rightInverse_spec D _ _ _ ok _
  have hp (k : Fin 3) : D (z.1 (.inl k)) = z.1 (.inr k) := by
    have h := congrFun hz (.inl k)
    change D (z.1 (.inl k)) - ((drift R) *ᵥ z.1) (.inl k) - (input b *ᵥ z.2) (.inl k) = 0 at h
    rw [drift_pos] at h
    simpa [input, mulVec, dotProduct, sub_eq_zero] using h
  have hv (k : Fin 3) : D (D (z.1 (.inl k))) - b k * z.2 () = (i.insertNth 0 ![w.1,w.2] : Fin 3 → R) k := by
    rw [hp]
    have h := congrFun hz (.inr k)
    change D (z.1 (.inr k)) - ((drift R) *ᵥ z.1) (.inr k) - (input b *ᵥ z.2) (.inr k) = _ at h
    rw [drift_vel] at h
    simpa [input, load, mulVec, dotProduct] using h
  have h0 := hv i
  simp only [Fin.insertNth_apply_same] at h0
  have hh (l : Fin 2) : D (D (z.1 (.inl (i.succAbove l)))) -
      f l * D (D (z.1 (.inl i))) = ![w.1,w.2] l := by
    have h := hv (i.succAbove l)
    rw [hb, Fin.insertNth_apply_succAbove] at h
    linear_combination h - (f l) * h0
  exact Prod.ext (hh 0) (hh 1)

/-- The first shear stores spin in the first equation. Its unused first position supplies
the spare scalar for the second shear, which leaves two free physical output signals. -/
def encode (r : R × R → Triple R) (forcing : R → R × R) (p : Triple R) (spin : R) : R × R :=
  let x := p - r (forcing spin) + r (spin,0)
  x.2 + (r (0,x.1)).2

/-- Decode in reverse order: the second equation first recovers the missing first position,
the first equation then recovers spin, and only then is the spin-dependent forcing restored. -/
def decode (D : Derivation ℝ R R) (f : Fin 2 → R) (r : R × R → Triple R)
    (forcing : R → R × R) (y : R × R) : Triple R × R :=
  let a := row D (f 1) y
  let x : Triple R := (a, y - (r (0,a)).2)
  let spin := (equations D f x).1
  (x - r (spin,0) + r (forcing spin),spin)

/-- All arbitrary output pairs satisfy the two forced translation equations after decoding. -/
theorem decode_solves (D : Derivation ℝ R R) (f : Fin 2 → R) (r : R × R → Triple R)
    (hr : ∀ w, equations D f (r w) = w) (forcing : R → R × R) (y : R × R) :
    equations D f (decode D f r forcing y).1 = forcing (decode D f r forcing y).2 := by
  let a := row D (f 1) y
  let x : Triple R := (a, y - (r (0,a)).2)
  have hz : (equations D f x).2 = 0 := by
    change row D (f 1) (y - (r (0,a)).2) = 0
    have hs : row D (f 1) (r (0,a)).2 = a := congrArg Prod.snd (hr (0,a))
    rw [map_sub, hs]; exact sub_self _
  let χ := (equations D f x).1
  have he : equations D f x = (χ,0) := Prod.ext rfl hz
  change equations D f (x - r (χ,0) + r (forcing χ)) = forcing χ
  rw [map_add,map_sub,he,hr,hr,sub_self,zero_add]

/-- Decoding followed by reading the two outputs is the identity. -/
theorem encode_decode (D : Derivation ℝ R R) (f : Fin 2 → R) (r : R × R → Triple R)
    (forcing : R → R × R) (y : R × R) :
    let p := decode D f r forcing y
    encode r forcing p.1 p.2 = y := by
  simp [decode, encode, add_sub_cancel_right]

/-- Reading both outputs from an actual solution, then decoding, recovers all positions and spin. -/
theorem decode_encode (D : Derivation ℝ R R) (f : Fin 2 → R) (r : R × R → Triple R)
    (hr : ∀ w, equations D f (r w) = w) (forcing : R → R × R) (p : Triple R) (spin : R)
    (hp : equations D f p = forcing spin) :
    decode D f r forcing (encode r forcing p spin) = (p,spin) := by
  let x := p - r (forcing spin) + r (spin,0)
  let y := x.2 + (r (0,x.1)).2
  have hx : equations D f x = (spin,0) := by
    dsimp only [x]; rw [map_add,map_sub,hp,hr,hr,sub_self,zero_add]
  have he : row D (f 1) y = x.1 := by
    have h1 : row D (f 1) x.2 = 0 := congrArg Prod.snd hx
    have h2 : row D (f 1) (r (0,x.1)).2 = x.1 := congrArg Prod.snd (hr (0,x.1))
    rw [show y = _ from rfl,map_add,h1,h2,zero_add]
  have hy : (x.1,y-(r (0,x.1)).2) = x := by simp [y]
  change decode D f r forcing y = _
  simp only [decode, he, hy, hx]
  simp [x]

end RigidBodyFlatness.M3.AxisChart
