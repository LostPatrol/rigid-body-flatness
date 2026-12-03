/- The height shear uses a unit determinant on the ring of actual finite smooth motion germs. -/
module
public import RigidBodyFlatness.M3HeightChartShear
public import RigidBodyFlatness.M3Spaces
import Mathlib.Tactic

@[expose] public section
noncomputable section
open Matrix PowerSeries Filter
open scoped ContDiff Topology Matrix.Norms.Elementwise

namespace RigidBodyFlatness.M3

/-- Every physical Cartan iterate of an observable represented at one finite level is
represented by the corresponding iterate on the original, unmodified Newton--Euler plant. -/
theorem iterate_source_rep (P : Plant) (j : MotionJet) {n : ℕ} (f : MotionLevel n → ℝ)
    (hf : ∀ᶠ z : MotionJet in 𝓝 j, ContDiffAt ℝ ∞ f (motionPrefix n z.val)) (k : ℕ) :
    (((plantGeometry P).D j)^[k] ((plantGeometry P).ofRep j f hf)).val =
      (plantGeometry P).represented j (plantIter P n f k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    change (plantGeometry P).germD j _ = _
    rw [ih]
    exact (plantGeometry P).germD_rep j _ (hf.mono fun z h => Prolongation.smooth_plantIter P n f z.val h k)

/-- Evaluation of each Cartan iterate agrees with the physical Taylor series, including all
high orders for which the original signed thrust can vanish. -/
theorem iterate_source_value (P : Plant) (j : MotionJet) {n : ℕ} (f : MotionLevel n → ℝ)
    (hf : ContDiff ℝ ∞ f) (S : MotionData → Series)
    (hS : IsSourceTaylor P (fun z => f (motionPrefix n z)) S) (k : ℕ) :
    (plantGeometry P).eval j (((plantGeometry P).D j)^[k]
      ((plantGeometry P).ofRep j f (.of_forall fun _ => hf.contDiffAt))) = Height.derivativeAt (S j.val) k := by
  calc
    _ = plantIter P n f k (motionPrefix (n+k) j.val) :=
      congrArg (fun g : Germ (𝓝 j) ℝ => g.value)
        (iterate_source_rep P j f (.of_forall fun _ => hf.contDiffAt) k)
    _ = _ := by
      rw [← (sourceTaylor_is P f hf).unique hS, Height.derivativeAt_eq_factorial_mul_coeff,
        sourceTaylor, coeff_mk]
      exact (mul_div_cancel₀ _ (by exact_mod_cast k.factorial_ne_zero)).symm

namespace HeightChart

variable {R : Type*} [CommRing R] [Algebra ℝ R]

/-- The full list of scalar derivatives in a differential ring at a real evaluation. -/
def Tracks (D : Derivation ℝ R R) (ev : R →+* ℝ) (h : R) (S : Series) : Prop :=
  ∀ k, ev (D^[k] h) = Height.derivativeAt S k

/-- Subtraction, differentiation and zero preserve agreement of all successive evaluations. -/
private theorem tracks_sub {D : Derivation ℝ R R} {ev : R →+* ℝ} {a b : R} {A B : Series}
    (ha : Tracks D ev a A) (hb : Tracks D ev b B) : Tracks D ev (a-b) (A-B) := by
  intro k
  simp only [Height.derivativeAt, iterate_map_sub, map_sub]
  exact congrArg₂ (·-·) (ha k) (hb k)

/-- The differentiated pair agrees to all orders by shifting both lists of derivatives. -/
private theorem tracks_D {D : Derivation ℝ R R} {ev : R →+* ℝ} {a : R} {A : Series}
    (ha : Tracks D ev a A) : Tracks D ev (D a) (derivative A) := fun k => ha (k+1)

/-- Zero has zero Taylor data. -/
private theorem tracks_zero (D : Derivation ℝ R R) (ev : R →+* ℝ) : Tracks D ev 0 0 := by
  intro k; simp [Height.derivativeAt, iterate_map_zero]

/-- The two entries of each selected input column agree with the M1 formal recurrence
to all differential orders, before taking a determinant or specializing at the center. -/
theorem tracks_columns (D : Derivation ℝ R R) (ev : R →+* ℝ) (h : R) (S : Series)
    (hs : Tracks D ev h S) (k : ℕ) :
    Tracks D ev (M3Completion.columns D (drift R) (input h) k 0 ()) (Height.column S k).1 ∧
    Tracks D ev (M3Completion.columns D (drift R) (input h) k 1 ()) (Height.column S k).2 := by
  induction k with
  | zero => exact ⟨tracks_zero D ev,hs⟩
  | succ k ih =>
    simp only [M3Completion.columns, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two,
      drift, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.of_apply,
      M3Completion.dMat, zero_mul, one_mul, zero_add, add_zero, Height.column]
    refine ⟨tracks_sub ih.2 (tracks_D ih.1), ?_⟩
    simpa only [zero_sub, drift] using tracks_sub (tracks_zero D ev) (tracks_D ih.2)

/-- The actual differential-ring determinant evaluates to the M1 consecutive height minor. -/
theorem pivot_value (D : Derivation ℝ R R) (ev : R →+* ℝ) (h : R) (S : Series)
    (hs : Tracks D ev h S) (k : ℕ) : ev (pivot D h k).det = Height.heightMinor S k := by
  have hc := tracks_columns D ev h S hs
  have hm : (pivot D h k).map ev =
      !![constantCoeff (Height.column S k).1, constantCoeff (Height.column S (k+1)).1;
         constantCoeff (Height.column S k).2, constantCoeff (Height.column S (k+1)).2] := by
    ext i l; fin_cases i <;> fin_cases l
    · exact (hc k).1 0
    · exact (hc (k+1)).1 0
    · exact (hc k).2 0
    · exact (hc (k+1)).2 0
  exact (ev.map_det _).trans (congrArg Matrix.det hm)

/-- The retained force is an order-zero function of physical state and raw rotor input. -/
def forceRep (P : Plant) (i : Fin 3) (q : MotionLevel 0) : ℝ :=
  ((P.rhs q.1.2 (q.2 0)).1.2 - P.gravity) i

/-- The original acceleration observable is globally smooth in its finite ambient variables. -/
theorem forceRep_smooth (P : Plant) (i : Fin 3) : ContDiff ℝ ∞ (forceRep P i) := by
  have hs : ContDiff ℝ ∞ (fun q : MotionLevel 0 => P.rhs q.1.2 (q.2 0)) :=
    P.contDiff_rhs.comp (f := fun q : MotionLevel 0 => (q.1.2,q.2 0)) (by fun_prop)
  exact (contDiff_apply ℝ (fun _ : Fin 3 => ℝ) i).comp (hs.fst.snd.sub contDiff_const)

/-- Height acceleration minus gravity as an element of the source ring. -/
def sourceForce (P : Plant) (j : MotionJet) (i : Fin 3) : SourceObs P j :=
  (plantGeometry P).ofRep j (forceRep P i) (.of_forall fun _ => (forceRep_smooth P i).contDiffAt)

/-- Finite physical signed-thrust order supplies a genuine unit in the local ring required
by both shears; the same original four columns give the nonzero four-dimensional minor. -/
theorem source_pivot (P : Plant) (j : MotionJet) (hC : P.coupling = 0) (hμ : FiniteThrustOrder P j) :
    ∃ (i : Fin 3) (k : ℕ), (j.val.state.2.1.mulVec P.axis) i ≠ 0 ∧
      (thrustSeries P j.val).order = k ∧
      (heightFourMatrix (axisSeries P j.val i * thrustSeries P j.val) k).det ≠ 0 ∧
      IsUnit (pivot ((plantGeometry P).D j) (sourceForce P j i) k).det := by
  obtain ⟨i,k,hi,hk,hfour⟩ := heightFour_physical P j hμ
  refine ⟨i,k,hi,hk,hfour,(plantGeometry P).unit_of_eval j ?_⟩
  have track : Tracks ((plantGeometry P).D j) ((plantGeometry P).eval j) (sourceForce P j i)
      (axisSeries P j.val i * thrustSeries P j.val) :=
    iterate_source_value P j (forceRep P i) (forceRep_smooth P i) _ (height_lift P hC i)
  rw [pivot_value _ _ _ _ track]
  have hc : constantCoeff (axisSeries P j.val i) ≠ 0 := by rwa [(axis_lift P i).value]
  exact (Height.heightMinor_of_order_eq _ _ ((height_order _ _ hc).trans hk)).2

end HeightChart
end RigidBodyFlatness.M3
