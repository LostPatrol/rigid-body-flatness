/- The target jet has an independent height and encoded triple; decoding gives Newton's three equations. -/
module
public import RigidBodyFlatness.M3HeightChartNatural
public import RigidBodyFlatness.M3HeightChartSource
import Mathlib.Tactic

@[expose] public section
noncomputable section
open Filter Matrix
open scoped Topology ContDiff Matrix.Norms.Elementwise

namespace RigidBodyFlatness.M3.HeightChart

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra ℝ R] [Algebra ℝ S]

/-- Full position assembled from the retained coordinate and the two reconstructed horizontal positions. -/
def pos (i : Fin 3) (σ : R) (z : (R × R) × (R × R) × R) : Fin 3 → R :=
  i.insertNth σ ![z.1.1,z.2.1.1]

/-- Both slope entries of the decoded pairs, independent of the inertial coordinate permutation. -/
def slope (z : (R × R) × (R × R) × R) : Fin 2 → R := ![z.1.2,z.2.1.2]

/-- One freely varying scalar of the zeroth-order output jet. -/
def freeCoord (y : OutputJet) (l : Fin 4) : FreeObs y :=
  freeGeometry.ofRep y (fun q : FreeLevel 0 => q.2 0 l) (.of_forall fun _ => by fun_prop)

/-- The retained output supplies its own gravity-corrected second derivative. -/
def force (D : Derivation ℝ R R) (g : R) (σ : R) : R := D (D σ) - g

/-- Assemble the three decoded variables without any restriction on their output jet. -/
def recover (D : Derivation ℝ R R) (g : Fin 3 → R) (i : Fin 3) (k : ℕ)
    (y : Fin 4 → R) : (R × R) × (R × R) × R :=
  decode D (force D (g i) (y 0)) k (g (i.succAbove 0)) (g (i.succAbove 1)) (Fin.tail y)

/-- Independently of the current value of h, the actual position acceleration equals gravity
plus h times a slope vector with unit height coordinate. -/
theorem recover_accel (D : Derivation ℝ R R) (g : Fin 3 → R) (i : Fin 3) (k : ℕ)
    (y : Fin 4 → R) (ok : IsUnit (pivot D (force D (g i) (y 0)) k).det) (m : Fin 3) :
    let z := recover D g i k y
    D (D (pos i (y 0) z m)) = g m + force D (g i) (y 0) * (i.insertNth (α := fun _ => R) 1 (slope z)) m := by
  let z := recover D g i k y
  let h := force D (g i) (y 0)
  have hz := decode_solves D h k ok (g (i.succAbove 0)) (g (i.succAbove 1)) (Fin.tail y)
  change D (D (pos i (y 0) z m)) = g m + h * (i.insertNth (α := fun _ => R) 1 (slope z)) m
  refine Fin.succAboveCases i ?_ (fun l => ?_) m
  · simp [pos, h, force]
  · rw [pos, Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove]
    fin_cases l
    · exact (sub_eq_iff_eq_add.mp hz.1)
    · exact (sub_eq_iff_eq_add.mp hz.2)

/-- The scalar thrust uses the length of the slope vector with height coordinate one.
This expression is smooth and well defined even for zero height acceleration. -/
def rawThrust (i : Fin 3) (side : Bool) (h : ℝ) (f : Two) : ℝ :=
  h * M2.signedLength side (slopeVector i f)

/-- Allocation of this signed scalar along the reconstructed unit axis gives exactly the
gravity-corrected vector in all three coordinates. -/
theorem rawThrust_axis (i : Fin 3) (side : Bool) (h : ℝ) (f : Two) :
    rawThrust i side h f • slopeAxis i side f = h • slopeVector i f := by
  unfold rawThrust slopeAxis
  rw [← smul_smul, M2.signed_smul_axis side (slopeVector_ne i f)]

/-- Recover the exact original signed raw thrust on the chosen physical hemisphere. -/
theorem rawThrust_source (i : Fin 3) (side : Bool) {b : V3} (hu : b ⬝ᵥ b = 1)
    (hs : M2.OnSide side (b i)) (μ : ℝ) : rawThrust i side (b i * μ) (slopes i b) = μ := by
  have hb : b i ≠ 0 := by
    cases side
    · exact (show b i < 0 from hs).ne
    · exact (show 0 < b i from hs).ne'
  have he := congrFun (rawThrust_axis i side (b i * μ) (slopes i b)) i
  rw [slopeAxis_slopes i hu hs] at he
  simp [slopeVector] at he
  exact mul_right_cancel₀ hb (he.trans (mul_comm _ _))

/-- A differential substitution sends the retained free height forcing to its counterpart. -/
theorem map_force (D : Derivation ℝ R R) (E : Derivation ℝ S S) (φ : R →+* S)
    (comm : ∀ a, φ (D a) = E (φ a)) (g σ : R) :
    φ (force D g σ) = force E (φ g) (φ σ) := by simp [force,comm]

/-- Both directions use the gravity and height derived from the same four output scalars. -/
theorem map_recover (D : Derivation ℝ R R) (E : Derivation ℝ S S) (φ : R →+* S)
    (comm : ∀ a, φ (D a) = E (φ a)) (g : Fin 3 → R) (i : Fin 3) (k : ℕ) (y : Fin 4 → R)
    (ok : IsUnit (pivot D (force D (g i) (y 0)) k).det) :
    Prod.map (Prod.map φ φ) (Prod.map (Prod.map φ φ) φ) (recover D g i k y) =
      recover E (φ ∘ g) i k (φ ∘ y) := by
  unfold recover
  rw [map_decode D E φ comm _ _ ok, map_force D E φ comm]; rfl

/-- The classes recovered by decoding the actual forward outputs are the two original
physical position-slope pairs and the physical spin. -/
theorem recover_sourceFour (P : Plant) (j : MotionJet) (hC : P.coupling = 0)
    (i : Fin 3) (hi : (j.val.state.2.1 *ᵥ P.axis) i ≠ 0) (k : ℕ)
    (ok : IsUnit (pivot ((plantGeometry P).D j) (sourceForce P j i) k).det)
    (A : M2.AttitudePatch P.axis j.val.state.2.1) :
    recover ((plantGeometry P).D j) (fun a => algebraMap ℝ _ (P.gravity a)) i k
        (sourceFour P j i hi k A) =
      (sourcePair P j i hi 0,sourcePair P j i hi 1,sourceSpin P j A) := by
  have hforce : force ((plantGeometry P).D j) (algebraMap ℝ _ (P.gravity i)) (sourcePos P j i) =
      sourceForce P j i := by simp [force,D_sourcePos,D_sourceVel]
  unfold recover sourceFour four
  simp only [Fin.cons_zero,Fin.tail_cons,hforce]
  exact decode_encode _ _ k ok _ _ _ _ _ (sourcePair_eqn P j hC i hi 0) (sourcePair_eqn P j hC i hi 1)

end RigidBodyFlatness.M3.HeightChart
