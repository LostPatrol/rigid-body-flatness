/- Arbitrary free outputs solve the three translational equations with the genuine affine forcing. -/
module
public import RigidBodyFlatness.M3AxisChartSource
public import RigidBodyFlatness.M3HeightChartTarget
public import RigidBodyFlatness.M3AttitudePull
import all RigidBodyFlatness.AttitudePatch
import Mathlib.Tactic

@[expose] public section
noncomputable section
open Filter Matrix
open scoped Topology ContDiff Matrix.Norms.Elementwise
namespace RigidBodyFlatness.M3.AxisChart
variable {J B : Type*} [TopologicalSpace J] [NormedAddCommGroup B] [NormedSpace ℝ B]
  {G : Geometry J B} {j : J}

/-- Evaluating a tuple of observable coordinates preserves each supplied germ. -/
theorem coord_ofTuple {ι : Type*} [Fintype ι] (f : ι → G.observables j) (l : ι) :
    (Signal.ofTuple f).coord l = f l := Subtype.ext (Signal.ofTuple_germ f l)

/-- Coordinate projection commutes with the actual total derivative on a vector-valued finite signal. -/
theorem coord_dt {ι : Type*} [Fintype ι] (p : Signal G j (ι → ℝ)) (l : ι) :
    p.dt.coord l = G.D j (p.coord l) := by
  let q := p.linearRead (ContinuousLinearMap.proj (R:=ℝ) l)
  have h := Signal.dt_linearRead p (ContinuousLinearMap.proj (R:=ℝ) l)
  calc
    p.dt.coord l = q.dt.obs := Subtype.ext (Germ.coe_eq.mpr h.symm)
    _ = G.D j (p.coord l) := Signal.dt_obs q

/-- Normalizing the free slopes supplies the three true unit-axis entries for the selected matrix. -/
def axisG (i : Fin 3) (side : Bool) (f : Fin 2 → G.observables j) : Fin 3 → G.observables j :=
  (AttitudeObs.axis i side (Signal.ofTuple f)).coord

private theorem normalized_relation (i : Fin 3) (side : Bool) (f : Two) (l : Fin 2) :
    slopeAxis i side f (i.succAbove l) = f l * slopeAxis i side f i := by
  simp [slopeAxis,M2.axisOfForce,slopeVector,mul_comm]

/-- The two retained slopes satisfy the raw axis relation as local observable identities. -/
theorem axisG_relation (i : Fin 3) (side : Bool) (f : Fin 2 → G.observables j) (l : Fin 2) :
    axisG i side f (i.succAbove l) = f l * axisG i side f i := by
  rw [← coord_ofTuple f l]; apply Subtype.ext; apply Germ.coe_eq.mpr
  exact .of_forall fun x => normalized_relation i side ((Signal.ofTuple f).val x) l

/-- After reading off two retained slopes, recover spin before constructing any attitude-dependent force. -/
def spinG (i : Fin 3) (side : Bool) (s : StateSlot → ℕ) (y : Fin 4 → G.observables j) :
    G.observables j :=
  decodedSpin (G.D j) (visible y) (right (G.D j) (axisG i side (visible y)) s i) (hidden y)

/-- Once spin has been recovered, the two horizontal rows determine the full position. -/
def posG (i : Fin 3) (side : Bool) (s : StateSlot → ℕ) (y : Fin 4 → G.observables j)
    (g : Fin 3 → G.observables j) : Fin 3 → G.observables j :=
  let f := visible y
  let r := right (G.D j) (axisG i side f) s i
  assemble i (decode (G.D j) f r (fun _ => horizontal i f g) (hidden y)).1

/-- Projection of the reconstructed free positions and spin gives both independent hidden outputs. -/
theorem encode_posG (i : Fin 3) (side : Bool) (s : StateSlot → ℕ) (y : Fin 4 → G.observables j)
    (g : Fin 3 → G.observables j) :
    let f := visible y
    let r := right (G.D j) (axisG i side f) s i
    encode r (fun _ => horizontal i f g) (unpack i (posG i side s y g)) (spinG i side s y) = hidden y := by
  simp only [posG,unpack_assemble]
  exact encode_decode _ _ _ _ _

/-- Substitution of the three ordered position coordinates commutes with the actual permutation. -/
theorem assemble_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (i : Fin 3) (p : Triple R) :
    φ ∘ assemble i p = assemble i (onTriple φ p) := by
  funext k; refine i.succAboveCases ?_ (fun l => ?_) k
  · simp [assemble,onTriple,onPair]
  · fin_cases l <;> simp [assemble,onTriple,onPair]

/-- Both projected affine forcing coordinates are polynomial in actual slopes and acceleration. -/
theorem horizontal_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (i : Fin 3)
    (f : Fin 2 → R) (g : Fin 3 → R) :
    onPair φ (horizontal i f g) = horizontal i (φ ∘ f) (φ ∘ g) := by
  ext <;> simp [horizontal,onPair]

/-- The three free acceleration coordinates are gravity/attitude forcing plus an axial term. -/
theorem posG_accel (i : Fin 3) (side : Bool) (s : StateSlot → ℕ) (y : Fin 4 → G.observables j)
    (g : Fin 3 → G.observables j) (ok : IsUnit (pivot (G.D j) (axisG i side (visible y)) s).det) (k : Fin 3) :
    let p := posG i side s y g
    G.D j (G.D j (p k)) = g k + (G.D j (G.D j (p i)) - g i) * (i.insertNth 1 (visible y) : Fin 3 → G.observables j) k := by
  let f := visible y
  let r := right (G.D j) (axisG i side f) s i
  let z := (decode (G.D j) f r (fun _ => horizontal i f g) (hidden y)).1
  have he : equations (G.D j) f z = horizontal i f g :=
    decode_solves _ _ _ (right_spec _ _ _ _ ok _ (axisG_relation i side f)) _ _
  have h (l : Fin 2) : G.D j (G.D j (![z.1,z.2.1] l)) - f l * G.D j (G.D j z.2.2) =
      g (i.succAbove l) - f l * g i := by
    fin_cases l
    · exact congrArg Prod.fst he
    · exact congrArg Prod.snd he
  change G.D j (G.D j (assemble i z k)) = g k + (G.D j (G.D j (assemble i z i)) - g i) * (i.insertNth 1 f : Fin 3 → G.observables j) k
  refine i.succAboveCases ?_ (fun l => ?_) k
  · simp [assemble]
  · simp only [assemble,Fin.insertNth_apply_succAbove,Fin.insertNth_apply_same]
    linear_combination h l

/-- Scalar thrust comes from the reconstructed vertical acceleration and the signed axis length. -/
def thrustSignal (i : Fin 3) (side : Bool) (f : Signal G j Two) (p g : Signal G j V3) : Signal G j ℝ :=
  ((p.dt.dt.prod g).prod f).map (fun a => HeightChart.rawThrust i side (a.1.1 i - a.1.2 i) a.2)
    (.of_forall fun _ => by
      have hvec : ContDiff ℝ ∞ (slopeVector i) := by
        apply contDiff_pi.mpr; intro k
        refine i.succAboveCases ?_ (fun l => ?_) k
        · simp [slopeVector]; exact contDiff_const
        · simpa [slopeVector] using (contDiff_apply ℝ (fun _ : Fin 2 => ℝ) l)
      unfold HeightChart.rawThrust
      apply ContDiffAt.mul (by fun_prop)
      exact (M2.smooth_signed side (slopeVector_ne i _)).1.comp (f:=slopeVector i ∘ Prod.snd) _
        (hvec.contDiffAt.comp (f:=Prod.snd) _ contDiffAt_snd))

/-- The ring equations imply the genuine vector acceleration for all nearby free outputs. -/
theorem translation (i : Fin 3) (side : Bool) (s : StateSlot → ℕ) (y : Fin 4 → G.observables j)
    (g : Signal G j V3) (ok : IsUnit (pivot (G.D j) (axisG i side (visible y)) s).det) :
    let f := Signal.ofTuple (visible y)
    let p := Signal.ofTuple (posG i side s y g.coord)
    let m := thrustSignal i side f p g
    ∀ᶠ x in 𝓝 j, p.dt.dt.val x = g.val x + m.val x • slopeAxis i side (f.val x) := by
  let f := Signal.ofTuple (visible y)
  let a := posG i side s y g.coord
  let p := Signal.ofTuple a
  have hc (k : Fin 3) : p.dt.dt.coord k = G.D j (G.D j (a k)) := by
    rw [coord_dt,coord_dt,coord_ofTuple]
  have hh (l : Fin 2) :
      ∀ᶠ x in 𝓝 j, p.dt.dt.val x (i.succAbove l) = g.val x (i.succAbove l) +
        (p.dt.dt.val x i - g.val x i) * f.val x l := by
    have h := posG_accel i side s y g.coord ok (i.succAbove l)
    change G.D j (G.D j (a (i.succAbove l))) = _ at h
    rw [Fin.insertNth_apply_succAbove,← hc,← hc,← coord_ofTuple (visible y) l] at h
    exact Germ.coe_eq.mp (congrArg Subtype.val h)
  filter_upwards [eventually_all.mpr hh] with x hs
  change p.dt.dt.val x = g.val x + HeightChart.rawThrust i side (p.dt.dt.val x i - g.val x i)
      (f.val x) • slopeAxis i side (f.val x)
  rw [HeightChart.rawThrust_axis]
  funext k
  refine i.succAboveCases ?_ (fun l => ?_) k
  · simp [slopeVector]
  · simpa [slopeVector] using hs l

end RigidBodyFlatness.M3.AxisChart
