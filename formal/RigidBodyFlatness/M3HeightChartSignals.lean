/- The free-height reconstruction has finite smooth representatives and satisfies the physical plant. -/
module
public import RigidBodyFlatness.M3HeightChartTarget
public import RigidBodyFlatness.M3AttitudeSource
import Mathlib.Tactic

@[expose] public section
noncomputable section
open Filter Matrix
open scoped Topology ContDiff Matrix.Norms.Elementwise

namespace RigidBodyFlatness.M3.HeightChart

variable {J B : Type*} [TopologicalSpace J] [NormedAddCommGroup B] [NormedSpace ℝ B]
  {G : Geometry J B} {t : J}

/-- Differentiation and extraction of a real coordinate commute as finite local germs. -/
theorem coord_dt {ι : Type*} [Fintype ι] (s : Signal G t (ι → ℝ)) (i : ι) :
    s.dt.coord i = G.D t (s.coord i) := by
  let z := s.map (fun v => v i) (.of_forall fun _ => (contDiff_apply ℝ (fun _ : ι => ℝ) i).contDiffAt)
  rw [show s.coord i = z.obs from rfl, ← Signal.dt_obs z]
  apply Subtype.ext
  apply Germ.coe_eq.mpr
  filter_upwards [s.probe_deriv,z.probe_deriv] with x hs hz
  exact (hasDerivAt_pi.mp hs i).unique hz

/-- A tuple chosen to represent given observables recovers each of its original classes. -/
theorem ofTuple_coord {ι : Type*} [Fintype ι] (f : ι → G.observables t) (i : ι) :
    (Signal.ofTuple f).coord i = f i := Subtype.ext (Signal.ofTuple_germ f i)

/-- Constant physical gravity components, in whatever local realization is used. -/
abbrev gravity (P : Plant) (R : Type*) [CommRing R] [Algebra ℝ R] (i : Fin 3) : R :=
  algebraMap ℝ R (P.gravity i)

/-- The free-output height forcing prior to the two explicit splittings. -/
abbrev freeHeight (P : Plant) (i : Fin 3) (t : OutputJet) : FreeObs t :=
  force (freeGeometry.D t) (gravity P _ i) (freeCoord t 0)

/-- Both horizontal positions/slopes and spin recovered from the four free signals. -/
abbrev unpack (P : Plant) (i : Fin 3) (k : ℕ) (t : OutputJet) :=
  recover (freeGeometry.D t) (gravity P _) i k (freeCoord t)

/-- The retained position and reconstructed horizontal positions on one smooth finite prefix. -/
def position (P : Plant) (i : Fin 3) (k : ℕ) (t : OutputJet) : Signal freeGeometry t V3 :=
  Signal.ofTuple (pos i (freeCoord t 0) (unpack P i k t))

/-- The two free reconstructed slopes as one finite smooth real vector representative. -/
def slopesOut (P : Plant) (i : Fin 3) (k : ℕ) (t : OutputJet) : Signal freeGeometry t Two :=
  Signal.ofTuple (slope (unpack P i k t))

/-- A finite representative for the physical spin obtained from decoding. -/
def spinOut (P : Plant) (i : Fin 3) (k : ℕ) (t : OutputJet) : Signal freeGeometry t ℝ :=
  Signal.ofObs (unpack P i k t).2.2

/-- The scalar thrust depends smoothly on height forcing and the decoded slopes. -/
theorem smooth_rawThrust (i : Fin 3) (side : Bool) : ContDiff ℝ ∞ (Function.uncurry (rawThrust i side)) := by
  have hf : ContDiff ℝ ∞ (slopeVector i) := by
    apply contDiff_pi.mpr; intro a
    refine Fin.succAboveCases i ?_ (fun l => ?_) a
    · simpa [slopeVector] using (contDiff_const : ContDiff ℝ ∞ (fun _ : Two => (1 : ℝ)))
    · simpa [slopeVector] using (contDiff_apply ℝ (fun _ : Fin 2 => ℝ) l : ContDiff ℝ ∞ (fun x : Two => x l))
  apply contDiff_iff_contDiffAt.mpr; intro z
  exact contDiffAt_fst.mul (((M2.smooth_signed side (slopeVector_ne i z.2)).1.comp
    (f := slopeVector i ∘ Prod.snd) z (hf.comp contDiff_snd).contDiffAt))

/-- Finite smooth recovered signed thrust, in the rotor allocation's original physical units. -/
def thrustOut (P : Plant) (i : Fin 3) (k : ℕ) (side : Bool) (t : OutputJet) : Signal freeGeometry t ℝ :=
  ((Signal.ofObs (freeHeight P i t)).prod (slopesOut P i k t)).map
    (Function.uncurry (rawThrust i side)) (.of_forall fun _ => (smooth_rawThrust i side).contDiffAt)

/-- The local signal form of the true second-order translational balance. -/
theorem position_accel (P : Plant) (i : Fin 3) (k : ℕ) (t : OutputJet)
    (ok : IsUnit (pivot (freeGeometry.D t) (freeHeight P i t) k).det) :
    ∀ᶠ y in 𝓝 t, (position P i k t).dt.dt.val y = P.gravity +
      (Signal.ofObs (freeHeight P i t)).val y • slopeVector i ((slopesOut P i k t).val y) := by
  let p := position P i k t
  let f := slopesOut P i k t
  let h := Signal.ofObs (freeHeight P i t)
  have eq (a : Fin 3) : p.dt.dt.coord a = gravity P _ a + h.obs *
      (i.insertNth (α := fun _ => FreeObs t) 1 f.coord) a := by
    rw [show h.obs = freeHeight P i t from Signal.obs_ofObs _,
      show f.coord = slope (unpack P i k t) from funext (ofTuple_coord _),
      coord_dt p.dt,coord_dt p,show p.coord a = _ from ofTuple_coord _ a]
    exact recover_accel (freeGeometry.D t) (gravity P _) i k (freeCoord t) ok a
  have cmp (a : Fin 3) : ∀ᶠ y in 𝓝 t, p.dt.dt.val y a =
      P.gravity a + h.val y * slopeVector i (f.val y) a := by
    refine Fin.succAboveCases i ?_ (fun l => ?_) a
    · have ex := eq i
      rw [Fin.insertNth_apply_same, mul_one] at ex
      have ee : ∀ᶠ y in 𝓝 t, p.dt.dt.val y i = P.gravity i + h.val y :=
        Germ.coe_eq.mp (congrArg Subtype.val ex)
      simpa [slopeVector] using ee
    · have ex := eq (i.succAbove l)
      rw [Fin.insertNth_apply_succAbove] at ex
      have ee : ∀ᶠ y in 𝓝 t, p.dt.dt.val y (i.succAbove l) = P.gravity (i.succAbove l) +
          h.val y * f.val y l := Germ.coe_eq.mp (congrArg Subtype.val ex)
      simpa [slopeVector] using ee
  exact (eventually_all.mpr cmp).mono fun y hy => funext (hy)

end RigidBodyFlatness.M3.HeightChart
