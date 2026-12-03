/- Instantiate the S4 coefficients on an arbitrary actual chart and deduce the forbidden body-plane image. -/
module
public import RigidBodyFlatness.M4LowerActual
public import RigidBodyFlatness.M4LowerPlanar
public import RigidBodyFlatness.M4PlanarFrameExists
import Mathlib.Tactic

@[expose] public section
noncomputable section
open Filter Matrix
open scoped Topology ContDiff Matrix.Norms.Elementwise
namespace RigidBodyFlatness.M4.Lower.ChartData
open M3 M3.Necessary M3Completion
variable {P : Plant} {j : MotionJet} (C : FlatChart P j) {y : OutputJet} (hy : C.target.onOutput y)

/-- Rotation orthogonality and the body kinematic differential equation as actual matrix-germ identities. -/
theorem rotation_ring :
    let R : Matrix (Fin 3) (Fin 3) (FreeObs y) := Represents.entry (r C hy)
    R.transpose * R=1 ∧ dMat (freeGeometry.D y) R=R*hatR (w C hy).coord := by
  let t := r C hy
  let R : Matrix (Fin 3) (Fin 3) (FreeObs y) := Represents.entry t
  constructor
  · apply Matrix.ext; intro i l
    have h := Represents.mm (a:=R.transpose) (f:=fun z => (t.val z).transpose)
      (fun k m => Represents.matrix t m k) (Represents.matrix t) i l
    have h1 : Represents ((1 : Matrix (Fin 3) (Fin 3) (FreeObs y)) i l) (fun _ => (1:Mat3) i l) := by
      by_cases hi : i=l
      · subst l; simp only [Matrix.one_apply]; rfl
      · simp only [Matrix.one_apply,hi,↓reduceIte]; rfl
    exact h.eq_of h1 ((dom C.target hy).mono fun z hz => congrFun (congrFun (C.physical z hz).1 i) l)
  · apply Matrix.ext; intro i l
    let L : Mat3 →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
      {toFun := fun a => a i l,map_add' := fun _ _ => rfl,map_smul' := fun _ _ => rfl}
    have hl : Represents (freeGeometry.D y (R i l)) (fun z => t.dt.val z i l) := by
      change Represents (freeGeometry.D y (t.linearRead L).obs) _
      rw [← Signal.dt_obs]
      exact Germ.coe_eq.mpr (Signal.dt_linearRead t L)
    have hr := Represents.mm (Represents.matrix t) (Represents.hat (Represents.coord (w C hy))) i l
    exact hl.eq_of hr ((kinematics C hy).mono fun _ h => congrFun (congrFun h i) l)

/-- The adapted angular coordinates have affine third-layer dependence, with slope equal to
the corresponding coordinates of the actual vertical body tangent. -/
theorem angular_reads (h4 : C.CompleteOrderLE 4) (F : PlanarFrame P) (W : Four) (k : Fin 3) :
    let a := bodyRate C hy F k
    V y 4 W a=0 ∧ V y 3 W (V y 3 W a)=0 ∧
      Represents (V y 3 W a) (fun z => (F.E.transpose *ᵥ body (r C hy).val W z) k) := by
  let R : Matrix (Fin 3) (Fin 3) (FreeObs y) := Represents.entry (r C hy)
  let rate := (w C hy).coord
  let c (i : Fin 3) : FreeObs y := algebraMap ℝ _ (F.E i k)
  have cv (i : Fin 3) : Represents (c i) (fun _ => F.E i k) := Represents.const _
  have read : bodyRate C hy F k = c ⬝ᵥ rate := by
    have eq := Represents.dot (f:=fun _ => F.E.col k) cv (Represents.coord (w C hy))
    exact (show Represents (bodyRate C hy F k) (fun z => (F.E.transpose *ᵥ (w C hy).val z) k) from rfl).eq_of
      eq (.of_forall fun _ => rfl)
  have cd (n : ℕ) (v : Fin 3 → FreeObs y) :
      V y n W (c ⬝ᵥ v)=c ⬝ᵥ dVec (V y n W) v := by
    rw [d_dot,show dVec (V y n W) c=0 from funext fun i => (V y n W).map_algebraMap _,zero_dotProduct,zero_add]
  obtain ⟨h4w,h3w,h33w⟩ := angular_coefficients W R rate (rot_level C hy h4)
    (rotation_ring C hy).1 (rotation_ring C hy).2
  dsimp only; rw [read,cd,cd,cd,h4w,h33w,dotProduct_zero,h3w]
  refine ⟨rfl,rfl,?_⟩
  have rm := Represents.mm (a:=R.transpose) (f:=fun z => ((r C hy).val z).transpose)
    (fun i l => Represents.matrix (r C hy) l i) (Represents.entry_V (r C hy) 2 W)
  exact Represents.dot (f:=fun _ => F.E.col k) (g:=body (r C hy).val W) cv (Represents.vee rm)

/-- Differentiating an actual moving frame column gives R(d × c). -/
theorem axis_tangent (W : Four) (c : V3) :
    vert 2 W (axisCol C hy c).val y = (r C hy).val y *ᵥ (body (r C hy).val W y ⨯₃ c) := by
  let t := r C hy
  have ht : Observable y t.val := ⟨t.level,t.rep,t.smooth,.rfl⟩
  have hp : ∀ᶠ z in 𝓝 y, ProperRotation (t.val z) := (dom C.target hy).mono fun z hz => C.physical z hz
  have h := vert_linear ht (axisRead c) 2 W
  have d : vert 2 W t.val y = t.val y * hat (body t.val W y) := (body_tangent ht hp W).self_of_nhds
  exact h.trans (by change (vert 2 W t.val y) *ᵥ c = _; rw [d,←mulVec_mulVec,hat_action])

/-- The two completed coefficient identities at the center of any original output cylinder. -/
theorem row_at (h4 : C.CompleteOrderLE 4) (F : PlanarFrame P) (β : ℝ) (W : Four)
    (c : V3) (a b : ℝ) (he : ∀ᶠ z in 𝓝 y, (axisCol C hy c).val z ⬝ᵥ ((shifted C hy β).dt.dt.val z - P.gravity) =
      binary a b ((F.E.transpose *ᵥ (w C hy).val z) 0) ((F.E.transpose *ᵥ (w C hy).val z) 2)) :
    let R := (r C hy).val
    let d := body R W y
    let v := vert 2 W (shifted C hy β).val y
    (R y *ᵥ c) ⬝ᵥ v=0 ∧ (R y *ᵥ (d ⨯₃ c)) ⬝ᵥ v = -binary a b ((F.E.transpose *ᵥ d) 0) ((F.E.transpose *ᵥ d) 2) := by
  let n := axisCol C hy c
  let q := shifted C hy β
  let xx := bodyRate C hy F 0
  let zz := bodyRate C hy F 2
  have rr (k : Fin 3) : Represents (bodyRate C hy F k) (fun z => (F.E.transpose *ᵥ (w C hy).val z) k) := rfl
  have bin {x z : FreeObs y} {f g : OutputJet → ℝ} (hx : Represents x f) (hz : Represents z g) :
      Represents (binary (algebraMap ℝ _ a) (algebraMap ℝ _ b) x z) (fun v => binary a b (f v) (g v)) :=
    ((Represents.const a).mul (hx.mul hz)).add ((Represents.const b).mul ((hx.mul hx).sub (hz.mul hz)))
  have heq := (Represents.dot (Represents.coord n)
    (f:=n.val) (g:=fun z => q.dt.dt.val z - P.gravity)
    (fun i => (Represents.coord_DD q i).sub (Represents.const (P.gravity i)))).eq_of (bin (rr 0) (rr 2)) he
  have hx := angular_reads C hy h4 F W 0
  have hz := angular_reads C hy h4 F W 2
  obtain ⟨h1,h2⟩ := transverse_coefficients W n.coord q.coord P.gravity (col_level C hy h4 c) (pos_level C hy h4 β)
    a b xx zz hx.1 hz.1 hx.2.1 hz.2.1 heq
  have hnorm := Represents.coord_V n 2 W
  have hpos := Represents.coord_V q 2 W
  have a1 := ((Represents.dot (Represents.coord n) hpos).near_of Represents.zero h1).self_of_nhds
  have a2 := ((Represents.dot hnorm hpos).near_of (bin hx.2.2 hz.2.2).neg h2).self_of_nhds
  change vert 2 W n.val y ⬝ᵥ vert 2 W q.val y = _ at a2
  rw [show vert 2 W n.val y = _ from axis_tangent C hy W c] at a2
  exact ⟨a1,a2⟩

include hy
/-- Every column combination of an unrestricted order-four chart obeys the fixed finite body-plane condition. -/
theorem chart_planes (h4 : C.CompleteOrderLE 4) (F : PlanarFrame P) (β : ℝ) (hP : Planar P β) (W : Four) :
    ∃ i, normals F i ⬝ᵥ body (fun z => (C.toChartMaps.toMotion z).state.2.1) W y=0 := by
  have hf := force_rows C hy F β hP
  have first := row_at C hy h4 F β W (F.E *ᵥ e1) (β*F.δ) (β*F.ε) (hf.mono fun _ h => h.1)
  have second := row_at C hy h4 F β W (F.E *ᵥ e2) 0 0 (hf.mono fun _ h => by
    simpa [binary] using h.2)
  refine plane_of_cubic F hP.2.2.2 _ (cubic_of_coefficients F β ((r C hy).val y)
    (body (r C hy).val W y) (vert 2 W (shifted C hy β).val y) first.1 second.1 first.2 ?_)
  simpa [binary] using second.2

/-- Any rank-two actual second-layer body tangent rules out a four-derivative chart. -/
theorem excludes_four (F : PlanarFrame P) (β : ℝ) (hP : Planar P β) (h4 : C.CompleteOrderLE 4)
    (u v : Four) (rank : body (fun z => (C.toChartMaps.toMotion z).state.2.1) u y ⨯₃
      body (fun z => (C.toChartMaps.toMotion z).state.2.1) v y ≠ 0) : False := by
  let R := fun z => (C.toChartMaps.toMotion z).state.2.1
  have hs : Observable y R := ⟨(r C hy).level,(r C hy).rep,(r C hy).smooth,.rfl⟩
  have hp : ∀ᶠ z in 𝓝 y, ProperRotation (R z) := (dom C.target hy).mono fun z hz => C.physical z hz
  exact no_finite_body_planes hs hp (normals F) (normals_ne F) u v rank
    ((dom C.target hy).mono fun _ hz W => chart_planes C hz h4 F β hP W)

end RigidBodyFlatness.M4.Lower.ChartData
