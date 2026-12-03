/- Pointwise semantics of the finite observable matrix and vector operations used in S4. -/
module
public import RigidBodyFlatness.M4LowerGeometry
public import RigidBodyFlatness.M4LowerCoefficients
public import RigidBodyFlatness.M3AxisChartTarget
import Mathlib.Tactic

@[expose] public section
noncomputable section
open Filter Matrix
open scoped Topology ContDiff Matrix.Norms.Elementwise
namespace RigidBodyFlatness.M4.Lower
open M3 M3.Necessary M3Completion
variable {y : OutputJet}

/-- The given scalar function represents the indicated free-germ element near y. -/
def Represents (a : FreeObs y) (f : OutputJet → ℝ) : Prop := a.val = Germ.ofFun f

namespace Represents
variable {a b : FreeObs y} {f g : OutputJet → ℝ}

/-- Evaluate a representative equality at its reference output. -/
theorem eval (h : Represents a f) : freeGeometry.eval y a = f y := congrArg Germ.value h
/-- Two equal representatives define the same observable germ. -/
theorem eq_of (h : Represents a f) (h' : Represents b g) (e : f =ᶠ[𝓝 y] g) : a=b :=
  Subtype.ext (h.trans ((Germ.coe_eq.mpr e).trans h'.symm))
/-- Equal germs agree on a neighborhood in their chosen representatives. -/
theorem near_of (h : Represents a f) (h' : Represents b g) (e : a=b) : f =ᶠ[𝓝 y] g :=
  Germ.coe_eq.mp (h.symm.trans ((congrArg Subtype.val e).trans h'))
/-- Addition of germs is represented by pointwise addition. -/
theorem add (h : Represents a f) (h' : Represents b g) : Represents (a+b) (fun z => f z + g z) :=
  congrArg₂ (·+·) h h'
/-- Multiplication of germs is represented by pointwise multiplication. -/
theorem mul (h : Represents a f) (h' : Represents b g) : Represents (a*b) (fun z => f z * g z) :=
  congrArg₂ (·*·) h h'
/-- Subtract representatives pointwise. -/
theorem sub (h : Represents a f) (h' : Represents b g) : Represents (a-b) (fun z => f z - g z) :=
  congrArg₂ (·-·) h h'
/-- Negate a representative pointwise. -/
theorem neg (h : Represents a f) : Represents (-a) (fun z => -f z) := congrArg Neg.neg h
/-- A scalar has its constant representative in the observable ring. -/
theorem const (c : ℝ) : Represents (algebraMap ℝ (FreeObs y) c) (fun _ => c) := rfl
/-- Zero represents the identically zero scalar function. -/
theorem zero : Represents (0 : FreeObs y) (fun _ => 0) := rfl

/-- Pairing any two actual three-vectors commutes with passing to their coefficient germs. -/
theorem dot {a b : Fin 3 → FreeObs y} {f g : OutputJet → V3}
    (ha : ∀ i, Represents (a i) (fun z => f z i)) (hb : ∀ i, Represents (b i) (fun z => g z i)) :
    Represents (a ⬝ᵥ b) (fun z => f z ⬝ᵥ g z) := by
  simp only [dotProduct,Fin.sum_univ_three]
  exact (((ha 0).mul (hb 0)).add ((ha 1).mul (hb 1))).add ((ha 2).mul (hb 2))

/-- Every matrix entry in a product of actual matrices and observables represents that entry. -/
theorem mm {a b : Matrix (Fin 3) (Fin 3) (FreeObs y)} {f g : OutputJet → Mat3}
    (ha : ∀ i l, Represents (a i l) (fun z => f z i l)) (hb : ∀ i l, Represents (b i l) (fun z => g z i l))
    (i l : Fin 3) : Represents ((a*b) i l) (fun z => (f z * g z) i l) :=
  dot (f:=fun z => (f z) i) (g:=fun z k => g z k l) (ha i) (fun k => hb k l)

/-- Matrix action on germ vectors is represented by the ordinary matrix-vector product. -/
theorem mv {a : Matrix (Fin 3) (Fin 3) (FreeObs y)} {b : Fin 3 → FreeObs y} {f : OutputJet → Mat3} {g : OutputJet → V3}
    (ha : ∀ i l, Represents (a i l) (fun z => f z i l)) (hb : ∀ i, Represents (b i) (fun z => g z i))
    (i : Fin 3) : Represents ((a *ᵥ b) i) (fun z => (f z *ᵥ g z) i) :=
  dot (f:=fun z => (f z) i) (g:=g) (ha i) hb

/-- Taking the skew matrix commutes with the choice of representative. -/
theorem hat {a : Fin 3 → FreeObs y} {f : OutputJet → V3}
    (ha : ∀ i, Represents (a i) (fun z => f z i)) (i l : Fin 3) :
    Represents (hatR a i l) (fun z => RigidBodyFlatness.hat (f z) i l) := by
  fin_cases i <;> fin_cases l <;> first | exact zero | exact ha _ | exact (ha _).neg

/-- Reading the axial vector commutes with the choice of representative. -/
theorem vee {a : Matrix (Fin 3) (Fin 3) (FreeObs y)} {f : OutputJet → Mat3}
    (h : ∀ i l, Represents (a i l) (fun z => f z i l)) (k : Fin 3) :
    Represents (veeR a k) (fun z => M2.vee (f z) k) := by fin_cases k <;> exact h _ _

/-- Vertical differentiation follows the same actual full-jet representative. -/
theorem vert (h : Represents a f) (k : ℕ) (u : Four) :
    Represents (V y k u a) (Necessary.vert k u f) := congrArg (germVert k u) h

/-- A finite vector-valued signal supplies all its real coordinate representatives directly. -/
theorem coord {ι : Type*} [Fintype ι] (s : Signal freeGeometry y (ι → ℝ)) (i : ι) :
    Represents (s.coord i) (fun z => s.val z i) := rfl

/-- The finite matrix projection needed for arbitrary raw rotation signals. -/
def entry (s : Signal freeGeometry y Mat3) (i l : Fin 3) : FreeObs y :=
  (s.map (fun R => R i l) (.of_forall fun _ => by fun_prop)).obs

/-- Evaluate an attitude entry using the corresponding entry of the actual matrix signal. -/
theorem matrix (s : Signal freeGeometry y Mat3) (i l : Fin 3) :
    Represents (entry s i l) (fun z => s.val z i l) := rfl

/-- The scalar Cartan derivative is represented by a coordinate of the differentiated signal. -/
theorem coord_D (s : Signal freeGeometry y V3) (i : Fin 3) :
    Represents (freeGeometry.D y (s.coord i)) (fun z => s.dt.val z i) := by
  rw [← M3.AxisChart.coord_dt]; exact coord _ _

/-- Two scalar Cartan derivatives give the coordinate of the twice-differentiated signal. -/
theorem coord_DD (s : Signal freeGeometry y V3) (i : Fin 3) :
    Represents (freeGeometry.D y (freeGeometry.D y (s.coord i))) (fun z => s.dt.dt.val z i) := by
  rw [←M3.AxisChart.coord_dt,←M3.AxisChart.coord_dt]; exact coord _ _

/-- Directional derivatives of a component agree with the same entries of the vector derivative. -/
theorem coord_V (s : Signal freeGeometry y V3) (k : ℕ) (u : Four) (i : Fin 3) :
    Represents (V y k u (s.coord i)) (fun z => Necessary.vert k u s.val z i) := by
  have hs : Observable y s.val := ⟨s.level,s.rep,s.smooth,.rfl⟩
  refine ((coord s i).vert k u).trans (Germ.coe_eq.mpr ?_)
  exact hs.near.mono fun _ h => vert_linear h (ContinuousLinearMap.proj (R:=ℝ) i) k u

/-- A scalar entry reads the true independent variation in each coordinate of R. -/
theorem entry_V (s : Signal freeGeometry y Mat3) (k : ℕ) (u : Four) (i l : Fin 3) :
    Represents (V y k u (entry s i l)) (fun z => Necessary.vert k u s.val z i l) := by
  let L : Mat3 →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    {toFun := fun R => R i l, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl}
  have hs : Observable y s.val := ⟨s.level,s.rep,s.smooth,.rfl⟩
  refine ((matrix s i l).vert k u).trans (Germ.coe_eq.mpr ?_)
  exact hs.near.mono fun _ h => vert_linear h L k u

end Represents
end RigidBodyFlatness.M4.Lower
