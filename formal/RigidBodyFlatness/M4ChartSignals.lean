/- Explicit shifted-position output, free derivatives, and finite signals for the two implicit solves. -/
module
public import RigidBodyFlatness.M4ChartBranches
public import RigidBodyFlatness.M4ChartOrder
public import RigidBodyFlatness.M3StateRaw
import all RigidBodyFlatness.AttitudePatch
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace RigidBodyFlatness.M4.Chart
open Matrix Filter M3
open scoped Topology ContDiff Matrix.Norms.Elementwise
variable {J B : Type*} [TopologicalSpace J] [NormedAddCommGroup B] [NormedSpace ℝ B]
  {G : Geometry J B} {j : J}

/-- A shifted position and its decoded inverse use a constant multiple of a physical axis. -/
def offset (c : ℝ) (p b : Signal G j V3) : Signal G j V3 :=
  (p.prod b).map (fun q => q.1 + c • q.2) (.of_forall fun _ => by fun_prop)

/-- Constant shifts commute with the first physical-time derivative. -/
theorem offset_dt (c : ℝ) (p b : Signal G j V3) :
    (offset c p b).dt.val =ᶠ[𝓝 j] (offset c p.dt b.dt).val := by
  filter_upwards [(offset c p b).probe_deriv,p.probe_deriv,b.probe_deriv] with x h hp hb
  exact h.unique (hp.add (hb.const_smul c))

/-- The second derivative of the shifted position includes the full second derivative of the axis. -/
theorem offset_dt_dt (c : ℝ) (p b : Signal G j V3) :
    (offset c p b).dt.dt.val =ᶠ[𝓝 j] (offset c p.dt.dt b.dt.dt).val :=
  (Signal.dt_congr (s := (offset c p b).dt) (t := offset c p.dt b.dt) (offset_dt c p b)).trans
    (offset_dt c p.dt b.dt)

/-- Physical rotor allocation is checked with the unshifted Newton acceleration of the actual source state. -/
theorem sourcePosition_dt_dt (P : Plant) (z : MotionJet) :
    (sourcePosition P z).dt.dt.val =ᶠ[𝓝 z] fun x => (P.rhs x.val.state (x.val.rotor 0)).1.2 := by
  let vel : Signal (plantGeometry P) z V3 := ⟨0,fun q => q.1.2.1.2,.of_forall fun _ => by fun_prop⟩
  have dh := Signal.dt_congr (s := (sourcePosition P z).dt) (t := vel) (sourcePosition_dt P z)
  refine dh.trans ?_
  filter_upwards [vel.probe_deriv] with x hx
  exact hx.unique ((plantGeometry P).base_deriv x).snd.fst.snd

/-- Three Cartesian output values and one scalar normal observation, in manuscript order. -/
def pack (q : V3) (ψ : ℝ) : Four := Fin.snoc q ψ

/-- Reading the three Cartesian values in the packed vector. -/
theorem pack_init (q : V3) (ψ : ℝ) : Fin.init (pack q ψ) = q := by simp [pack]

/-- Reading the normal observation in the fourth slot. -/
theorem pack_last (q : V3) (ψ : ℝ) : pack q ψ (Fin.last 3) = ψ := Fin.snoc_last _ _

/-- The four physical outputs involve the original position and attitude only. -/
def output (P : Plant) (z : MotionJet) (β : ℝ) (a n ζ : V3) : Signal (plantGeometry P) z Four :=
  ⟨0,fun l => pack (l.1.2.1.1 + β • (l.1.2.2.1 *ᵥ a)) (ζ ⬝ᵥ (l.1.2.2.1 *ᵥ n)),
    .of_forall fun _ => by
      apply contDiffAt_pi.mpr; intro i
      refine Fin.lastCases ?_ (fun l => ?_) i
      · simp only [pack_last,mulVec,dotProduct]; fun_prop
      · simp only [pack,Fin.snoc_castSucc,Pi.add_apply,Pi.smul_apply,mulVec,dotProduct]; fun_prop⟩

/-- The free Cartesian position and normal observation have order zero. -/
def freeQ (t : OutputJet) : Signal freeGeometry t V3 :=
  ⟨0,fun q => Fin.init (q.2 0),.of_forall fun _ => by
    apply contDiffAt_pi.mpr; intro i; change ContDiffAt ℝ ∞ (fun q : FreeLevel 0 => q.2 0 i.castSucc) _
    fun_prop⟩

/-- The fourth freely specified scalar signal. -/
def freePsi (t : OutputJet) : Signal freeGeometry t ℝ :=
  ⟨0,fun q => q.2 0 (Fin.last 3),.of_forall fun _ => by fun_prop⟩

/-- Subtract the constant gravity from the twice differentiated shifted position. -/
def force (g : V3) (q : Signal G j V3) : Signal G j V3 :=
  q.dt.dt.map (fun u => u - g) (.of_forall fun _ => by fun_prop)

/-- Parameter jet of the normal equation, of exact finite representative order two. -/
def normalParams (P : Plant) (y : OutputJet) : Signal freeGeometry y (V3 × ℝ) :=
  (force P.gravity (freeQ y)).prod (freePsi y)

/-- The angle adds the first derivative of the algebraically reconstructed normal. -/
def angleParams (P : Plant) (y : OutputJet) (n : Signal freeGeometry y V3) :
    Signal freeGeometry y (V3 × V3 × V3) :=
  (force P.gravity (freeQ y)).prod (n.prod n.dt)

/-- Postmultiply the decoded adapted frame by the fixed change of basis transpose. -/
def bodyRotation (E : Mat3) (S : Signal G j Mat3) : Signal G j Mat3 :=
  S.map (fun u => u * Eᵀ) (.of_forall fun _ => by
    apply contDiffAt_pi.mpr; intro i; apply contDiffAt_pi.mpr; intro l
    simp [Matrix.mul_apply]; fun_prop)

/-- The rotation is algebraic in the implicit angle and the unit normal. -/
def adaptedRotation (S₀ : Mat3) (n : Signal G j V3) (s : Signal G j ℝ)
    (h : (n.val j,s.val j) ∈ M2.spinTarget massNormal S₀) : Signal G j Mat3 :=
  (n.prod s).map (M2.decodeAttitude massNormal S₀)
    (by
      have ht := (n.prod s).continuousAt.tendsto.eventually ((M2.spinTarget_open massNormal S₀).mem_nhds h)
      exact ht.mono fun _ h => M2.decode_smooth _ _ h)

/-- Reading the component of the true acceleration and both transverse angular components gives signed thrust. -/
def thrust (β : ℝ) (E : Mat3) (a : V3) (F : Signal G j V3) (r : Signal G j Mat3) : Signal G j ℝ :=
  ((F.prod r).prod (AttitudeObs.angular r)).map (fun z =>
    z.1.1 ⬝ᵥ (z.1.2 *ᵥ a) + β * ((Eᵀ *ᵥ z.2) 0 ^ 2 + (Eᵀ *ᵥ z.2) 1 ^ 2))
    (.of_forall fun _ => by simp [mulVec,dotProduct]; fun_prop)

end RigidBodyFlatness.M4.Chart
