/- Differentiate the actual four-output variational columns along torque-free, fixed-attitude jets. -/
module
public import RigidBodyFlatness.M4Base
public import RigidBodyFlatness.M3LocalMaps
public import RigidBodyFlatness.M3NecessaryCommute
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace RigidBodyFlatness.M4.Lower
open M3 M3.Necessary Matrix Filter Prolongation
open scoped Topology ContDiff Matrix.Norms.Elementwise

variable {P : Plant} {j : MotionJet} (C : FlatChart P j)

/-- Raw physical jets with this same fixed orientation and zero torque at all orders. -/
def Rest (P : Plant) (R : Mat3) (z : MotionJet) := z.val.state.2.1 = R ∧ ConstantAttitude P z

/-- Test on the actual image under this chart of nearby fixed-attitude motion jets. -/
def along (C : FlatChart P j) : Filter OutputJet :=
  Filter.map (fun z : MotionJet => C.toChartMaps.toOutput P z.val)
    (𝓝[Set.ofPred (Rest P j.val.state.2.1)] j)

/-- Open output neighborhoods restrict to neighborhoods along the physical rest locus. -/
theorem along_le : along C ≤ 𝓝 (C.toChartMaps.toOutput P j.val) :=
  (forward_continuousAt C.toChartMaps P j (C.forward_smooth j C.at_reference)).tendsto.mono_left
    nhdsWithin_le_nhds

/-- A restriction along the rest locus can be evaluated at the specified constant-attitude jet. -/
theorem along_self (hj : ConstantAttitude P j) {p : OutputJet → Prop}
    (h : ∀ᶠ y in along C, p y) : p (C.toChartMaps.toOutput P j.val) :=
  (eventually_nhdsWithin_iff.mp (show ∀ᶠ z in 𝓝[Set.ofPred (Rest P j.val.state.2.1)] j,
    p (C.toChartMaps.toOutput P z.val) from h)).self_of_nhds ⟨rfl,hj⟩

/-- The physical Cartan tangent can be realized inside the same entire torque-free, fixed-R locus. -/
theorem rest_probe {R : Mat3} (z : MotionJet) (h : Rest P R z) :
    ∃ γ : ℝ → MotionJet, PlantCurveAt P (fun t => (γ t).val) z.val ∧ ∀ t, Rest P R (γ t) := by
  let dx := P.rhs z.val.state (z.val.rotor 0)
  let γ (t : ℝ) : MotionJet := ⟨⟨z.val.time+t, (z.val.state.1 + t • dx.1,z.val.state.2),
    fun k => z.val.rotor k + t • z.val.rotor (k+1)⟩,z.property⟩
  have hw := h.2.1
  have hm := h.2.2
  have hz : hat (0 : V3) = 0 := by ext i l; fin_cases i <;> fin_cases l <;> simp [hat]
  have hrot : dx.2 = 0 := by simp [dx,Plant.rhs,hw,hm,hz]
  refine ⟨γ,⟨by simp [γ],by simpa using affine_deriv z.val.time (1 : ℝ),?_,
    fun k => affine_deriv _ _⟩,fun t => ⟨h.1,hw,fun k => ?_⟩⟩
  · have hc : HasDerivAt (fun _ : ℝ => z.val.state.2) dx.2 0 := hrot.symm ▸ hasDerivAt_const 0 _
    exact (affine_deriv z.val.state.1 dx.1).prodMk hc
  · change P.moment *ᵥ (_ + t • _) = 0
    simp [mulVec_add,mulVec_smul,hm]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Every Cartan-tangent curve differentiates a smooth finite free observable by the same operator. -/
theorem curve_total {f : OutputJet → E} {γ : ℝ → OutputJet} {y : OutputJet}
    (hf : Observable y f) (hc : FreeCurveAt γ y) : HasDerivAt (fun t => f (γ t)) (total f y) 0 := by
  obtain ⟨n,g,hs,he⟩ := hf
  have hg := hs.self_of_nhds.differentiableAt (by simp)
  have ct : Tendsto γ (𝓝 0) (𝓝 y) := by
    rw [← hc.center]
    exact (hc.time.continuousAt.prodMk (continuousAt_pi.mpr fun k => (hc.output k).continuousAt)).tendsto
  have hd := (hc.deriv n g hg).congr_of_eventuallyEq (ct.eventually he)
  have ht := ((timeLine_curve y).deriv n g hg).congr_of_eventuallyEq ((timeLine_tendsto y).eventually he)
  change HasDerivAt _ (deriv (fun s => f (timeLine y s)) 0) _
  rw [ht.deriv]
  exact hd

/-- Vanishing on the rest locus persists under physical time differentiation on that locus. -/
theorem along_total {f : OutputJet → E} (hf : Observable (C.toChartMaps.toOutput P j.val) f)
    (h : f =ᶠ[along C] 0) : total f =ᶠ[along C] 0 := by
  let out (z : MotionJet) := C.toChartMaps.toOutput P z.val
  have hc := (forward_continuousAt C.toChartMaps P j (C.forward_smooth j C.at_reference)).tendsto
  have dom : ∀ᶠ z : MotionJet in 𝓝 j, C.source.onMotion z.val :=
    (C.source.isOpen_base.preimage ((plantGeometry P).continuous_pref C.source.depth)).mem_nhds C.at_reference
  have vanish := eventually_nhdsWithin_iff.mp (show ∀ᶠ z in 𝓝[Set.ofPred (Rest P j.val.state.2.1)] j,
    f (out z) = 0 from h)
  apply eventually_nhdsWithin_iff.mpr
  filter_upwards [eventually_eventually_nhds.mpr vanish, hc.eventually hf.near, dom] with z hv hobs hz hrest
  obtain ⟨γ,hγ,hgood⟩ := rest_probe z hrest
  have ct : Tendsto γ (𝓝 0) (𝓝 z) := tendsto_subtype_rng.mpr (plantProbe_tends hγ)
  have eq : (fun t => f (out (γ t))) =ᶠ[𝓝 (0:ℝ)] fun _ => 0 :=
    (ct.eventually hv).mono fun t h => h (hgood t)
  exact (curve_total hobs (hγ.toOutput C.toChartMaps (C.forward_smooth z hz))).unique
    ((hasDerivAt_const 0 (0:E)).congr_of_eventuallyEq eq)

/-- Twice commuting a free vertical derivative with physical time on a smooth observable. -/
theorem vert_total_two {y : OutputJet} {f : OutputJet → E} (hf : Observable y f) (k : ℕ) (u : Four) :
    vert (k+2) u (total (total f)) y = vert k u f y + total (vert (k+1) u f) y +
      (total (vert (k+1) u f) y + total (total (vert (k+2) u f)) y) := by
  have near := hf.near.mono fun z hz => vert_total f hz (k+1) u
  rw [vert_total (total f) hf.total (k+1),vert_total f hf k,
    (total_congr near).self_of_nhds,total_add (hf.vert (k+1) u) (hf.vert (k+2) u).total]

/-- An order-two representative has zero vertical derivative at every higher layer on a neighborhood. -/
theorem above_two {y : OutputJet} {f : OutputJet → E} (g : FreeLevel 2 → E)
    (hs : ∀ᶠ z in 𝓝 y, ContDiffAt ℝ ∞ g (freePrefix 2 z))
    (he : f =ᶠ[𝓝 y] fun z => g (freePrefix 2 z)) {k : ℕ} (hk : 2 < k) (u : Four) :
    vert k u f =ᶠ[𝓝 y] 0 := by
  have e : slot 2 k u = 0 := Prod.ext rfl (funext fun i => by
    simp [slot,show i.val ≠ k by have := i.isLt; omega])
  filter_upwards [vert_congr he k u,hs] with z h hz
  rw [h,vert_rep _ _ _ _ _ (hz.differentiableAt (by simp)),e,map_zero]
  rfl

/-- Descending through the fourth, third and second free slots along actual fixed-attitude jets. -/
theorem rest_descent {f b : OutputJet → E} {m : OutputJet → ℝ} (u : Four)
    (hf : Observable (C.toChartMaps.toOutput P j.val) f)
    (hF : ∀ k, 2 < k → vert k u f =ᶠ[along C] 0)
    (hB : ∀ k, 2 < k → vert k u b =ᶠ[along C] 0)
    (eq : ∀ k, vert k u (total (total f)) =ᶠ[along C] fun z => m z • vert k u b z) :
    vert 2 u f =ᶠ[along C] 0 ∧ vert 1 u f =ᶠ[along C] 0 ∧
      vert 0 u f =ᶠ[along C] fun z => m z • vert 2 u b z := by
  have step (k : ℕ) (h₁ : vert (k+1) u f =ᶠ[along C] 0) (h₂ : vert (k+2) u f =ᶠ[along C] 0) :
      vert k u f =ᶠ[along C] fun z => m z • vert (k+2) u b z := by
    filter_upwards [(along_le C) hf.near,eq (k+2),along_total C (hf.vert _ u) h₁,
      along_total C (hf.vert _ u).total (along_total C (hf.vert _ u) h₂)] with z hz hv d₁ d₂
    rw [vert_total_two hz,d₁,d₂] at hv
    simpa using hv
  have drop (k : ℕ) (hk : 2 < k+2) (s : vert k u f =ᶠ[along C] fun z => m z • vert (k+2) u b z) :
      vert k u f =ᶠ[along C] 0 := by
    filter_upwards [s,hB _ hk] with z e h
    simpa [h] using e
  have v₂ := drop 2 (by decide) (step 2 (hF 3 (by decide)) (hF 4 (by decide)))
  have v₁ := drop 1 (by decide) (step 1 v₂ (hF 3 (by decide)))
  exact ⟨v₂,v₁,step 0 v₁ v₂⟩

end RigidBodyFlatness.M4.Lower
