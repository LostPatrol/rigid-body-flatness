/- Connect the local order reduction to the original raw-rotor flat-chart definition. -/
module
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import RigidBodyFlatness.FlatChart
public import RigidBodyFlatness.OrderBridge

@[expose] public section
noncomputable section

open Filter Set Metric
open scoped Topology ContDiff Matrix.Norms.Elementwise

namespace RigidBodyFlatness.OrderBridge

/-- Prefix of the free physical-time velocity vector in the full product of output jets. -/
private def cartanPrefix (n : ℕ) (y : OutputJet) : FreeLevel n :=
  (1, fun i => y.2 (i.val + 1))

/-- An affine probe through a jet with its physical-time Cartan tangent at parameter zero. -/
private def probe (y : OutputJet) (s : ℝ) : OutputJet := y + s • (1, fun i => y.2 (i + 1))

/-- Every finite prefix of the probe has the tangent used in the definition of freeD. -/
private theorem probe_deriv (n : ℕ) (y : OutputJet) :
    HasDerivAt (fun s => freePrefix n (probe y s)) (cartanPrefix n y) 0 := by
  change HasDerivAt (fun s : ℝ => freePrefix n y + s • cartanPrefix n y) _ 0
  apply (hasDerivAt_const_add_iff (freePrefix n y)).2
  simpa only [id_eq, one_smul] using! (hasDerivAt_id (0 : ℝ)).smul_const (cartanPrefix n y)

/-- Two differentiable finite representatives of the same germ have the same physical-time
derivative. In particular the displayed representative order may exceed the actual order. -/
theorem freeD_congr_germ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m n : ℕ} {f : FreeLevel m → E} {g : FreeLevel n → E} (y : OutputJet)
    (hf : DifferentiableAt ℝ f (freePrefix m y)) (hg : DifferentiableAt ℝ g (freePrefix n y))
    (h : (fun z => f (freePrefix m z)) =ᶠ[𝓝 y] (fun z => g (freePrefix n z))) :
    freeD m f (freePrefix (m + 1) y) = freeD n g (freePrefix (n + 1) y) := by
  have hzero : probe y 0 = y := by simp [probe]
  have hc : Continuous (probe y) := by unfold probe; fun_prop
  have ht : Tendsto (probe y) (𝓝 0) (𝓝 y) := by simpa only [hzero] using hc.tendsto 0
  have agree := ht.eventually h
  have df := hf.hasFDerivAt.comp_hasDerivAt_of_eq 0 (probe_deriv m y)
    (congrArg (freePrefix m) hzero.symm)
  have dg := hg.hasFDerivAt.comp_hasDerivAt_of_eq 0 (probe_deriv n y)
    (congrArg (freePrefix n) hzero.symm)
  exact df.unique (dg.congr_of_eventuallyEq agree)

/-- The inverse's true Cartan equation is invariant under an order-four change of representative. -/
private theorem dynamics_four {P : Plant} {j : MotionJet} (C : FlatChart P j)
    (g : FreeLevel 4 → State × Four)
    (hg : ∀ y, C.target.onOutput y → ContDiffAt ℝ ∞ g (freePrefix 4 y) ∧
      g (freePrefix 4 y) = C.inverse (freePrefix C.inverseLevel y))
    (y : OutputJet) (hy : C.target.onOutput y) :
    freeD 4 (fun z => (g z).1) (freePrefix 5 y) =
      P.rhs (g (freePrefix 4 y)).1 (g (freePrefix 4 y)).2 := by
  have hc : Continuous (freePrefix C.target.depth) := by unfold freePrefix; fun_prop
  have he : ∀ᶠ z in 𝓝 y, C.target.onOutput z :=
    (C.target.isOpen_base.preimage hc).mem_nhds hy
  have hD := freeD_congr_germ (f := fun z => (g z).1) (g := fun z => (C.inverse z).1) y
      (((hg y hy).1.differentiableAt (by simp)).fst)
      (((C.inverse_smooth y hy).differentiableAt (by simp)).fst)
      (he.mono fun z hz => congrArg Prod.fst (hg z hz).2)
  rw [hD, C.dynamics y hy, (hg y hy).2]
  rfl

/-- Split coordinates through order four; the base includes time and jets through order two. -/
private abbrev SplitFour := (FreeLevel 2 × Four) × Four

/-- Split order five has an independent additional copy of the four output derivatives. -/
private abbrev SplitFive := SplitFour × Four

/-- Convert the split fourth-level coordinates to the manuscript's finite-prefix indexing. -/
private def packFour : SplitFour →L[ℝ] FreeLevel 4 := LinearMap.toContinuousLinearMap
  { toFun := fun z => (z.1.1.1, ![z.1.1.2 0, z.1.1.2 1, z.1.1.2 2, z.1.2, z.2])
    map_add' := by
      intro a b
      refine Prod.ext ?_ ?_
      · rfl
      · funext i; fin_cases i <;> rfl
    map_smul' := by
      intro a b
      refine Prod.ext ?_ ?_
      · rfl
      · funext i; fin_cases i <;> rfl }

/-- Extract the split prefix through four, preserving the time component. -/
private def splitFour (y : OutputJet) : SplitFour := ((freePrefix 2 y, y.2 3), y.2 4)

/-- Extract the split prefix through five. -/
private def splitFive (y : OutputJet) : SplitFive := (splitFour y, y.2 5)

/-- Extend a split prefix with the reference tail, also for cylinders of depth greater than five. -/
private def extendFive (y : OutputJet) (z : SplitFive) : OutputJet :=
  (z.1.1.1.1, fun i => match i with
    | 0 => z.1.1.1.2 0 | 1 => z.1.1.1.2 1 | 2 => z.1.1.1.2 2
    | 3 => z.1.1.2 | 4 => z.1.2 | 5 => z.2 | k + 6 => y.2 (k + 6))

/-- Varying any finite prefix this way is continuous for the full output product topology. -/
private theorem continuous_extendFive (y : OutputJet) : Continuous (extendFive y) := by
  unfold extendFive
  refine Continuous.prodMk (by fun_prop) (continuous_pi fun i => ?_)
  rcases i with _ | _ | _ | _ | _ | _ | i <;> fun_prop

/-- The extension is centered at the original infinite jet, including its unrestricted tail. -/
private theorem extendFive_center (y : OutputJet) : extendFive y (splitFive y) = y := by
  refine Prod.ext ?_ ?_
  · rfl
  funext i
  rcases i with _ | _ | _ | _ | _ | _ | i <;> rfl

/-- The fourth prefix of the extension forgets the fifth coordinate. -/
private theorem prefix_extendFive (y : OutputJet) (z : SplitFive) :
    freePrefix 4 (extendFive y z) = packFour z.1 := by
  refine Prod.ext ?_ ?_
  · rfl
  funext i
  fin_cases i <;> rfl

/-- Project the raw state onto the position and all entries of the attitude matrix. -/
private def configProjection : State →L[ℝ] V3 × Mat3 :=
  ((ContinuousLinearMap.fst ℝ V3 V3).comp
    (ContinuousLinearMap.fst ℝ (V3 × V3) (Mat3 × V3))).prod
  ((ContinuousLinearMap.fst ℝ Mat3 V3).comp
    (ContinuousLinearMap.snd ℝ (V3 × V3) (Mat3 × V3)))

/-- The physical-time tangent to the base is (1, y', y'', y'''). -/
private def lowerDrift (z : FreeLevel 2 × Four) : FreeLevel 2 :=
  (1, ![z.1.2 1, z.1.2 2, z.2])

/-- Packing carries the split Cartan direction to the genuine fourth-level derivative vector. -/
private theorem packFour_tangent (y : OutputJet) (z : SplitFive) :
    packFour ((lowerDrift z.1.1, z.1.2), z.2) = cartanPrefix 4 (extendFive y z) := by
  refine Prod.ext ?_ ?_
  · rfl
  funext i
  fin_cases i <;> rfl

/-- Packing a full jet's split coordinates gives its actual fourth prefix. -/
private theorem packFour_split (y : OutputJet) : packFour (splitFour y) = freePrefix 4 y := by
  refine Prod.ext ?_ ?_
  · rfl
  · funext i; fin_cases i <;> rfl

/-- Prefix projection between two finite levels, including explicit physical time. -/
private def cut (m n : ℕ) (h : m ≤ n) (z : FreeLevel n) : FreeLevel m :=
  (z.1, fun i => z.2 ⟨i.val, lt_of_lt_of_le i.isLt (Nat.succ_le_succ h)⟩)

/-- Intersect the given cylinder with a fourth-prefix neighborhood using a common finite depth. -/
private theorem restrict_cylinder (U : Cylinder FreeLevel) (y : OutputJet) (hy : U.onOutput y)
    (O : Set (FreeLevel 4)) (hO : IsOpen O) (ho : freePrefix 4 y ∈ O) :
    ∃ V : Cylinder FreeLevel, V.onOutput y ∧
      ∀ z, V.onOutput z → U.onOutput z ∧ freePrefix 4 z ∈ O := by
  let k := max U.depth 4
  let up := cut U.depth k (le_max_left _ _)
  let four := cut 4 k (le_max_right _ _)
  have hUp : Continuous up := by unfold up cut; fun_prop
  have hFour : Continuous four := by unfold four cut; fun_prop
  exact ⟨⟨k, up ⁻¹' U.base ∩ four ⁻¹' O, (U.isOpen_base.preimage hUp).inter (hO.preimage hFour)⟩,
    ⟨hy, ho⟩, fun _ hz => hz⟩

/-- The first implication of round9 §6.1 at every output jet of every allowed chart. -/
theorem orderFour_configuration : OrderFourConfigurationStatement := by
  intro P j C hq y hy
  obtain ⟨g, hg⟩ := hq
  let state : SplitFour → State := fun z => (g (packFour z)).1
  let input : SplitFour → Four := fun z => (g (packFour z)).2
  -- Hold only the tail above five fixed; the original cylinder may have arbitrary depth.
  have hpre : Continuous (freePrefix C.target.depth) := by unfold freePrefix; fun_prop
  have hdom : ∀ᶠ a in 𝓝 (splitFive y), C.target.onOutput (extendFive y a) := by
    apply (C.target.isOpen_base.preimage (hpre.comp (continuous_extendFive y))).mem_nhds
    change freePrefix C.target.depth (extendFive y (splitFive y)) ∈ C.target.base
    rw [extendFive_center]
    exact hy
  have hsec : Continuous (fun z : SplitFour => (z, y.2 5)) := continuous_id.prodMk continuous_const
  have hs : ∀ᶠ z in 𝓝 (splitFour y), ContDiffAt ℝ ∞ state z := by
    filter_upwards [(hsec.tendsto (splitFour y)).eventually hdom] with z hz
    have hreg := (hg _ hz).1
    rw [prefix_extendFive] at hreg
    exact hreg.fst.comp z packFour.contDiff.contDiffAt
  have he : ∀ᶠ a : SplitFive in 𝓝 (splitFive y),
      fderiv ℝ state a.1 ((lowerDrift a.1.1, a.1.2), a.2) = P.rhs (state a.1) (input a.1) := by
    filter_upwards [hdom] with a ha
    have hreg := (hg _ ha).1
    rw [prefix_extendFive] at hreg
    have dyn := dynamics_four C g hg (extendFive y a) ha
    change fderiv ℝ (fun x => (g x).1) (freePrefix 4 (extendFive y a))
      (cartanPrefix 4 (extendFive y a)) = _ at dyn
    rw [prefix_extendFive, ← packFour_tangent] at dyn
    have ds := (hreg.fst.differentiableAt (by simp)).hasFDerivAt.comp a.1 packFour.hasFDerivAt
    exact (congrArg (fun L : SplitFour →L[ℝ] State => L ((lowerDrift a.1.1, a.1.2), a.2))
      ds.fderiv).trans dyn
  -- Newton--Euler gives p' and R' as functions of state alone, for every raw rotor vector.
  obtain ⟨q, hsmooth, heq⟩ := configuration_lowers_twice state input P.rhs configProjection
    (fun x => (x.1.2, x.2.1 * hat x.2.2)) (fun _ _ => rfl) lowerDrift
    (freePrefix 2 y) (y.2 3) (y.2 4) (y.2 5) hs he
  have hlow : Continuous (fun z : SplitFour => z.1.1) := continuous_fst.comp continuous_fst
  have both := ((hlow.tendsto (splitFour y)).eventually hsmooth).and heq
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp both
  let split : FreeLevel 4 → SplitFour := fun z => ((cut 2 4 (by decide) z, z.2 3), z.2 4)
  have hsplit : Continuous split := by unfold split cut; fun_prop
  obtain ⟨V, hVy, hV⟩ := restrict_cylinder C.target y hy
    (split ⁻¹' ball (splitFour y) r) (Metric.isOpen_ball.preimage hsplit) (mem_ball_self hr)
  refine ⟨V, q, hVy, ?_⟩
  intro z hz
  obtain ⟨htarget, hin⟩ := hV z hz
  have h := hball (a := splitFour z) hin
  refine ⟨htarget, h.1, h.2.symm.trans ?_⟩
  change configProjection (g (packFour (splitFour z))).1 = _
  rw [packFour_split, (hg z htarget).2]
  rfl

end RigidBodyFlatness.OrderBridge
