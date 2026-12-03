/- Finite open cylinders in the free product topology and the physical rotation subspace topology. -/
module
public import RigidBodyFlatness.M3Spaces
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace RigidBodyFlatness.M3
open Filter Set Topology
open scoped Topology ContDiff Matrix.Norms.Elementwise Classical

/-- Ambient prefix for either base space. -/
def rawPrefix {B : Type*} (n : ℕ) (z : B × (ℕ → Four)) : Level B n :=
  (z.1, fun i => z.2 i.val)

/-- A continuous right inverse of the finite prefix projection, with arbitrary higher inputs set to zero. -/
def zeroExtension {B : Type*} (n : ℕ) (q : Level B n) : B × (ℕ → Four) :=
  (q.1, fun k => if h : k < n+1 then q.2 ⟨k,h⟩ else 0)

/-- Extension preserves all specified finite data. -/
theorem prefix_zeroExtension {B : Type*} (n : ℕ) (q : Level B n) :
    rawPrefix n (zeroExtension n q) = q := by
  refine Prod.ext rfl (funext fun i => ?_)
  change (if h : i.val < n+1 then q.2 ⟨i.val,h⟩ else 0) = q.2 i
  rw [dite_eq_left i.isLt]

/-- The zero tail section is continuous for the infinite product topology. -/
theorem continuous_zeroExtension {B : Type*} [TopologicalSpace B] (n : ℕ) :
    Continuous (zeroExtension (B := B) n) := by
  apply Continuous.prodMk continuous_fst (continuous_pi fun i => ?_)
  by_cases h : i < n+1
  · simp only [dite_eq_left h]
    fun_prop
  · simpa [zeroExtension, h] using (continuous_const : Continuous (fun _ : Level B n => (0 : Four)))

/-- A neighborhood in the full product contains one cylinder over an initial finite interval. -/
theorem cylinder_basis {B : Type} [TopologicalSpace B] (x : B × (ℕ → Four))
    {s : Set (B × (ℕ → Four))} (hs : s ∈ 𝓝 x) :
    ∃ U : Cylinder (Level B), rawPrefix U.depth x ∈ U.base ∧
      ∀ z, rawPrefix U.depth z ∈ U.base → z ∈ s := by
  obtain ⟨u,v,hu,hux,hv,hvx,hus⟩ := mem_nhds_prod_iff'.mp hs
  obtain ⟨I,A,hA,hsub⟩ := isOpen_pi_iff.mp hv x.2 hvx
  let n := I.sup id
  let ix : I → Fin (n+1) := fun i => ⟨i.val, Nat.lt_succ_of_le (Finset.le_sup i.property : id i.val ≤ n)⟩
  let W : Set (Level B n) := Prod.fst ⁻¹' u ∩ ⋂ i : I, {q : Level B n | q.2 (ix i) ∈ A i}
  have ho : IsOpen W := (hu.preimage continuous_fst).inter <| isOpen_iInter_of_finite (fun i =>
    ((hA i i.property).1.preimage ((continuous_apply _).comp continuous_snd)))
  refine ⟨⟨n,W,ho⟩, ⟨hux, mem_iInter.mpr fun i => (hA i i.property).2⟩, ?_⟩
  intro z hz
  exact hus ⟨hz.1, hsub (fun i hi => mem_iInter.mp hz.2 ⟨i,hi⟩)⟩

/-- Restriction to physical rotations induces the expected topology on the source jets. -/
theorem physical_inducing : IsInducing (fun z : MotionJet => motionCoordinates z.val) :=
  coordinates_inducing.comp IsEmbedding.subtypeVal.isInducing

/-- A local source property holds on a finite open ambient cylinder through the physical reference. -/
theorem source_cylinder {j : MotionJet} {p : MotionJet → Prop} (hp : ∀ᶠ z in 𝓝 j, p z) :
    ∃ U : Cylinder MotionLevel, U.onMotion j.val ∧ ∀ z : MotionJet, U.onMotion z.val → p z := by
  rw [physical_inducing.nhds_eq_comap] at hp
  obtain ⟨s, hs, hsub⟩ := (Filter.mem_comap.mp hp)
  obtain ⟨U,hU,h⟩ := cylinder_basis (motionCoordinates j.val) hs
  exact ⟨U,hU,fun z hz => hsub (h _ hz)⟩

/-- A local free-output property holds on a cylinder admitting arbitrary higher derivatives. -/
theorem target_cylinder {y : OutputJet} {p : OutputJet → Prop} (hp : ∀ᶠ z in 𝓝 y, p z) :
    ∃ U : Cylinder FreeLevel, U.onOutput y ∧ ∀ z, U.onOutput z → p z :=
  cylinder_basis y hp

/-- An open free-jet set whose membership only uses level n is exactly a single open cylinder. -/
theorem target_saturated_cylinder (n : ℕ) (s : Set OutputJet) (hs : IsOpen s)
    (sat : ∀ y z, freePrefix n y = freePrefix n z → (y ∈ s ↔ z ∈ s)) :
    ∃ U : Cylinder FreeLevel, ∀ y, U.onOutput y ↔ y ∈ s := by
  refine ⟨⟨n,zeroExtension n ⁻¹' s,hs.preimage (continuous_zeroExtension n)⟩, ?_⟩
  intro y
  exact sat _ _ (prefix_zeroExtension n (freePrefix n y))

/-- An open saturated set on the physical subspace has an ambient finite open representative. -/
theorem source_saturated_cylinder (n : ℕ) (s : Set MotionJet) (hs : IsOpen s)
    (sat : ∀ y z : MotionJet, motionPrefix n y.val = motionPrefix n z.val → (y ∈ s ↔ z ∈ s)) :
    ∃ U : Cylinder MotionLevel, ∀ z : MotionJet, U.onMotion z.val ↔ z ∈ s := by
  obtain ⟨V,hV,h⟩ := physical_inducing.isOpen_iff.mp hs
  refine ⟨⟨n,zeroExtension n ⁻¹' V,hV.preimage (continuous_zeroExtension n)⟩, ?_⟩
  intro z
  let w := zeroExtension n (motionPrefix n z.val)
  let z' : MotionJet := ⟨⟨w.1.1,w.1.2,w.2⟩,z.property⟩
  have hz : z' ∈ s ↔ z ∈ s := sat _ _ (prefix_zeroExtension n (motionPrefix n z.val))
  change w ∈ V ↔ z ∈ s
  exact (show w ∈ V ↔ z' ∈ s from h ▸ Iff.rfl).trans hz

end RigidBodyFlatness.M3
