/- Independent vertical variations on the actual finite free-jet germ ring and their Cartan commutators. -/
module
public import RigidBodyFlatness.M3NecessaryCommute
public import RigidBodyFlatness.M3Spaces
import Mathlib.Tactic

@[expose] public section
noncomputable section
open Filter
open scoped Topology ContDiff Matrix.Norms.Elementwise
namespace RigidBodyFlatness.M4.Lower
open M3 M3.Necessary
variable {y : OutputJet}

/-- Make a finite free observable from its actual function on the full output jet. -/
def germOf {f : OutputJet → ℝ} (hf : Observable y f) : FreeObs y :=
  ⟨Germ.ofFun f,by
    obtain ⟨n,g,hs,he⟩ := hf
    exact ⟨n,g,hs,Germ.coe_eq.mpr he.symm⟩⟩

/-- The center value is independent of the choice of representative. -/
theorem germOf_eval {f : OutputJet → ℝ} (hf : Observable y f) : freeGeometry.eval y (germOf hf) = f y := rfl

/-- A ring observable always has an actual finite smooth representative on the full output jets. -/
theorem exists_germOf (a : FreeObs y) : ∃ (f : OutputJet → ℝ) (hf : Observable y f), germOf hf = a := by
  obtain ⟨n,g,hs,he⟩ := a.property
  exact ⟨fun z => g (freePrefix n z), ⟨n,g,hs,.rfl⟩,Subtype.ext he⟩

/-- The pointwise M3 Cartan probe and the differential ring induce the same local scalar function. -/
theorem D_germOf {f : OutputJet → ℝ} (hf : Observable y f) :
    freeGeometry.D y (germOf hf) = germOf hf.total := by
  obtain ⟨n,g,hs,he⟩ := hf
  apply Subtype.ext
  change freeGeometry.germD y (Germ.ofFun f) = Germ.ofFun (total f)
  rw [show Germ.ofFun f = freeGeometry.represented y g from Germ.coe_eq.mpr he,
    freeGeometry.germD_rep y g hs]
  apply Germ.coe_eq.mpr
  apply EventuallyEq.trans _ (total_congr he).symm
  filter_upwards [hs] with z hz
  exact ((timeLine_curve z).deriv n g (hz.differentiableAt (by simp))).deriv.symm

/-- Directional differentiation along a fixed freely variable output derivative. -/
def germVert (k : ℕ) (u : Four) (a : Germ (𝓝 y) ℝ) : Germ (𝓝 y) ℝ :=
  a.liftOn (fun f => Germ.ofFun (vert k u f)) (fun _ _ he => Germ.coe_eq.mpr (vert_congr he k u))

/-- The vertical derivative remains finite and smooth. -/
def vertical (k : ℕ) (u : Four) (a : FreeObs y) : FreeObs y :=
  ⟨germVert k u a.val,by
    obtain ⟨f,hf,rfl⟩ := exists_germOf a
    exact (germOf (hf.vert k u)).property⟩

/-- Vertical differentiation respects sums of scalar observable germs. -/
theorem vertical_add (k : ℕ) (u : Four) (a b : FreeObs y) :
    vertical k u (a+b) = vertical k u a + vertical k u b := by
  obtain ⟨f,hf,rfl⟩ := exists_germOf a
  obtain ⟨g,hg,rfl⟩ := exists_germOf b
  exact Subtype.ext (Germ.coe_eq.mpr ((hf.near.and hg.near).mono fun _ h => vert_add h.1 h.2 k u))

/-- Independent free slots obey the product rule on germ representatives. -/
theorem vertical_mul (k : ℕ) (u : Four) (a b : FreeObs y) :
    vertical k u (a*b) = a * vertical k u b + b * vertical k u a := by
  obtain ⟨f,hf,rfl⟩ := exists_germOf a
  obtain ⟨g,hg,rfl⟩ := exists_germOf b
  apply Subtype.ext; apply Germ.coe_eq.mpr
  filter_upwards [hf.near,hg.near] with z h₁ h₂
  simpa only [smul_eq_mul,mul_comm] using (vert_smul h₁ h₂ k u)

/-- Independent output variations annihilate constant scalar germs. -/
theorem vertical_const (k : ℕ) (u : Four) (a : ℝ) :
    vertical (y:=y) k u (algebraMap ℝ _ a) = 0 :=
  Subtype.ext (Germ.coe_eq.mpr (.of_forall fun _ => deriv_const _ _))

/-- The k-th vertical partial is a derivation on precisely the smooth finite-jet observable ring. -/
def V (y : OutputJet) (k : ℕ) (u : Four) : Derivation ℝ (FreeObs y) (FreeObs y) where
  toFun := vertical k u
  map_add' := vertical_add k u
  map_smul' c a := by simp only [Algebra.smul_def,RingHom.id_apply,vertical_mul,vertical_const,mul_zero,add_zero]
  map_one_eq_zero' := by simpa using vertical_const (y:=y) k u 1
  leibniz' := vertical_mul k u

/-- On every actual finite function these partials are the derivatives used by M3. -/
theorem V_germOf (k : ℕ) (u : Four) {f : OutputJet → ℝ} (hf : Observable y f) :
    V y k u (germOf hf) = germOf (hf.vert k u) := rfl

/-- The commutator with physical time lowers the free derivative index by one. -/
theorem V_D (k : ℕ) (u : Four) (a : FreeObs y) :
    V y (k+1) u (freeGeometry.D y a) = V y k u a + freeGeometry.D y (V y (k+1) u a) := by
  obtain ⟨f,hf,rfl⟩ := exists_germOf a
  rw [D_germOf,V_germOf,V_germOf,V_germOf,D_germOf]
  exact Subtype.ext (Germ.coe_eq.mpr (hf.near.mono fun _ hx => vert_total f hx k u))

/-- Constant vertical partials commute by symmetry of the second derivative of a finite representative. -/
theorem V_comm (k l : ℕ) (u v : Four) (a : FreeObs y) :
    V y k u (V y l v a) = V y l v (V y k u a) := by
  obtain ⟨n,g,hs,ha⟩ := a.property
  let rep : ℕ → Four → FreeLevel n → ℝ := fun i w z => fderiv ℝ g z (slot n i w)
  have first (i : ℕ) (w : Four) : (V y i w a).val = freeGeometry.represented y (rep i w) := by
    change germVert i w a.val = _
    rw [← ha]
    exact Germ.coe_eq.mpr (hs.mono fun _ hz => vert_rep n i w g _ (hz.differentiableAt (by simp)))
  have second (i l : ℕ) (v w : Four) : (V y i v (V y l w a)).val =
      Germ.ofFun (fun z => fderiv ℝ (fderiv ℝ g) (freePrefix n z) (slot n i v) (slot n l w)) := by
    change germVert i v (V y l w a).val = _
    rw [first]
    apply Germ.coe_eq.mpr
    filter_upwards [hs] with z hz
    let x := freePrefix n z
    change ContDiffAt ℝ ∞ g (freePrefix n z) at hz
    have hd := ((hz.fderiv_right (m:=1) (by simp)).differentiableAt (by simp)).hasFDerivAt
    have hrep := hd.clm_apply (hasFDerivAt_const (slot n l w) x)
    change vert i v (fun z => rep l w (freePrefix n z)) z = _
    rw [vert_rep _ _ _ _ _ hrep.differentiableAt,hrep.fderiv]
    simp
  apply Subtype.ext
  rw [second,second]
  exact Germ.coe_eq.mpr (hs.mono fun _ hz => (hz.isSymmSndFDerivAt (by simp)).eq _ _)

/-- A finite observable through order n is annihilated by every higher vertical derivative. -/
theorem V_high (a : FreeObs y) {n k : ℕ} (hn : freeGeometry.HasLevel y a.val n) (hk : n < k) (u : Four) :
    V y k u a = 0 := by
  obtain ⟨g,hs,hg⟩ := hn
  apply Subtype.ext; change germVert k u a.val = 0; rw [← hg]
  have hslot : slot n k u = 0 := by
    refine Prod.ext rfl (funext fun l => ?_)
    simp [slot,show l.val ≠ k by have := l.isLt; omega]
  exact Germ.coe_eq.mpr (hs.mono fun _ h => (vert_rep n k u g _ (h.differentiableAt (by simp))).trans
    (by simp [hslot]))

/-- The coefficient of D⁴y in D² of an order-two observable. -/
theorem fourth_coeff (a : FreeObs y) (ha : freeGeometry.HasLevel y a.val 2) (u : Four) :
    V y 4 u (freeGeometry.D y (freeGeometry.D y a)) = V y 2 u a := by
  rw [V_D 3,V_D 2,V_D 3,V_high a ha (by decide : 2<3) u,V_high a ha (by decide : 2<4) u]
  simp

/-- The second vertical derivative in D³y gives twice the Hessian in the D²y direction. -/
theorem third_square (a : FreeObs y) (ha : freeGeometry.HasLevel y a.val 2) (u : Four) :
    V y 3 u (V y 3 u (freeGeometry.D y (freeGeometry.D y a))) = 2 * V y 2 u (V y 2 u a) := by
  have z := V_high a ha (by decide : 2<3) u
  rw [V_D 2,V_D 1,V_D 2,z,map_zero,add_zero,map_add,map_add,V_D 2,V_comm 3 1,V_comm 3 2,z]
  simp only [map_zero,add_zero,zero_add]
  ring

end RigidBodyFlatness.M4.Lower
