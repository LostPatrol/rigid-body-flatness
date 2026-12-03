/- Analytic Newton–Euler motions realizing arbitrary finite prefixes of the four raw inputs. -/
module
public import RigidBodyFlatness.M5AnalyticLift
import all RigidBodyFlatness.AttitudePatch
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace RigidBodyFlatness.M6
open Matrix Filter
open scoped Topology ContDiff Matrix.Norms.Elementwise

/-- Taylor polynomial of the raw rotor forces in time measured from the center. -/
private def rotorPolynomial (j : MotionData) (n : ℕ) (s : ℝ) : Four :=
  ∑ k ∈ Finset.range (n+1), (s^k / (k.factorial : ℝ)) • j.rotor k

/-- The factorial convention reproduces derivative values, including the zeroth input. -/
private theorem rotorPolynomial_deriv (j : MotionData) (n k : ℕ) (hk : k ≤ n) :
    iteratedDeriv k (rotorPolynomial j n) 0 = j.rotor k := by
  unfold rotorPolynomial
  rw [iteratedDeriv_fun_sum (fun i _ => by fun_prop)]
  have term (i : ℕ) : iteratedDeriv k (fun s : ℝ => (s^i / (i.factorial : ℝ)) • j.rotor i) 0 =
      if k = i then j.rotor i else 0 := by
    rw [iteratedDeriv_smul_const (by fun_prop), iteratedDeriv_div_const, iteratedDeriv_fun_pow_zero]
    split_ifs with hi <;> simp_all [Nat.factorial_ne_zero]
  simp_rw [term]
  simp [Finset.mem_range.mpr (Nat.lt_succ_of_le hk)]

/-- Analyticity of the original raw vector field follows from its polynomial coordinates. -/
private theorem analytic_rhs (P : Plant) (z : State × Four) :
    AnalyticAt ℝ (fun q : State × Four => P.rhs q.1 q.2) z := by
  have hHat : ContDiffAt ℝ ω (fun q : State × Four => hat q.1.2.2) z := by
    apply contDiffAt_pi.mpr; intro i; apply contDiffAt_pi.mpr; intro l
    fin_cases i <;> fin_cases l <;> simp [hat] <;> fun_prop
  have hCross : ContDiffAt ℝ ω (fun q : State × Four =>
      crossProduct q.1.2.2 (P.inertia.mulVec q.1.2.2)) z := by
    apply contDiffAt_pi.mpr; intro i
    fin_cases i <;> simp [cross_apply, mulVec, dotProduct] <;> fun_prop
  apply ContDiffAt.analyticAt
  unfold Plant.rhs
  refine (ContDiffAt.prodMk (by fun_prop) ?_).prodMk (ContDiffAt.prodMk ?_ ?_)
  · apply contDiffAt_pi.mpr; intro i
    simp only [Pi.add_apply, Pi.smul_apply, mulVec, dotProduct]
    fun_prop
  · apply contDiffAt_pi.mpr; intro i; apply contDiffAt_pi.mpr; intro l
    simp only [Matrix.mul_apply]
    fun_prop
  · apply contDiffAt_pi.mpr; intro i
    simp only [mulVec, dotProduct, Pi.sub_apply]
    fun_prop

/-- A physical initial attitude stays proper along the local rotation equation. -/
private theorem proper_rotation_germ (R : ℝ → Mat3) (w : ℝ → V3) (h₀ : ProperRotation (R 0))
    (hd : ∀ᶠ s in 𝓝 0, HasDerivAt R (R s * hat (w s)) s) :
    ∀ᶠ s in 𝓝 0, ProperRotation (R s) := by
  let Q (s : ℝ) := (R 0)ᵀ * R s
  have hQ : ∀ᶠ s in 𝓝 0, HasDerivAt Q (Q s * hat (w s)) s := by
    filter_upwards [hd] with s hs
    simpa [Q, Matrix.mul_assoc] using M2.derivAt_matMul (hasDerivAt_const s (R 0)ᵀ) hs
  filter_upwards [M5.proper_of_rotation_ode Q w h₀.1 hQ] with s hs
  have h := M2.rotation_mul h₀ hs
  have hleft : R 0 * (R 0)ᵀ = 1 := (M2.rotation_transpose h₀).1
  simpa only [Q, ← Matrix.mul_assoc, hleft, one_mul] using h

/-- Every finite raw prefix has a real-analytic realization at the original time and initial state. -/
theorem analytic_same_prefix (P : Plant) (j : MotionJet) (n : ℕ) :
    ∃ z : MotionJet, motionPrefix n z.val = motionPrefix n j.val ∧ AnalyticAtJet P z := by
  let u := rotorPolynomial j.val n
  have hu (s : ℝ) : AnalyticAt ℝ u s := by
    apply ContDiffAt.analyticAt
    change ContDiffAt ℝ ω (fun s : ℝ => ∑ k ∈ Finset.range (n+1),
      (s^k / (k.factorial : ℝ)) • j.val.rotor k) s
    fun_prop
  let f (q : ℝ × State) := P.rhs q.2 (u q.1)
  have hu' : AnalyticAt ℝ (fun q : ℝ × State => u q.1) (0,j.val.state) :=
    AnalyticAt.comp (g := u) (f := Prod.fst) (x := (0,j.val.state)) (hu 0) analyticAt_fst
  have hf : AnalyticAt ℝ f (0,j.val.state) :=
    (analytic_rhs P _).comp (f := fun q : ℝ × State => (q.2,u q.1))
      (analyticAt_snd.prod hu')
  obtain ⟨x,hx,ha,hd⟩ := M5.AnalyticODE.exists_analytic_timeCurve f j.val.state hf
  have hr : ProperRotation (x 0).2.1 := hx ▸ j.property
  have hR := proper_rotation_germ (fun s => (x s).2.1) (fun s => (x s).2.2) hr
    (hd.mono fun s h => h.snd.fst)
  let t₀ := j.val.time
  let z : MotionJet := ⟨⟨t₀,j.val.state,fun k => iteratedDeriv k u 0⟩,j.property⟩
  refine ⟨z,Prod.ext rfl (funext fun i => rotorPolynomial_deriv j.val n i.val (by omega)),?_⟩
  have shift (t : ℝ) : HasDerivAt (fun r => r-t₀) 1 t := (hasDerivAt_id t).sub_const t₀
  have near : Tendsto (fun r => r-t₀) (𝓝 t₀) (𝓝 0) := by
    simpa only [sub_self] using (shift t₀).continuousAt.tendsto
  obtain ⟨I,hI,hopen,hcenter⟩ := mem_nhds_iff.mp (near.eventually (ha.eventually_analyticAt.and (hd.and hR)))
  refine ⟨I,fun t => x (t-t₀),fun t => u (t-t₀),hopen,hcenter,?_,?_,?_,?_,?_⟩
  · exact fun t ht => (hI ht).1.comp (f := fun r : ℝ => r-t₀) (x := t) (analyticAt_id.sub analyticAt_const)
  · exact fun t _ => (hu _).comp (f := fun r : ℝ => r-t₀) (x := t) (analyticAt_id.sub analyticAt_const)
  · change x (t₀-t₀) = j.val.state
    rwa [sub_self]
  · intro k
    simp only [z, iteratedDeriv_comp_sub_const, sub_self]
  · intro t ht
    refine ⟨(hI ht).2.2,?_⟩
    have d := (hI ht).2.1
    have p : HasDerivAt (fun s => (x s).1.1) (f (t-t₀,x (t-t₀))).1.1 (t-t₀) := d.fst.fst
    have v : HasDerivAt (fun s => (x s).1.2) (f (t-t₀,x (t-t₀))).1.2 (t-t₀) := d.fst.snd
    have R : HasDerivAt (fun s => (x s).2.1) (f (t-t₀,x (t-t₀))).2.1 (t-t₀) := d.snd.fst
    have w : HasDerivAt (fun s => (x s).2.2) (f (t-t₀,x (t-t₀))).2.2 (t-t₀) := d.snd.snd
    exact ((p.comp_sub_const t t₀).prodMk (v.comp_sub_const t t₀)).prodMk
      ((R.comp_sub_const t t₀).prodMk (w.comp_sub_const t t₀))

end RigidBodyFlatness.M6
