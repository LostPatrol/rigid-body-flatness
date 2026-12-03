/- Round9's perturbation in two true inertial slope coordinates, on a physical attitude patch.
The spin is retained and both directions of the local attitude chart enter the proof. -/
module
public import RigidBodyFlatness.M6PerturbMinor
public import RigidBodyFlatness.M3Physical
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace RigidBodyFlatness.M6
open Matrix Filter PowerSeries M3
open scoped Topology ContDiff Matrix.Norms.Elementwise

/-- The two time monomials are added to different measured slope components. -/
def slopeBump (N : ℕ) (ε : ℝ) (f : ℝ → Two) (t : ℝ) : Two :=
  f t+t^(N+2) • ![ε,0]+t^(N+5) • ![0,ε]

private theorem bump_smooth (N : ℕ) (ε : ℝ) {f : ℝ → Two} {t : ℝ} (hf : ContDiffAt ℝ ∞ f t) :
    ContDiffAt ℝ ∞ (slopeBump N ε f) t := by unfold slopeBump; fun_prop

/-- Normalized orders N+2 and N+5 leave all derivatives through N+1 fixed, at elapsed time zero. -/
theorem bump_prefix (N : ℕ) (ε : ℝ) {f : ℝ → Two} (hf : ContDiffAt ℝ ∞ f 0) :
    JetEq (N+1) (slopeBump N ε f) f := by
  intro k hk
  have term (v : Two) (d : ℕ) (hd : k<d) : iteratedDeriv k (fun t : ℝ => t^d • v) 0=0 := by
    rw [iteratedDeriv_smul_const (by fun_prop),iteratedDeriv_fun_pow_zero,ite_eq_right hd.ne]; simp
  have h₁ : ContDiffAt ℝ ∞ (fun t : ℝ => t^(N+2) • (![ε,0] : Two)) 0 := by fun_prop
  have h₂ : ContDiffAt ℝ ∞ (fun t : ℝ => t^(N+5) • (![0,ε] : Two)) 0 := by fun_prop
  change iteratedDeriv k (fun t : ℝ => f t+t^(N+2) • ![ε,0]+t^(N+5) • ![0,ε]) 0=_
  rw [iteratedDeriv_fun_add ((hf.add h₁).of_le (by simp)) (h₂.of_le (by simp)),
    iteratedDeriv_fun_add (hf.of_le (by simp)) (h₁.of_le (by simp)),term _ _ (by omega),
    term _ _ (by omega),add_zero,add_zero]

/-- The reconstructed rotation agrees through N+1, while the M1 six-column determinant
prevents every nonzero affine annihilator of its normalized physical thrust axis. -/
theorem perturb_rotation (P : Plant) (R : ℝ → Mat3) (N : ℕ) (hN : 2≤N)
    (hp : ∀ᶠ t in 𝓝 0, ProperRotation (R t)) (hr : ∀ᶠ t in 𝓝 0, ContDiffAt ℝ ∞ R t) :
    ∃ S : ℝ → Mat3, JetEq (N+1) S R ∧ (∀ᶠ t in 𝓝 0, ProperRotation (S t) ∧ ContDiffAt ℝ ∞ S t) ∧
      ∀ j : MotionJet, (∀ k, axisSeries P j.val k=timeTaylor (fun t => (S t *ᵥ P.axis) k)) → axisRank P j=6 := by
  let axis (r : Mat3) := r *ᵥ P.axis
  have ax : ContDiff ℝ ∞ axis := by apply contDiff_pi.mpr; intro l; simp [axis,mulVec,dotProduct]; fun_prop
  let b (t : ℝ) := axis (R t)
  have bs {t : ℝ} (h : ContDiffAt ℝ ∞ R t) : ContDiffAt ℝ ∞ b t := ax.contDiffAt.comp t h
  have bu {t : ℝ} (h : ProperRotation (R t)) : b t ⬝ᵥ b t=1 := (M2.rotation_dot h _ _).trans (M2.axis_unit P)
  obtain ⟨i,hn⟩ : ∃ k, b 0 k≠0 := by
    by_contra! hz
    have e := bu hp.self_of_nhds
    rw [show b 0=0 from funext hz,zero_dotProduct] at e; exact zero_ne_one e
  obtain ⟨side,hside⟩ : ∃ side : Bool, M2.OnSide side (b 0 i) := by
    rcases lt_or_gt_of_ne hn with e|e; exact ⟨false,e⟩; exact ⟨true,e⟩
  have bc : ContinuousAt (fun t => b t i) 0 := (continuous_apply i).continuousAt.comp (bs hr.self_of_nhds).continuousAt
  have near : ∀ᶠ t in 𝓝 0, M2.OnSide side (b t i) := by cases side <;>
    first | exact bc.eventually_lt continuousAt_const hside | exact continuousAt_const.eventually_lt bc hside
  let A := M2.attitudePatch P.axis (R 0) (M2.axis_unit P) hp.self_of_nhds
  let f (t : ℝ) := slopes i (b t)
  let χ (t : ℝ) := A.spin (R t)
  have src : ∀ᶠ t in 𝓝 0, R t ∈ A.source := hr.self_of_nhds.continuousAt (A.source_open.mem_nhds A.reference_mem)
  have fs : ∀ᶠ t in 𝓝 0, ContDiffAt ℝ ∞ f t := by
    filter_upwards [hr,bc.eventually_ne hn] with t rs en; exact (slopes_smooth i en).comp t (bs rs)
  have cs : ∀ᶠ t in 𝓝 0, ContDiffAt ℝ ∞ χ t := by
    filter_upwards [hr,src] with t rs ins; exact (A.spin_smooth _ ins).comp t rs
  let f₁ (k : ℕ) := coeff k (timeTaylor (fun t => f t 0))
  let f₂ (k : ℕ) := coeff k (timeTaylor (fun t => f t 1))
  obtain ⟨ε,_,_,hm⟩ := Perturbation.exists_small_nonzero_minor N hN f₁ f₂ 1 zero_lt_one
  let g := slopeBump N ε f
  let E (q : Two × ℝ) := (slopeAxis i side q.1,q.2)
  let D := A.decode ∘ E
  have se : ContDiff ℝ ∞ E := ((slopeAxis_smooth i side).comp contDiff_fst).prodMk contDiff_snd
  have eg := bump_prefix N ε fs.self_of_nhds
  have gl : g 0=f 0 := eg.value
  have gs : ∀ᶠ t in 𝓝 0, ContDiffAt ℝ ∞ g t := fs.mono fun t a => bump_smooth N ε a
  have sideaxis {t : ℝ} (p : ProperRotation (R t)) (h : M2.OnSide side (b t i)) :
      slopeAxis i side (f t)=b t := slopeAxis_slopes i (bu p) h
  have into : E (g 0,χ 0) ∈ A.target := by
    change (slopeAxis i side (g 0),χ 0) ∈ A.target
    rw [gl,sideaxis hp.self_of_nhds hside]; exact A.forward_into _ A.reference_mem hp.self_of_nhds
  have ins : ∀ᶠ t in 𝓝 0, E (g t,χ t) ∈ A.target :=
    (se.continuous.continuousAt.comp (gs.self_of_nhds.prodMk cs.self_of_nhds).continuousAt) (A.target_open.mem_nhds into)
  let S (t : ℝ) := D (g t,χ t)
  have dsm {q : Two × ℝ} (hi : E q∈A.target) : ContDiffAt ℝ ∞ D q := (A.decode_smooth _ hi).comp q se.contDiffAt
  have Sreg : ∀ᶠ t in 𝓝 0, ProperRotation (S t) ∧ ContDiffAt ℝ ∞ S t := by
    filter_upwards [ins,gs,cs] with t h tg tc
    exact ⟨A.decode_proper _ h (slopeAxis_unit _ _ _),(dsm h).comp (f:=fun q => (g q,χ q)) t (tg.prodMk tc)⟩
  have orig : (fun t => D (f t,χ t)) =ᶠ[𝓝 0] R := by
    filter_upwards [hp,src,near] with t p s h
    change A.decode (slopeAxis i side (f t),χ t)=R t
    rw [sideaxis p h]; exact A.decode_encode _ s p
  have initialEq : JetEq (N+1) S R := by
    have both := eg.pair (show JetEq (N+1) χ χ from fun _ _ => rfl) gs.self_of_nhds fs.self_of_nhds
      cs.self_of_nhds cs.self_of_nhds
    have Eeq := both.map D (dsm into) (gs.self_of_nhds.prodMk cs.self_of_nhds) (fs.self_of_nhds.prodMk cs.self_of_nhds)
    exact fun k hk => (Eeq k hk).trans ((orig.iteratedDeriv k).self_of_nhds)
  refine ⟨S,initialEq,Sreg,fun j hj => ?_⟩
  let B (t : ℝ) := S t *ᵥ P.axis
  have Bsm : ContDiffAt ℝ ∞ B 0 := ax.contDiffAt.comp 0 Sreg.self_of_nhds.2
  have hb : B 0 i≠0 := by change (S 0 *ᵥ P.axis) i≠0; rw [initialEq.value]; exact hn
  have bh : ∀ᶠ t in 𝓝 0, B t i≠0 := ((continuous_apply i).continuousAt.comp Bsm.continuousAt).eventually_ne hb
  have ratios (l : Fin 2) : (fun t => B t (i.succAbove l)) =ᶠ[𝓝 0] fun t => g t l*B t i := by
    filter_upwards [ins,bh] with t ht h
    have a := congrArg Prod.fst (A.encode_decode _ ht (slopeAxis_unit i side (g t)))
    change B t=slopeAxis i side (g t) at a
    have fge : slopes i (B t)=g t := a ▸ slopes_slopeAxis _ _ _
    exact (div_eq_iff h).mp (congrFun fge l)
  have comp (l : Fin 2) : ContDiffAt ℝ ∞ (fun t => g t l) 0 := (contDiff_apply ℝ _ l).contDiffAt.comp _ gs.self_of_nhds
  have src_comp (l : Fin 2) : ContDiffAt ℝ ∞ (fun t => f t l) 0 := (contDiff_apply ℝ _ l).contDiffAt.comp _ fs.self_of_nhds
  have base : ContDiffAt ℝ ∞ (fun t => B t i) 0 := (contDiff_apply ℝ _ i).contDiffAt.comp _ Bsm
  have mult (l : Fin 2) : axisSeries P j.val (i.succAbove l) =
      timeTaylor (fun t => g t l)*axisSeries P j.val i := by
    rw [hj,hj]; exact (timeTaylor_congr (ratios l)).trans (timeTaylor_mul (comp l) base)
  have nz : axisSeries P j.val i≠0 := by
    intro hz; apply hb; have eq := congrArg (coeff (R:=ℝ) 0) (hz ▸ (hj i).symm)
    simpa [timeTaylor] using eq
  apply axis_rank_of_slope_minor P j i N ε f₁ f₂ _ _ nz (mult 0) (mult 1) _ _ hm
  · intro k; convert coeff_add_power (src_comp 0) (N+2) ε k using 2
    simp [g,slopeBump,Pi.add_apply,mul_comm]; rfl
  · intro k; convert coeff_add_power (src_comp 1) (N+5) ε k using 2
    simp [g,slopeBump,Pi.add_apply,mul_comm]; rfl

end RigidBodyFlatness.M6
