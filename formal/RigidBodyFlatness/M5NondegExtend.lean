/- Continuation from one regular axis direction to the entire physical horizontal plane. -/
module
public import RigidBodyFlatness.M5NondegMultiplier
public import RigidBodyFlatness.M5AnalyticBorder
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Tactic

@[expose] public section
noncomputable section
open Matrix Filter Set
open scoped Topology Matrix.Norms.Elementwise
namespace RigidBodyFlatness.M5

/-- Scaling of the trace-adjusted physical tensor. -/
theorem L_smul (P : Plant) (c : ℝ) (n : V3) : L P (c • n)=c • L P n := by
  simp only [L,mulVec_smul,smul_sub,smul_add,smul_comm (Mc P).trace c]

/-- Exact determinant degree along a horizontal ray. -/
theorem detK_smul (P : Plant) (c : ℝ) (n : V3) : detK P (c • n)=c^4*detK P n := by
  simp only [detK,hess_smul,smul_mulVec,mulVec_smul,smul_dotProduct,dotProduct_smul,smul_eq_mul];ring

/-- Any identity analytic on horizontal lines extends from the regular directions, once any single such direction exists. -/
theorem extend_regular {P : Plant} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n₀ : V3} (h0 : detK P n₀≠0) (h0a : n₀ ⬝ᵥ P.axis=0) (f : V3→E)
    (poly : ∀ n v t, AnalyticAt ℝ (fun s : ℝ => f (n+s • v)) t)
    (zero : ∀ n, n ⬝ᵥ P.axis=0 → detK P n≠0 → f n=0) {n : V3} (hn : n ⬝ᵥ P.axis=0) : f n=0 := by
  let p := fun s : ℝ => n₀+s • (n-n₀)
  have reg : AnalyticAt ℝ (fun s => detK P (p s)) 0 := by unfold detK p;fun_prop
  have nz := reg.continuousAt.eventually_ne (show detK P (p 0)≠0 by simpa [p] using h0)
  have all : (fun s => f (p s)) = fun _ => 0 := AnalyticOnNhd.eq_of_eventuallyEq
    (fun t _ => poly _ _ t) analyticOnNhd_const (nz.mono fun s hs =>
      zero _ (by simp [p,add_dotProduct,smul_dotProduct,sub_dotProduct,hn,h0a]) hs)
  simpa [p] using congrFun all 1

/-- The Hessian identities forced by a missed multiplier, simultaneously in all horizontal directions. -/
theorem horizontal_identities (P : Plant) (μ : ℝ) (hf : ¬RegularInitial P μ) {n₀ : V3}
    (h0 : detK P n₀≠0) (h0a : n₀ ⬝ᵥ P.axis=0) {n : V3} (hn : n ⬝ᵥ P.axis=0) :
    hess P n *ᵥ L P n=0 ∧ hess P (P.axis ⨯₃ n) *ᵥ L P n = -(L P n ⨯₃ L P (P.axis ⨯₃ n)) := by
  have regular (v : V3) (hv : v ⬝ᵥ P.axis=0) (hd : detK P v≠0) :
      hess P v *ᵥ L P v=0 ∧ hess P (P.axis ⨯₃ v) *ᵥ L P v = -(L P v ⨯₃ L P (P.axis ⨯₃ v)) := by
    have vne : v≠0 := by intro he;apply hd;simp [detK,he]
    let s := (M2.length3 v)⁻¹
    have sn : s≠0 := inv_ne_zero (M2.length3_pos vne).ne'
    obtain ⟨ν,hu,hK,parallel,hT⟩ := multiplier_alternative P μ (M2.normalize_unit vne)
      (by simp [smul_dotProduct,hv]) (by rw [detK_smul];exact mul_ne_zero (pow_ne_zero _ sn) hd) hf
    have νne : ν≠0 := by intro he;simp [he] at hu
    have dep : ¬LinearIndependent ℝ ![ν,L P (s • v)] := fun hi =>
      crossProduct_ne_zero_iff_linearIndependent.mpr hi parallel
    rw [LinearIndependent.pair_iff' νne,not_forall_not] at dep
    obtain ⟨a,ea⟩ := dep
    have eq1 : hess P (s • v) *ᵥ L P (s • v) = 0 := by rw [←ea,mulVec_smul,hK,smul_zero]
    have eq2 : hess P (P.axis ⨯₃ (s • v)) *ᵥ L P (s • v) = -(L P (s • v) ⨯₃ L P (P.axis ⨯₃ (s • v))) := by
      rw [←ea,mulVec_smul,hT,←cross_anticomm ν (L P (P.axis ⨯₃ (s • v))),smul_neg]
      simp only [map_smul,LinearMap.smul_apply]
    simp only [hess_smul,L_smul,smul_mulVec,mulVec_smul,map_smul,LinearMap.smul_apply,←smul_neg] at eq1 eq2
    exact ⟨(smul_eq_zero.mp ((smul_eq_zero.mp eq1).resolve_left sn)).resolve_left sn,
      (smul_right_injective _ sn) <| (smul_right_injective _ sn) eq2⟩
  constructor
  · exact extend_regular h0 h0a (fun u => hess P u *ᵥ L P u) (by intros;unfold L;fun_prop)
      (fun v hv hd => (regular v hv hd).1) hn
  · apply eq_neg_of_add_eq_zero_left
    exact extend_regular h0 h0a (fun u => hess P (P.axis ⨯₃ u) *ᵥ L P u + L P u ⨯₃ L P (P.axis ⨯₃ u))
      (by intros;unfold L;fun_prop) (fun v hv hd => by rw [(regular v hv hd).2,neg_add_cancel]) hn

/-- If the trace-adjusted tensor has no transverse quarter-turn component, its entire horizontal restriction must vanish. -/
theorem L_zero_of_perp (P : Plant) (μ : ℝ) (hf : ¬RegularInitial P μ) {n₀ : V3}
    (h0 : detK P n₀≠0) (h0a : n₀ ⬝ᵥ P.axis=0)
    (hperp : ∀ n, n ⬝ᵥ P.axis=0 → (P.axis ⨯₃ n) ⬝ᵥ L P n=0) {n : V3} (hn : n ⬝ᵥ P.axis=0) : L P n=0 := by
  apply extend_regular h0 h0a (L P) (by intros;unfold L;fun_prop) _ hn
  intro v hv hd
  have vne : v≠0 := by intro he;apply hd;simp [detK,he]
  let s := (M2.length3 v)⁻¹
  have sn : s≠0 := inv_ne_zero (M2.length3_pos vne).ne'
  have horiz : (s • v) ⬝ᵥ P.axis=0 := by simp [smul_dotProduct,hv]
  obtain ⟨ν,unit,_,para,_⟩ := multiplier_alternative P μ (M2.normalize_unit vne) horiz
    (by rw [detK_smul];exact mul_ne_zero (pow_ne_zero _ sn) hd) hf
  have νne : ν≠0 := by intro he;simp [he] at unit
  have dep : ¬LinearIndependent ℝ ![ν,L P (s • v)] := fun hi => crossProduct_ne_zero_iff_linearIndependent.mpr hi para
  rw [LinearIndependent.pair_iff' νne,not_forall_not] at dep
  obtain ⟨k,ek⟩ := dep
  have here := hperp _ horiz
  rw [←ek,dotProduct_smul,dotProduct_comm _ ν,unit,smul_eq_mul,mul_one] at here
  rw [here,zero_smul,L_smul] at ek
  exact (smul_eq_zero.mp ek.symm).resolve_left sn

end RigidBodyFlatness.M5
