/- Construct the adapted right-handed planar frame from the original inertia and allocation axis. -/
module
public import RigidBodyFlatness.M4PlanarFrame
import Mathlib.Tactic

@[expose] public section
noncomputable section
open Matrix
open scoped Matrix.Norms.Elementwise
namespace RigidBodyFlatness.M4

/-- A real unit normal to the mass plane exists and is orthogonal to any axis in its image. -/
theorem exists_mass_normal (P : Plant) (hr : P.massMoment.rank = 2)
    (ha : P.axis ∈ Set.range P.massMoment.mulVec) :
    ∃ n : V3, n ⬝ᵥ n = 1 ∧ P.massMoment *ᵥ n = 0 ∧ n ⬝ᵥ P.axis = 0 := by
  have hd : P.massMoment.det = 0 := by
    by_contra h
    have hR := rank_of_isUnit P.massMoment ((isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr h))
    rw [hr] at hR; norm_num at hR
  obtain ⟨v,hv,hz⟩ := exists_mulVec_eq_zero_iff.mpr hd
  let n := M2.axisOfForce true v
  have hn : n ⬝ᵥ n=1 := M2.axisOfForce_unit true hv
  have hsn : P.massMoment *ᵥ n=0 := by
    change P.massMoment *ᵥ (_ • v) = _
    rw [mulVec_smul, hz, smul_zero]
  refine ⟨n, hn, hsn, ?_⟩
  obtain ⟨b,hb⟩ := ha
  have hsym : P.massMomentᵀ=P.massMoment := by
    simp [Plant.massMoment,P.inertia_pos.isHermitian.isSymm.eq]
  rw [← hb, dotProduct_mulVec, ← mulVec_transpose,hsym,hsn,zero_dotProduct]

/-- The second moment kernel is the inertia eigenspace with eigenvalue tr(J)/2. -/
theorem normal_eigen (P : Plant) (v : V3) (h : P.massMoment *ᵥ v = 0) :
    P.inertia *ᵥ v = (P.inertia.trace / 2) • v := by
  change ((_ • (1 : Mat3)) - P.inertia) *ᵥ v = 0 at h
  rw [sub_mulVec,smul_mulVec,one_mulVec,sub_eq_zero] at h
  exact h.symm

/-- Every rank-two mass second moment produces the normal-form certificate required by §5.1. -/
theorem exists_planarFrame (P : Plant) (hr : P.massMoment.rank=2)
    (ha : P.axis ∈ Set.range P.massMoment.mulVec) : Nonempty (PlanarFrame P) := by
  obtain ⟨n,hn,hs,hna⟩ := exists_mass_normal P hr ha
  let E := fromNormal P.axis n
  let J := P.inertia
  let M := Eᵀ * J * E
  let c := P.inertia.trace/2
  have he : ProperRotation E := fromNormal_proper _ _ (M2.axis_unit P) hn hna
  have hz : E *ᵥ e3 = P.axis := by simp [e3,E,(fromNormal_col _ _).2.2]
  have hnor : E *ᵥ e2 = n := by simp [e2,E,(fromNormal_col _ _).2.1]
  have he2 : M *ᵥ e2 = c • e2 := by
    change (Eᵀ * J * E) *ᵥ e2 = _
    rw [← mulVec_mulVec,hnor,← mulVec_mulVec,show J *ᵥ n = c • n from normal_eigen P n hs,
      mulVec_smul,← hnor,mulVec_mulVec,he.1,one_mulVec]
  have ccol (k : Fin 3) : M k 1 = (c • e2) k := by
    simpa [e2,mulVec_single_one] using congrFun he2 k
  have h1 : M 1 1 = c := by simpa [e2] using ccol 1
  have h0 : M 0 1 = 0 := by simpa [e2,Pi.single_apply] using ccol 0
  have h2 : M 2 1 = 0 := by simpa [e2,Pi.single_apply] using ccol 2
  have sym : Mᵀ=M := by simp [M,transpose_mul,J,P.inertia_pos.isHermitian.isSymm.eq,Matrix.mul_assoc]
  have sym' (i j : Fin 3) : M j i = M i j := congrFun (congrFun sym i) j
  have tr : M.trace = J.trace := by
    rw [show M=Eᵀ*J*E from rfl, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
      show E*Eᵀ=1 from (M2.rotation_transpose he).1, Matrix.one_mul]
  have hsum : M 0 0 + M 2 2 = c := by
    change ∑ i, M i i = P.inertia.trace at tr
    rw [Fin.sum_univ_three,h1] at tr
    dsimp only [c] at *; linarith
  have diagonalPos (idx : Fin 3) : 0 < M idx idx := by
    have hne : E.col idx ≠ 0 := by
      intro h
      have hi := congrFun (congrFun he.1 idx) idx
      change E.col idx ⬝ᵥ E.col idx = (1 : Mat3) idx idx at hi
      simp [h] at hi
    change 0 < (E.col idx ᵥ* J) ⬝ᵥ E.col idx
    rw [← dotProduct_mulVec]
    simpa only [star_trivial] using P.inertia_pos.dotProduct_mulVec_pos hne
  refine ⟨⟨E,he,hz,hnor.symm ▸ hs,M 0 0,M 2 2,M 0 2,?_,diagonalPos 2,hsum ▸ h1 ▸ diagonalPos 1⟩⟩
  change M = normalInertia _ _ _
  ext i j; fin_cases i <;> fin_cases j <;> simp [normalInertia,← hsum,h0,h1,h2,sym' 0 1,sym' 0 2,sym' 2 1]

end RigidBodyFlatness.M4
