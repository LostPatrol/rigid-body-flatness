/- A nonzero transverse axial coupling produces an analytic affine-adjoint witness in Case III. -/
module
public import RigidBodyFlatness.M5DegReduction
public import RigidBodyFlatness.M5DegDirections
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace RigidBodyFlatness.M5.Degenerate
open Matrix
open scoped Matrix.Norms.Elementwise

/-- The intrinsic square identity, retaining both independent tangent velocity coordinates. -/
def SquareAt (P : Plant) (L : V3) : Prop := ∀ n : V3, n ⬝ᵥ P.axis=0 → ∀ u z : ℝ,
  n ⬝ᵥ M4.Q P (u • n+z • P.axis) = (n ⬝ᵥ M4.Q P P.axis)*(z+u*(L ⬝ᵥ n))^2

/-- Polarizing the physical square along the tangent yields the scalar cubic and its rate. -/
theorem cubic_rate {P : Plant} {L n v : V3} (S : SquareAt P L)
    (hn : n ⬝ᵥ P.axis=0) (hv : v ⬝ᵥ P.axis=0) :
    v ⬝ᵥ (M4.Q P n+hess P n *ᵥ n) = (v ⬝ᵥ M4.Q P P.axis)*(L ⬝ᵥ n)^2 +
      2*(n ⬝ᵥ M4.Q P P.axis)*(L ⬝ᵥ n)*(L ⬝ᵥ v) := by
  have cubic (u : V3) (hu : u ⬝ᵥ P.axis=0) : u ⬝ᵥ M4.Q P u =
      (u ⬝ᵥ M4.Q P P.axis)*(L ⬝ᵥ u)^2 := by simpa using S u hu 1 0
  have line (t : ℝ) := cubic (n+t • v) (by simp [add_dotProduct,smul_dotProduct,hn,hv])
  have Q (t : ℝ) : M4.Q P (n+t • v) = M4.Q P n+t • polar P n v+t^2 • M4.Q P v := by
    simpa using Q_add_smul P 1 t n v
  have p := line 1; have m := line (-1); have V := cubic v hv
  rw [Q] at p m
  simp only [add_dotProduct,dotProduct_add,dotProduct_smul,smul_dotProduct,smul_eq_mul] at p m
  rw [dotProduct_add,hess_pair,polar_swap P v n]
  linear_combination p/2-m/2-V

/-- The axial derivative of the square is read from the original mixed force and not imposed as data. -/
theorem axial_rate {P : Plant} {L n : V3} (S : SquareAt P L) (hn : n ⬝ᵥ P.axis=0) :
    P.axis ⬝ᵥ (M4.Q P n+hess P n *ᵥ n) = -((P.axis ⨯₃ n) ⬝ᵥ (Mc P *ᵥ n)) +
      2*(n ⬝ᵥ M4.Q P P.axis)*(L ⬝ᵥ n) := by
  have e := S n hn 1 1
  have q := S n hn 1 0
  rw [Q_add_smul] at e
  simp only [one_pow,one_smul,one_mul,dotProduct_add] at e
  simp at q
  have cyc := (triple_product_permutation P.axis n (Mc P *ᵥ n)).trans
    (triple_product_permutation n (Mc P *ᵥ n) P.axis)
  rw [dotProduct_add,hess_pair,polar_swap P P.axis n,longitudinal,cyc,
    dotProduct_comm (Mc P *ᵥ n) (P.axis ⨯₃ n)]
  linear_combination e-q

/-- Normalize an arbitrary body direction and scale the angular rate to the prescribed thrust. -/
theorem affine_positive_arc (P : Plant) {n : V3} {h μ : ℝ} (hμ : 0<μ) (hn : n≠0)
    (hor : n ⬝ᵥ P.axis=0) (ht : (P.axis ⨯₃ n) ⬝ᵥ affineVector P n 1 h=0)
    (hpos : 0 < -(P.axis ⬝ᵥ affineVector P n 1 h)) : Nonempty (BodyArc P μ) := by
  let r := (M2.length3 n)⁻¹
  have hr : 0<r := inv_pos.2 (M2.length3_pos hn)
  obtain ⟨x,_,hx⟩ := rescale_positive (mul_pos (sq_pos_of_pos hr) hpos) hμ
  have vec : affineVector P (r • n) x (r*h*x) = (x^2*r^2) • affineVector P n 1 h := by
    simp only [affineVector,Q_smul,hess_smul,smul_mulVec,mulVec_smul,one_pow,one_smul,mul_one,
      smul_add,smul_sub,smul_smul]
    module
  apply affine_axis_arc P (r • n) x (r*h*x) μ (M2.normalize_unit hn) (by simp [smul_dotProduct,hor])
  · simp [vec,map_smul,smul_dotProduct,dotProduct_smul,ht]
  · rw [vec,dotProduct_smul,smul_eq_mul]; linarith

/-- In the frame with first coordinate along `c=Ma`, the entire Case III affine sign calculation
uses actual moments and the actual quadratic. Both zero and nonzero horizontal shifts are covered. -/
theorem axial_coupling_arc {P : Plant} {L : V3} (S : SquareAt P L) (hc : Mc P *ᵥ P.axis ≠ 0)
    {μ : ℝ} (hμ : 0<μ) : Nonempty (BodyArc P μ) := by
  let c := Mc P *ᵥ P.axis
  let d := M4.Q P P.axis
  let F := Plane.aligned c hc (by rw [dotProduct_comm]; exact axis_Mc _ _)
  let N (s : ℝ) := F.dir 1 s
  let T (s : ℝ) := P.axis ⨯₃ N s
  have nt (s : ℝ) : N s=F.i+s • F.j := by simp [N,Plane.dir]
  have tt (s : ℝ) : T s=F.j-s • F.i := by
    have rr : P.axis ⨯₃ F.j = - F.i := by
      rw [Plane.j,cross_cross_eq_smul_sub_smul',dotProduct_comm P.axis F.i,F.horizontal,M2.axis_unit]
      simp
    simp only [T,nt,map_add,map_smul,rr,smul_neg,sub_eq_add_neg]; rfl
  have hor (s : ℝ) : N s ⬝ᵥ P.axis=0 := F.dir_horizontal 1 s
  have tperp (s : ℝ) : T s ⬝ᵥ P.axis=0 := by rw [dotProduct_comm]; exact dot_self_cross _ _
  have dN (s : ℝ) (v : V3) : v ⬝ᵥ N s = v ⬝ᵥ F.i+s*(v ⬝ᵥ F.j) := by simp [nt,dotProduct_add,dotProduct_smul]
  have dT (s : ℝ) (v : V3) : v ⬝ᵥ T s = v ⬝ᵥ F.j-s*(v ⬝ᵥ F.i) := by simp [tt,dotProduct_sub,dotProduct_smul]
  let M := Mc P
  let b := F.j ⬝ᵥ (M *ᵥ F.i)+F.i ⬝ᵥ (M *ᵥ F.j)
  let a := 2*(F.j ⬝ᵥ (M *ᵥ F.j)-F.i ⬝ᵥ (M *ᵥ F.i))
  let H (s : ℝ) := (T s ⬝ᵥ (M *ᵥ N s))-2*(d ⬝ᵥ N s)*(L ⬝ᵥ N s)
  have HT (s : ℝ) : T s ⬝ᵥ (M4.Q P (N s)+hess P (N s) *ᵥ N s) =
      cubicRate (d ⬝ᵥ F.i) (d ⬝ᵥ F.j) (L ⬝ᵥ F.i) (L ⬝ᵥ F.j) s := by
    rw [cubic_rate S (hor s) (tperp s),dotProduct_comm (T s) (M4.Q P P.axis),dotProduct_comm (N s) (M4.Q P P.axis)]
    dsimp only [cubicRate]; change (d ⬝ᵥ T s) * _ + 2 * (d ⬝ᵥ N s) * _ * _ = _
    rw [dT,dN,dN,dT]; ring
  have g (s : ℝ) : P.axis ⬝ᵥ (M *ᵥ N s+ Mᵀ *ᵥ N s) = M2.length3 c := by
    rw [dotProduct_add,axis_Mc,dotProduct_transpose_mulVec,zero_add]
    change N s ⬝ᵥ c = _
    have ec : M2.length3 c • F.i = c := Plane.aligned_value (v:=c) hc _
    calc
      N s ⬝ᵥ c = N s ⬝ᵥ (M2.length3 c • F.i) := congrArg (N s ⬝ᵥ ·) ec.symm
      _ = _ := by rw [dotProduct_smul,F.first,smul_eq_mul,mul_one]
  have SN (s : ℝ) : T s ⬝ᵥ (M *ᵥ N s+Mᵀ *ᵥ N s) = b*(1-s^2)+a*s := by
    rw [dotProduct_add,dotProduct_transpose_mulVec,nt,tt]
    dsimp only [a,b]; simp only [mulVec_sub,mulVec_add,mulVec_smul,sub_dotProduct,add_dotProduct,
      dotProduct_sub,dotProduct_add,smul_dotProduct,dotProduct_smul,smul_eq_mul]; ring
  have dif : Differentiable ℝ H := by
    simp only [H,nt,tt,mulVec_add,mulVec_smul,sub_dotProduct,dotProduct_add,dotProduct_smul,smul_dotProduct,smul_eq_mul]
    fun_prop
  obtain ⟨s,h,ht,hm⟩ := affine_directions (M2.length3_pos hc).ne' a b (d ⬝ᵥ F.i) (d ⬝ᵥ F.j)
    (L ⬝ᵥ F.i) (L ⬝ᵥ F.j) H dif
  have nn : N s ≠ 0 := by intro e; have f := F.first 1 s; change N s ⬝ᵥ F.i=1 at f; simp [e] at f
  apply affine_positive_arc P hμ nn (hor s) (h := h)
  · change T s ⬝ᵥ _=0
    have ss := SN s; dsimp only [M] at ss
    simp only [affineVector,one_pow,one_smul,mul_one,dotProduct_sub,dotProduct_smul,smul_eq_mul,HT,ss]; linarith
  · have gs := g s; dsimp only [M,c] at gs
    simp only [affineVector,one_pow,one_smul,mul_one,dotProduct_sub,dotProduct_smul,smul_eq_mul,gs,axial_rate S (hor s)]
    dsimp only [H] at hm; rw [dotProduct_comm d (N s)] at hm
    dsimp only [T,M,d,c] at hm; linarith

/-- Original everywhere-degenerate plant with both a nonzero axial quadratic and a nonzero
transverse axial coupling: every prescribed positive reference thrust has an analytic body arc. -/
theorem caseIII_nonzero_column (P : Plant) (deg : TangentDegenerate P) (hd : M4.Q P P.axis≠0)
    (hc : Mc P *ᵥ P.axis≠0) {μ : ℝ} (hμ : 0<μ) : Nonempty (BodyArc P μ) := by
  obtain ⟨L,_,S⟩ := square_from_plant P deg hd
  exact axial_coupling_arc S hc hμ

end RigidBodyFlatness.M5.Degenerate
