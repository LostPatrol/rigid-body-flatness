/- Real polynomial identities for degenerate horizontal Hessians in the signed-thrust classification. -/
module
public import RigidBodyFlatness.M4PlanarForce
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace RigidBodyFlatness.M5.Degenerate

/-- Coordinates of a symmetric quadratic form on the body velocity (x,y,z). -/
structure Form where
  xx : ℝ
  xy : ℝ
  yy : ℝ
  xz : ℝ
  yz : ℝ
  zz : ℝ

/-- The mixed coefficients in this representation multiply the full, unscaled monomials. -/
def Form.eval (q : Form) (x y z : ℝ) : ℝ :=
  q.xx*x^2 + q.xy*x*y + q.yy*y^2 + q.xz*x*z + q.yz*y*z + q.zz*z^2

/-- The derivative of the quadratic at one velocity in a specified test direction. -/
def Form.polar (q : Form) (x y z s t v : ℝ) : ℝ :=
  q.eval (x+s) (y+t) (z+v) - q.eval x y z - q.eval s t v

/-- In coordinates whose first horizontal vector points along `Q(a)`, the true discriminant
identity determines the linear factor of the square, including the line where `d*x=0`. -/
theorem perfect_square {A : ℝ → ℝ → ℝ} (hc : ∀ y, Continuous fun x => A x y)
    {d b₁ b₂ b₃ : ℝ} (hd : d ≠ 0)
    (h : ∀ x y, 4 * A x y * (d*x) = (b₁*x^2 + b₂*x*y + b₃*y^2)^2) :
    b₃ = 0 ∧ ∃ p q : ℝ, ∀ x y z s : ℝ,
      A x y*s^2 + (b₁*x^2+b₂*x*y+b₃*y^2)*s*z + d*x*z^2 = d*x*(z+s*(p*x+q*y))^2 := by
  have hb : b₃ = 0 := by have h0 := h 0 1; norm_num at h0; nlinarith
  subst b₃
  let p := b₁/(2*d)
  let q := b₂/(2*d)
  have B (x y : ℝ) : b₁*x^2+b₂*x*y+0*y^2 = 2*(d*x)*(p*x+q*y) := by
    dsimp only [p,q]; field_simp; ring
  have Ax (x y : ℝ) (hx : x ≠ 0) : A x y = d*x*(p*x+q*y)^2 := by
    have e := h x y
    rw [B] at e
    apply mul_left_cancel₀ (show 4*(d*x) ≠ 0 by positivity)
    linear_combination e
  refine ⟨rfl,p,q,fun x y z s => ?_⟩
  have eqA := Continuous.ext_on (dense_compl_singleton (0:ℝ)) (hc y)
    (show Continuous (fun v : ℝ => d*v*(p*v+q*y)^2) by fun_prop) (fun v hv => Ax v y hv)
  rw [congrFun eqA x,B]; ring

/-- Zero direction value and zero determinant force the mixed horizontal map to be a quarter-turn. -/
theorem skew_mixed {p q r s : ℝ}
    (h : ∀ x y : ℝ, (x*(p*x+q*y)+y*(r*x+s*y))^2 = 0) :
    ∃ k : ℝ, p=0 ∧ q = -k ∧ r = k ∧ s=0 := by
  have h0 := h 1 0
  have h1 := h 0 1
  have ha := h 1 1
  norm_num at h0 h1 ha
  exact ⟨r,h0,by linarith,rfl,h1⟩

/-- A pair of homogeneous quadratics orthogonal to `(x,y)` factors through the quarter-turn,
with a common linear coefficient valid at every velocity. -/
theorem transverse_syzygy (U V : Form)
    (h : ∀ x y z : ℝ, x*U.eval x y z+y*V.eval x y z = 0) :
    ∃ p q k : ℝ, ∀ x y z : ℝ,
      U.eval x y z = -y*(p*x+q*y+k*z) ∧ V.eval x y z = x*(p*x+q*y+k*z) := by
  have u0 := h 1 0 0; have u1 := h 1 0 1; have u2 := h 1 0 (-1)
  have v0 := h 0 1 0; have v1 := h 0 1 1; have v2 := h 0 1 (-1)
  have w0 := h 1 1 0; have w1 := h 1 (-1) 0; have w2 := h 1 1 1
  norm_num [Form.eval] at u0 u1 u2 v0 v1 v2 w0 w1 w2
  have uxz : U.xz=0 := by linarith
  have uzz : U.zz=0 := by linarith
  have vyz : V.yz=0 := by linarith
  have vzz : V.zz=0 := by linarith
  have best : U.xy = -V.xx := by linarith
  have c : U.yy = -V.xy := by linarith
  have z : U.yz = -V.xz := by linarith
  refine ⟨V.xx,V.xy,V.xz,fun x y z' => ?_⟩
  simp only [Form.eval,u0,v0,uxz,uzz,vyz,vzz,best,c,z]
  constructor <;> ring

/-- On the tangent null velocity, differentiating a quarter-turn remainder removes its extra
horizontal factor. Thus the remaining linear factor is a multiple of `z+l*x+m*y`. -/
theorem syzygy_on_null {p q k l m : ℝ}
    (h : ∀ x y : ℝ, x^2+y^2=1 → p*x+q*y+k*(-(l*x+m*y))=0) : p=k*l ∧ q=k*m := by
  have h0 := h 1 0 (by norm_num)
  have h1 := h 0 1 (by norm_num)
  norm_num at h0 h1
  exact ⟨by linarith,by linarith⟩

end RigidBodyFlatness.M5.Degenerate
