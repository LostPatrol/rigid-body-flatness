/- The Case I(a) Frobenius contradiction from the two transverse Hessians in an oriented axis frame. -/
module
public import RigidBodyFlatness.M5NondegNorm
import Mathlib.Tactic

@[expose] public section
noncomputable section
open Matrix
open scoped Matrix.Norms.Elementwise
namespace RigidBodyFlatness.M5.Block

/-- Hessian of `(z-l·u)(b·u)` in an axis frame, with the two horizontal components made explicit. -/
def factor (l m a b : ℝ) : Mat3 := !![-2*l*a,-l*b-m*a,a;-l*b-m*a,-2*m*b,b;a,b,0]

/-- Hessian of the contribution `z(Ax+By+Cz)`. -/
def axisTerm (a b c : ℝ) : Mat3 := !![0,0,a;0,0,b;a,b,2*c]

/-- A symmetric harmonic quadratic is zero if its Hessian annihilates a two-plane. -/
private theorem trace_ext {X Y : Mat3} {p q c f l m : ℝ} (hpq : p^2+q^2≠0)
    (hc : c=p*l+q*m) (hf : f=q*l-p*m) (hx : Xᵀ=X) (hy : Yᵀ=Y) (ht : X.trace=Y.trace)
    (h1 : X *ᵥ ![p,q,c]=Y *ᵥ ![p,q,c]) (h2 : X *ᵥ ![q,-p,f]=Y *ᵥ ![q,-p,f]) : X=Y := by
  let D := X-Y
  have sym : Dᵀ=D := by simp [D,hx,hy,transpose_sub]
  have tr : D 0 0 + D 1 1 + D 2 2 = 0 := by
    simp [Matrix.trace,Matrix.diag,Fin.sum_univ_three] at ht
    change X 0 0-Y 0 0+(X 1 1-Y 1 1)+(X 2 2-Y 2 2)=0
    linear_combination ht
  have row (i : Fin 3) : D i 0 = -l*D i 2 ∧ D i 1 = -m*D i 2 := by
    have eq1 : D *ᵥ ![p,q,c]=0 := by rw [show D=X-Y from rfl,sub_mulVec,h1,sub_self]
    have eq2 : D *ᵥ ![q,-p,f]=0 := by rw [show D=X-Y from rfl,sub_mulVec,h2,sub_self]
    have e₁ := congrFun eq1 i
    have e₂ := congrFun eq2 i
    simp only [mulVec,dotProduct,Fin.sum_univ_three,cons_val,Pi.zero_apply,hc,hf] at e₁ e₂
    have h3 : (p^2+q^2)*(D i 0+l*D i 2)=0 := by linear_combination p*e₁+q*e₂
    have h4 : (p^2+q^2)*(D i 1+m*D i 2)=0 := by linear_combination q*e₁-p*e₂
    constructor <;> linarith only [(mul_eq_zero.mp h3).resolve_left hpq,(mul_eq_zero.mp h4).resolve_left hpq]
  have s (i j : Fin 3) : D i j = D j i := (congrFun (congrFun sym j) i)
  have htr : (1+l^2+m^2)*D 2 2=0 := by
    rw [(row 0).1,(row 1).2,s 0 2,s 1 2,(row 2).1,(row 2).2] at tr
    linear_combination tr
  have z := (mul_eq_zero.mp htr).resolve_left (by positivity : 1+l^2+m^2≠0)
  have endcol (i : Fin 3) : D i 2=0 := by
    rw [s i 2];fin_cases i <;> simp [z,(row 2).1,(row 2).2]
  have dz : D=0 := by ext i j;fin_cases j <;> simp [endcol,(row i).1,(row i).2]
  exact sub_eq_zero.mp dz

/-- Exact stacked quadratic norm of the forced candidate, including the three-halves contribution of the purely horizontal monomials. -/
theorem candidate_norm (a b c d e f p q l m : ℝ) (hc : c=p*l+q*m) (hf : f=q*l-p*m) :
    froSq ((1/2:ℝ) • (factor l m p q+axisTerm a b c)) +
      froSq ((1/2:ℝ) • (-factor l m (-q) p+axisTerm d e f)) =
      ((a+p)^2+(b+q)^2+(d+q)^2+(e-p)^2)/2+5/2*(c^2+f^2) := by
  simp [froSq,factor,axisTerm,Matrix.trace,Matrix.diag,Matrix.mul_apply,Fin.sum_univ_three,hc,hf]
  ring

/-- The true harmonicity and physical Frobenius bounds forbid the nonzero traceless symmetric block.
The Hessian identities are needed only at the two axis-frame directions, after continuation. -/
theorem traceless_zero (A B C D E F : ℝ) (U V : Mat3) (hU : Uᵀ=U) (hV : Vᵀ=V)
    (ident : let p:=A-E; let q:=B+D; let x : V3 := ![p,q,C]; let y : V3 := ![q,-p,F]
             U *ᵥ x=0 ∧ V *ᵥ y=0 ∧ U *ᵥ y=x ⨯₃ y ∧ V *ᵥ x=-(x ⨯₃ y))
    (phys₀ : let G := (1/2:ℝ) • (V+axisTerm A B C)
             G.trace=0 ∧ 2*froSq G ≤ D^2+E^2+F^2)
    (phys₁ : let G := (1/2:ℝ) • (-U+axisTerm D E F)
             G.trace=0 ∧ 2*froSq G ≤ A^2+B^2+C^2) : A=E ∧ B = -D := by
  let p := A-E
  let q := B+D
  let d := p^2+q^2
  let l := (p*C+q*F)/d
  let m := (q*C-p*F)/d
  by_contra fail
  have nz : d≠0 := by
    intro hz
    change p^2+q^2=0 at hz
    apply fail
    constructor <;> dsimp [p,q] at hz <;> nlinarith [sq_nonneg (A-E),sq_nonneg (B+D)]
  have ce : C=p*l+q*m := by dsimp only [l,m];field_simp [nz];dsimp only [d];ring
  have fe : F=q*l-p*m := by dsimp only [l,m];field_simp [nz];dsimp only [d];ring
  let X := factor l m (-q) p
  let Y := factor l m p q
  have cor : let x : V3 := ![p,q,C]; let y : V3 := ![q,-p,F]
      X *ᵥ x=0 ∧ Y *ᵥ y=0 ∧ X *ᵥ y=x ⨯₃ y ∧ Y *ᵥ x=-(x ⨯₃ y) := by
    simp only [ce,fe]; refine ⟨?_,?_,?_,?_⟩ <;> funext i <;> fin_cases i <;>
      simp [X,Y,factor,mulVec,dotProduct,Fin.sum_univ_three,cross_apply] <;> ring
  have Xs : Xᵀ=X := by ext i j;fin_cases i <;> fin_cases j <;> rfl
  have Ys : Yᵀ=Y := by ext i j;fin_cases i <;> fin_cases j <;> rfl
  have ex : U=X := by
    apply trace_ext nz ce fe hU Xs _ (ident.1.trans cor.1.symm) (ident.2.2.1.trans cor.2.2.1.symm)
    have tr := phys₁.1
    simp [Matrix.trace,Matrix.diag,axisTerm,Fin.sum_univ_three] at tr
    simp [X,factor,Matrix.trace,Matrix.diag,Fin.sum_univ_three]
    linear_combination -2*tr + 2*fe
  have ey : V=Y := by
    apply trace_ext nz ce fe hV Ys _ (ident.2.2.2.trans cor.2.2.2.symm) (ident.2.1.trans cor.2.1.symm)
    have tr := phys₀.1
    simp [Matrix.trace,Matrix.diag,axisTerm,Fin.sum_univ_three] at tr
    simp [Y,factor,Matrix.trace,Matrix.diag,Fin.sum_univ_three]
    linear_combination 2*tr - 2*ce
  let G := (1/2:ℝ) • (V+axisTerm A B C)
  let T := (1/2:ℝ) • (-U+axisTerm D E F)
  have value : froSq G+froSq T=((A+p)^2+(B+q)^2+(D+q)^2+(E-p)^2)/2+5/2*(C^2+F^2) := by
    simpa only [G,T,ex,ey,X,Y] using candidate_norm A B C D E F p q l m ce fe
  have gbound : 2*froSq G ≤ D^2+E^2+F^2 := phys₀.2
  have tbound : 2*froSq T ≤ A^2+B^2+C^2 := phys₁.2
  dsimp only [p,q] at value
  apply nz
  dsimp [d,p,q]
  nlinarith only [value,gbound,tbound,sq_nonneg C,sq_nonneg F,sq_nonneg (A-E),sq_nonneg (B+D)]

end RigidBodyFlatness.M5.Block
