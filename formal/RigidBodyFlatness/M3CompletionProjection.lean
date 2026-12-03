/- Equivalence of the physical and kernel equations with the complete finite lifted chain. -/
module
public import RigidBodyFlatness.M3CompletionChain
import Mathlib.Tactic

@[expose] public section
noncomputable section
open Matrix
namespace RigidBodyFlatness.M3Completion

variable {R n μ : Type*} [CommRing R] [Algebra ℝ R] [Fintype n] [Fintype μ]
variable {K dw : ℕ} {D : Derivation ℝ R R} {A : Matrix n n R} {B : Matrix n μ R}

/-- The physical projection and the restriction to omitted scalar slots jointly form coordinates. -/
structure Split (M : Matrix n (Slot K μ) R) (dw : ℕ) where
  /-- Enumeration of the omitted slots, fixed by the choice of minor. -/
  omitted : Fin dw → Slot K μ
  /-- Algebraic inverse from physical and kernel coordinates. -/
  equiv : (Slot K μ → R) ≃ₗ[R] ((n → R) × (Fin dw → R))
  /-- Its first projection is multiplication by the actual controllability prefix. -/
  fst (ξ : Slot K μ → R) : (equiv ξ).1 = M *ᵥ ξ
  /-- The second projection is coordinate restriction and hence commutes with D. -/
  snd (ξ : Slot K μ → R) (i : Fin dw) : (equiv ξ).2 i = ξ (omitted i)

/-- An invertible minor supplies the split, independent of the positions of its columns. -/
def splitOfMinor [DecidableEq n] (M : Matrix n (Slot K μ) R)
    (s : n ↪ Slot K μ) (h : IsUnit (M.submatrix id s).det)
    (e : Fin dw ≃ M3.Omitted s) : Split M dw where
  omitted i := (e i).val
  equiv := (M3.pivotEquiv M s h).trans ((LinearEquiv.refl R _).prodCongr
    (LinearEquiv.funCongrLeft R R e))
  fst _ := rfl
  snd _ _ := rfl

namespace Split
variable (S : Split (chainMatrix D A B K) dw)

/-- The omitted coordinates of a lifted vector have constant selection coefficients. -/
def restrict (ξ : Slot K μ → R) : Fin dw → R := fun i => ξ (S.omitted i)

/-- Reassembling coordinates gives back both physical and kernel projections. -/
theorem projections (X : n → R) (w : Fin dw → R) :
    chainMatrix D A B K *ᵥ S.equiv.symm (X,w) = X ∧ S.restrict (S.equiv.symm (X,w)) = w := by
  have h := S.equiv.apply_symm_apply (X,w)
  constructor
  · rw [← S.fst]; exact congrArg Prod.fst h
  · funext i
    rw [restrict, ← S.snd (S.equiv.symm (X,w)) i]
    exact congrFun (congrArg Prod.snd h) i

/-- The lifted injection imposes both M-offset and W-offset with the selected pivot solve. -/
def offset (k : Fin dw → R) (y : μ → R) (z : R) : Slot K μ → R :=
  S.equiv.symm (columns D A B (K+1) *ᵥ y, z • k)

/-- The drift on the kernel is the omitted part of the shifted pure-kernel lift. -/
def driftLinear : (Fin dw → R) →ₗ[R] (Fin dw → R) where
  toFun w := S.restrict (advance K (S.equiv.symm (0,w)) 0)
  map_add' x y := by
    have eq : ((0,x+y) : (n → R) × (Fin dw → R)) = (0,x)+(0,y) := by simp
    rw [eq, map_add]; funext i
    by_cases hi : (S.omitted i).1.val < K <;> simp [restrict, advance, hi]
  map_smul' a x := by
    have eq : ((0,a • x) : (n → R) × (Fin dw → R)) = a • (0,x) := by simp
    rw [eq, map_smul]; funext i
    by_cases hi : (S.omitted i).1.val < K <;> simp [restrict, advance, hi]

/-- Matrix of the actual drift, including the dependence of the pivot inverse on the signals. -/
def drift : Matrix (Fin dw) (Fin dw) R := LinearMap.toMatrix' S.driftLinear

/-- Known forcing of the kernel equation from the physical state and original input. -/
def forcing (X : n → R) (u : μ → R) : Fin dw → R :=
  S.restrict (advance K (S.equiv.symm (X,0)) u)

/-- Splitting the lift into its two summands gives the prescribed projected kernel drift. -/
theorem drift_forcing (ξ : Slot K μ → R) (u : μ → R) :
    S.restrict (advance K ξ u) = S.drift *ᵥ S.restrict ξ +
      S.forcing (chainMatrix D A B K *ᵥ ξ) u := by
  have e : (S.equiv ξ) = (0,S.restrict ξ) + (chainMatrix D A B K *ᵥ ξ,0) := by
    refine Prod.ext (by simp [S.fst]) ?_
    change (S.equiv ξ).2 = S.restrict ξ + 0
    rw [add_zero]
    funext i
    exact S.snd ξ i
  have eq := congrArg S.equiv.symm e
  rw [S.equiv.symm_apply_apply, map_add] at eq
  rw [drift, LinearMap.toMatrix'_mulVec]
  conv_lhs => rw [eq]
  funext i
  by_cases hi : (S.omitted i).1.val < K <;> simp [driftLinear, forcing, restrict, advance, hi]

/-- The stacked coordinate split proves equivalence of the full lifted ODE with both
projected equations. Its kernel component uses D(Wξ)=W(Dξ) for an actual slot restriction. -/
theorem lift_iff (k : Fin dw → R) (ξ : Slot K μ → R) (u : μ → R) (z : R) :
    dVec D ξ = advance K ξ u + S.offset k (block K ξ 0) z ↔
      plantOperator D A B (chainMatrix D A B K *ᵥ ξ,u) = 0 ∧
      dVec D (S.restrict ξ) = S.drift *ᵥ S.restrict ξ +
        S.forcing (chainMatrix D A B K *ᵥ ξ) u + z • k := by
  let o := S.offset k (block K ξ 0) z
  let r := dVec D ξ - advance K ξ u - o
  have pr := S.projections (columns D A B (K+1) *ᵥ block K ξ 0) (z • k)
  have phys : (S.equiv r).1 = plantOperator D A B (chainMatrix D A B K *ᵥ ξ,u) :=
    (S.fst _).trans (project_residual D A B K ξ o u pr.1)
  have kernel : (S.equiv r).2 =
      dVec D (S.restrict ξ) -
      (S.drift *ᵥ S.restrict ξ + S.forcing (chainMatrix D A B K *ᵥ ξ) u) - z • k := by
    rw [← S.drift_forcing]
    have eq : S.restrict o = z • k := pr.2
    rw [← eq]
    exact funext fun i => S.snd r i
  constructor
  · intro h
    have hr : r=0 := by dsimp only [r, o]; rw [h]; abel
    rw [hr, map_zero] at phys kernel
    refine ⟨phys.symm, ?_⟩
    change 0 = _ at kernel
    linear_combination (norm := abel) -kernel
  · rintro ⟨hp,hk⟩
    rw [hp] at phys
    rw [hk] at kernel
    have hs : S.equiv r = 0 := Prod.ext phys (by change (S.equiv r).2 = 0; rw [kernel]; abel)
    have hr := S.equiv.injective (hs.trans S.equiv.map_zero.symm)
    change dVec D ξ - advance K ξ u - S.offset k (block K ξ 0) z = 0 at hr
    linear_combination (norm := abel) hr

end Split
end RigidBodyFlatness.M3Completion
