/- A finite union of fixed body planes cannot contain a rank-two attitude surface. -/
module
public import RigidBodyFlatness.M4LowerVertical
public import RigidBodyFlatness.M2Kinematics
import all RigidBodyFlatness.M3Linearization
import all RigidBodyFlatness.AttitudePatch
import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.GroupTheory.CosetCover
import Mathlib.Tactic

@[expose] public section
noncomputable section
open Filter Matrix
open scoped Topology ContDiff Matrix.Norms.Elementwise
namespace RigidBodyFlatness.M4.Lower
open M3 M3.Necessary
variable {y : OutputJet}

/-- Body tangent of the actual attitude map in an independent second-output-derivative direction. -/
def body (R : OutputJet → Mat3) (u : Four) (z : OutputJet) : V3 :=
  M2.vee ((R z).transpose * vert 2 u R z)

/-- The physical body tangent is a finite smooth observable, on the same reference neighborhood. -/
theorem body_observable {R : OutputJet → Mat3} (h : Observable y R) (u : Four) : Observable y (body R u) := by
  apply (h.pair (h.vert 2 u)).map (fun z : Mat3 × Mat3 => M2.vee (z.1.transpose * z.2))
  apply contDiff_pi.mpr; intro i; fin_cases i <;> simp [M2.vee,Matrix.mul_apply] <;> fun_prop

/-- Finite smooth local representatives imply continuity in the product topology at their center. -/
theorem obs_cont {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : OutputJet → E} (h : Observable y f) : ContinuousAt f y := by
  obtain ⟨n,p,hs,he⟩ := h
  exact ((hs.self_of_nhds.continuousAt.comp (freeGeometry.continuous_pref n).continuousAt) :
    ContinuousAt (fun z => p (freePrefix n z)) y).congr he.symm

/-- A constant direction in one free layer enters the body tangent linearly. -/
theorem body_linear {R : OutputJet → Mat3} (h : Observable y R) (u v : Four) (t : ℝ) :
    body R (u+t • v) y = body R u y + t • body R v y := by
  obtain ⟨n,g,hs,he⟩ := h
  have read (w : Four) : vert 2 w R y = fderiv ℝ g (freePrefix n y) (slot n 2 w) :=
    (vert_congr he 2 w).self_of_nhds.trans (vert_rep _ _ _ _ _ (hs.self_of_nhds.differentiableAt (by simp)))
  have hslt : slot n 2 (u+t • v) = slot n 2 u + t • slot n 2 v := by
    refine Prod.ext (by simp [slot]) (funext fun i => ?_)
    by_cases hi : i.val = 2 <;> simp [slot,hi]
  unfold body
  rw [read,read,read,hslt,map_add,map_smul,Matrix.mul_add,Matrix.mul_smul]
  funext i; fin_cases i <;> rfl

/-- The actual free vertical derivative of an attitude is its left-translated body tangent. -/
theorem body_tangent {R : OutputJet → Mat3} (h : Observable y R)
    (hp : ∀ᶠ z in 𝓝 y, ProperRotation (R z)) (u : Four) :
    vert 2 u R =ᶠ[𝓝 y] fun z => R z * hat (body R u z) := by
  filter_upwards [h.near, hp.eventually_nhds] with z hz hr
  have ht := M2.rotation_tangent (hz.vert_deriv 2 u) ((verticalLine_tendsto 2 u z).eventually hr)
  simpa only [body,show verticalLine 2 u z 0 = z by simp [verticalLine]] using ht

/-- Mixed constant vertical derivatives commute on each entry of the true smooth attitude. -/
theorem mixed_attitude {R : OutputJet → Mat3} (h : Observable y R) (u v : Four) :
    vert 2 u (vert 2 v R) y = vert 2 v (vert 2 u R) y := by
  ext i l
  let L : Mat3 →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    { toFun := fun r => r i l, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have hread (a b : Four) :
      L (vert 2 a (vert 2 b R) y) = vert 2 a (vert 2 b (fun z => L (R z))) y := by
    exact (vert_linear (h.vert 2 b) L 2 a).symm.trans
      (vert_congr (h.near.mono fun _ hx => (vert_linear hx L 2 b).symm) 2 a).self_of_nhds
  have hr := h.map L L.contDiff
  have hm := congrArg (freeGeometry.eval y) (V_comm 2 2 u v (germOf hr))
  exact (hread u v).trans (hm.trans (hread v u).symm)

/-- Maurer--Cartan on the two actual free coordinate directions, from commuting mixed derivatives. -/
theorem maurer_cartan {R : OutputJet → Mat3} (h : Observable y R)
    (hp : ∀ᶠ z in 𝓝 y, ProperRotation (R z)) (u v : Four) :
    body R u y ⨯₃ body R v y = vert 2 v (body R u) y - vert 2 u (body R v) y := by
  have de (a b : Four) : vert 2 a (vert 2 b R) y =
      (R y * hat (body R a y)) * hat (body R b y) + R y * hat (vert 2 a (body R b) y) := by
    have md := M2.derivAt_matMul (h.vert_deriv 2 a) (M3.deriv_hat ((body_observable h b).vert_deriv 2 a))
    have ze : verticalLine 2 a y 0 = y := by simp [verticalLine]
    have ha : vert 2 a R y = R y * hat (body R a y) := (body_tangent h hp a).self_of_nhds
    rw [← ha]
    exact (vert_congr (body_tangent h hp b) 2 a).self_of_nhds.trans
      (by simpa only [vert,ze] using md.deriv)
  have he := mixed_attitude h u v
  rw [de,de] at he
  have hh := congrArg (fun X => (R y).transpose * X) he
  simp only [Matrix.mul_add,← Matrix.mul_assoc,hp.self_of_nhds.1,one_mul] at hh
  have eq : hat (body R u y ⨯₃ body R v y) = hat (vert 2 v (body R u) y - vert 2 u (body R v) y) := by
    rw [← M3.body_comm,M3.hat_sub]
    linear_combination (norm:=abel) hh
  simpa only [M2.vee_hat] using congrArg M2.vee eq

/-- Two vectors perpendicular to one normal have a cross product parallel to it. -/
private theorem cross_perp {n a b : V3} (ha : n ⬝ᵥ a = 0) (hb : n ⬝ᵥ b = 0) :
    (a ⨯₃ b) ⨯₃ n = 0 := by
  have h : (a ⨯₃ b) ⨯₃ n = (n ⬝ᵥ a) • b - (n ⬝ᵥ b) • a := by
    funext i; fin_cases i <;> simp [cross_apply,dotProduct,Fin.sum_univ_three] <;> ring
  rw [h,ha,hb,zero_smul,zero_smul,sub_zero]

/-- A vector perpendicular to a nonzero normal is perpendicular to every parallel vector. -/
private theorem perp_transfer {a n x : V3} (hn : n ≠ 0) (he : a ⨯₃ n = 0) (hx : n ⬝ᵥ x = 0) :
    a ⬝ᵥ x = 0 := by
  have eq := cross_dot_cross a n x n
  rw [he,zero_dotProduct,hx,mul_zero,sub_zero] at eq
  exact (mul_eq_zero.mp eq.symm).resolve_right (dotProduct_self_eq_zero.not.mpr hn)

/-- A finite collection of tested linear combinations suffices to find one plane containing both directions. -/
private theorem common_plane {m : ℕ} (n : Fin m → V3) (a b : V3)
    (h : ∀ t : Fin (m+1), ∃ i, n i ⬝ᵥ (a+(t.val:ℝ) • b)=0) :
    ∃ i, n i ⬝ᵥ a=0 ∧ n i ⬝ᵥ b=0 := by
  choose g hg using h
  obtain ⟨i,l,hne,eq⟩ := Fintype.exists_ne_map_eq_of_card_lt g (by simp)
  have hi := hg i
  have hl := hg l
  rw [←eq] at hl
  simp only [dotProduct_add,dotProduct_smul,smul_eq_mul] at hi hl
  have ht : ((i.val:ℝ)-(l.val:ℝ)) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (Fin.val_ne_of_ne hne))
  have hz : ((i.val:ℝ)-(l.val:ℝ))*(n (g i) ⬝ᵥ b) = 0 := by linear_combination hi-hl
  have hb := (mul_eq_zero.mp hz).resolve_left ht
  exact ⟨g i,by simpa [hb] using hi,hb⟩

/-- Euclidean projection on a prescribed body normal as a continuous linear map. -/
def normalRead (a : V3) : V3 →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
  { toFun := fun x => a ⬝ᵥ x
    map_add' := fun _ _ => dotProduct_add _ _ _
    map_smul' := fun _ _ => dotProduct_smul _ _ _ }

/-- A single fixed plane contains both continuous body tangent fields on one whole neighborhood.
The finite normals disjoint from the reference pair are excluded on a common neighborhood. -/
theorem fixed_plane {R : OutputJet → Mat3} (h : Observable y R) {m : ℕ}
    (n : Fin m → V3) (hn : ∀ i, n i ≠ 0) (u v : Four)
    (hc : ∀ w : Four, ∀ᶠ z in 𝓝 y, ∃ i, n i ⬝ᵥ body R w z=0) :
    let a := body R u y ⨯₃ body R v y
    ∀ᶠ z in 𝓝 y, a ⬝ᵥ body R u z=0 ∧ a ⬝ᵥ body R v z=0 := by
  let a := body R u y ⨯₃ body R v y
  have hist (t : Fin (m+1)) : ∀ᶠ z in 𝓝 y,
      ∃ i, n i ⬝ᵥ (body R u z + (t.val:ℝ) • body R v z)=0 := by
    filter_upwards [hc (u+(t.val:ℝ) • v),h.near] with z hz hr
    rwa [body_linear hr] at hz
  have persist (i : Fin m) : ∀ᶠ z in 𝓝 y,
      n i ⬝ᵥ body R u z=0 ∧ n i ⬝ᵥ body R v z=0 → n i ⬝ᵥ body R u y=0 ∧ n i ⬝ᵥ body R v y=0 := by
    have c (w : Four) : ContinuousAt (fun z => n i ⬝ᵥ body R w z) y :=
      (normalRead (n i)).continuous.continuousAt.comp
        (obs_cont (body_observable h w))
    by_cases hu : n i ⬝ᵥ body R u y=0
    · by_cases hv : n i ⬝ᵥ body R v y=0
      · exact .of_forall fun _ _ => ⟨hu,hv⟩
      · exact ((c v).eventually_ne hv).mono fun _ hz hyp => False.elim (hz hyp.2)
    · exact ((c u).eventually_ne hu).mono fun _ hz hyp => False.elim (hz hyp.1)
  filter_upwards [eventually_all.mpr hist,eventually_all.mpr persist] with z hz hs
  obtain ⟨i,hx⟩ := common_plane n _ _ hz
  have hi := hs i hx
  exact ⟨perp_transfer (hn i) (cross_perp hi.1 hi.2) hx.1,perp_transfer (hn i) (cross_perp hi.1 hi.2) hx.2⟩

/-- In the full product of free jets the fixed plane holds on one connected open neighborhood. -/
theorem fixed_plane_connected {R : OutputJet → Mat3} (h : Observable y R) {m : ℕ}
    (n : Fin m → V3) (hn : ∀ i, n i ≠ 0) (u v : Four)
    (hc : ∀ w : Four, ∀ᶠ z in 𝓝 y, ∃ i, n i ⬝ᵥ body R w z=0) :
    let a := body R u y ⨯₃ body R v y
    ∃ S : Set OutputJet, IsOpen S ∧ y ∈ S ∧ IsConnected S ∧
      ∀ z ∈ S, a ⬝ᵥ body R u z=0 ∧ a ⬝ᵥ body R v z=0 := by
  obtain ⟨S,⟨hS,hy,hcS⟩,hs⟩ := (LocallyConnectedSpace.open_connected_basis y).mem_iff.mp
    (fixed_plane h n hn u v hc)
  exact ⟨S,hS,hy,hcS,fun _ hz => hs hz⟩

/-- Linearity and the real finite-subspace theorem place all four tangent columns in one plane. -/
theorem common_image_plane {R : OutputJet → Mat3} (h : Observable y R) {m : ℕ} (n : Fin m → V3)
    (hc : ∀ w : Four, ∃ i, n i ⬝ᵥ body R w y=0) : ∃ i, ∀ w, n i ⬝ᵥ body R w y=0 := by
  let d := fun w => body R w y
  have add (u v : Four) : d (u+v)=d u+d v := by simpa [d] using body_linear h u v 1
  have zero : d 0 = 0 := by
    have hz := add (0:Four) 0
    rw [zero_add] at hz
    exact (add_left_cancel (show d 0 + d 0 = d 0 + 0 from hz.symm.trans (add_zero _).symm))
  let L : Four →ₗ[ℝ] V3 := {
    toFun := d
    map_add' := add
    map_smul' := fun t v => by
      change d (t • v) = t • d v
      have ht : d (0+t • v) = d 0 + t • d v := body_linear h 0 v t
      simpa only [zero,zero_add] using ht }
  let ker (i : Fin m) := LinearMap.ker ((normalRead (n i)).toLinearMap.comp L)
  have cov : (⋃ i, (ker i : Set Four)) = Set.univ :=
    Set.eq_univ_of_forall fun w => Set.mem_iUnion.mpr (hc w)
  obtain ⟨i,hi⟩ := Subspace.exists_eq_top_of_iUnion_eq_univ cov
  exact ⟨i,fun w => (show w ∈ ker i from hi ▸ Submodule.mem_top)⟩

/-- The entire second-layer tangent image lies in a fixed two-plane on a connected open
neighborhood. Two fixed directions remain independent throughout that same neighborhood. -/
theorem fixed_tangent_image {R : OutputJet → Mat3} (h : Observable y R) {m : ℕ}
    (n : Fin m → V3) (hn : ∀ i, n i ≠ 0) (u v : Four) (hi : body R u y ⨯₃ body R v y ≠ 0)
    (hc : ∀ᶠ z in 𝓝 y, ∀ w : Four, ∃ i, n i ⬝ᵥ body R w z=0) :
    let a := body R u y ⨯₃ body R v y
    ∃ S : Set OutputJet, IsOpen S ∧ y ∈ S ∧ IsConnected S ∧ ∀ z ∈ S,
      body R u z ⨯₃ body R v z ≠ 0 ∧ ∀ w : Four, a ⬝ᵥ body R w z=0 := by
  let a := body R u y ⨯₃ body R v y
  have cross_smooth : ContDiff ℝ ∞ (fun p : V3 × V3 => p.1 ⨯₃ p.2) := by
    apply contDiff_pi.mpr; intro i; fin_cases i <;> simp [cross_apply] <;> fun_prop
  have cross_cont := obs_cont (((body_observable h u).pair (body_observable h v)).map _ cross_smooth)
  have rank : ∀ᶠ z in 𝓝 y, body R u z ⨯₃ body R v z ≠ 0 := cross_cont.eventually_ne hi
  have loc := fixed_plane h n hn u v (fun w => hc.mono fun _ h => h w)
  have all : ∀ᶠ z in 𝓝 y, body R u z ⨯₃ body R v z ≠ 0 ∧ ∀ w, a ⬝ᵥ body R w z=0 := by
    filter_upwards [loc,h.near,hc,rank] with z hz hr hcover hnt
    obtain ⟨i,all_i⟩ := common_image_plane hr n hcover
    have para : a ⨯₃ (body R u z ⨯₃ body R v z) = 0 := by
      rw [←cross_anticomm,cross_perp hz.1 hz.2,neg_zero]
    exact ⟨hnt,fun w => perp_transfer hnt para
      (perp_transfer (hn i) (cross_perp (all_i u) (all_i v)) (all_i w))⟩
  obtain ⟨S,⟨hS,hy,hS'⟩,hs⟩ := (LocallyConnectedSpace.open_connected_basis y).mem_iff.mp all
  exact ⟨S,hS,hy,hS',fun _ hz => hs hz⟩

/-- A rank-two body tangent confined to finitely many planes contradicts the actual Maurer--Cartan equation. -/
theorem no_finite_body_planes {R : OutputJet → Mat3} (h : Observable y R) (hp : ∀ᶠ z in 𝓝 y, ProperRotation (R z))
    {m : ℕ} (n : Fin m → V3) (hn : ∀ i, n i ≠ 0) (u v : Four) (ind : body R u y ⨯₃ body R v y ≠ 0)
    (hc : ∀ᶠ z in 𝓝 y, ∀ w : Four, ∃ i, n i ⬝ᵥ body R w z=0) : False := by
  let a := body R u y ⨯₃ body R v y
  let L : V3 →L[ℝ] ℝ := normalRead a
  obtain ⟨S,ho,hy,_,hall⟩ := fixed_tangent_image h n hn u v ind hc
  have nearS : ∀ᶠ z in 𝓝 y, z ∈ S := ho.mem_nhds hy
  have loc := nearS.mono fun z hz => (hall z hz).2
  have diff (w s : Four) (he : (fun z => L (body R w z)) =ᶠ[𝓝 y] fun _ => 0) : L (vert 2 s (body R w) y)=0 := by
    rw [← vert_linear (body_observable h w) L]
    exact (vert_congr he 2 s).self_of_nhds.trans (deriv_const _ _)
  have h1 := diff u v (loc.mono fun _ h => h u)
  have h2 := diff v u (loc.mono fun _ h => h v)
  have eq := congrArg L (maurer_cartan h hp u v)
  rw [map_sub,h1,h2,sub_zero] at eq
  exact ind (dotProduct_self_eq_zero.mp eq)

end RigidBodyFlatness.M4.Lower
