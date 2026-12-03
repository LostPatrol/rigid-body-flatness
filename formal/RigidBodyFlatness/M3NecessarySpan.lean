/- Finite column expansions with a remainder divisible by a derivative of the reference thrust. -/
module
public import RigidBodyFlatness.M3NecessaryCommute
import Mathlib.Tactic.Abel

@[expose] public section
noncomputable section
open Filter
open scoped Topology ContDiff

namespace RigidBodyFlatness.M3.Necessary

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The column operator `A₀ − D` acting on local free-jet representatives. -/
def transport (A : E →L[ℝ] E) (f : OutputJet → E) (y : OutputJet) : E := A (f y) - total f y

/-- A finite sum of smooth multiples of true columns and arbitrary smooth vectors
multiplied by derivatives of the reference thrust. Equality is required only as an open germ. -/
inductive Expansion (y : OutputJet) (c : ℕ → OutputJet → E) (m : ℕ → OutputJet → ℝ) :
    (OutputJet → E) → Prop where
  | zero : Expansion y c m (fun _ => 0)
  | column (k : ℕ) (a : OutputJet → ℝ) (ha : Observable y a) : Expansion y c m (fun z => a z • c k z)
  | weighted (k : ℕ) (a : OutputJet → E) (ha : Observable y a) : Expansion y c m (fun z => m k z • a z)
  | add {f g} (hf : Expansion y c m f) (hg : Expansion y c m g) : Expansion y c m (fun z => f z + g z)
  | neg {f} (hf : Expansion y c m f) : Expansion y c m (fun z => -f z)
  | congr {f g} (hf : Expansion y c m f) (he : g =ᶠ[𝓝 y] f) : Expansion y c m g

variable {y : OutputJet} {c : ℕ → OutputJet → E} {m : ℕ → OutputJet → ℝ}

/-- Every finite expansion remains a finite smooth observable. -/
theorem Expansion.observable {f} (h : Expansion y c m f) (hc : ∀ k, Observable y (c k))
    (hm : ∀ k, Observable y (m k)) : Observable y f := by
  induction h with
  | zero => exact observable_const y 0
  | column k a ha => exact ha.smul (hc k)
  | weighted k a ha => exact (hm k).smul ha
  | add _ _ ih jh => exact ih.add jh
  | neg _ ih => exact ih.neg
  | congr _ he ih => exact ih.congr he

/-- Applying the column operator differentiates the multipliers by Leibniz's rule.
The genuine controllability recurrence shifts a column once, and every derivative of
a weighted remainder still contains a derivative of thrust. -/
theorem Expansion.transport {f} (h : Expansion y c m f) (A : E →L[ℝ] E)
    (hc : ∀ k, Observable y (c k)) (hm : ∀ k, Observable y (m k))
    (columns : ∀ k, transport A (c k) =ᶠ[𝓝 y] c (k+1))
    (weights : ∀ k, total (m k) =ᶠ[𝓝 y] m (k+1)) : Expansion y c m (transport A f) := by
  induction h with
  | zero => exact Expansion.zero.congr (.of_forall fun z => by simp [Necessary.transport, total])
  | column k a ha =>
    apply ((Expansion.column (k+1) a ha).add (Expansion.column k _ ha.total.neg)).congr
    filter_upwards [ha.near, (hc k).near, columns k] with z h₁ h₂ hz
    change A (a z • c k z) - total (fun w => a w • c k w) z = _
    rw [map_smul, total_smul h₁ h₂, ← hz]
    unfold Necessary.transport; simp only [smul_sub, neg_smul]; abel
  | weighted k a ha =>
    have hs : Observable y (Necessary.transport A a) := by
      change Observable y (fun z => A (a z) - total a z)
      simpa only [sub_eq_add_neg] using (ha.map A A.contDiff).add ha.total.neg
    apply ((Expansion.weighted k _ hs).add (Expansion.weighted (k+1) _ ha.neg)).congr
    filter_upwards [ha.near, (hm k).near, weights k] with z h₁ h₂ hz
    change A (m k z • a z) - total (fun w => m k w • a w) z = _
    rw [map_smul, total_smul h₂ h₁, hz]
    unfold Necessary.transport; simp only [smul_sub, smul_neg]; abel
  | add hf hg ih jh =>
    apply (ih.add jh).congr
    filter_upwards [(hf.observable hc hm).near, (hg.observable hc hm).near] with z h₁ h₂
    unfold Necessary.transport; rw [map_add, total_add h₁ h₂]; abel
  | neg hf ih =>
    apply ih.neg.congr
    filter_upwards [(hf.observable hc hm).near] with z h₁
    unfold Necessary.transport; rw [map_neg, total_neg h₁]; abel
  | congr hf he ih =>
    apply ih.congr
    filter_upwards [he, total_congr he] with z h₁ h₂
    unfold Necessary.transport; rw [h₁, h₂]

/-- All weighted terms in a finite expansion vanish at a formally zero-thrust center.
The resulting state variation belongs to the span of actual axis columns. -/
theorem Expansion.mem_span {f} (h : Expansion y c m f) (hm : ∀ k, m k y = 0) :
    f y ∈ Submodule.span ℝ (Set.range fun k => c k y) := by
  let W := Submodule.span ℝ (Set.range fun k => c k y)
  induction h with
  | zero => exact W.zero_mem
  | column k a _ => exact W.smul_mem _ (Submodule.subset_span ⟨k, rfl⟩)
  | weighted k _ _ => simp [hm]
  | add _ _ ih jh => exact W.add_mem ih jh
  | neg _ ih => exact W.neg_mem ih
  | congr _ he ih => exact he.self_of_nhds ▸ ih

/-- Descend through every layer of a finite inverse. The finite bound belongs to the
inverse representative only; no rank or vanishing condition is inferred from a finite truncation. -/
theorem expansion_vertical (A : E →L[ℝ] E) (gravity : E) {s : OutputJet → E}
    (hs : Observable y s) (hc : ∀ k, Observable y (c k)) (hm : ∀ k, Observable y (m k))
    (columns : ∀ k, transport A (c k) =ᶠ[𝓝 y] c (k+1))
    (weights : ∀ k, total (m k) =ᶠ[𝓝 y] m (k+1))
    (dyn : total s =ᶠ[𝓝 y] fun z => A (s z) + gravity + m 0 z • c 0 z)
    (q : ℕ) (u : Four) (highest : vert (q+1) u s =ᶠ[𝓝 y] fun _ => 0) :
    ∀ k, k ≤ q+1 → Expansion y c m (vert k u s) := by
  have step (k : ℕ) (hi : Expansion y c m (vert (k+1) u s)) : Expansion y c m (vert k u s) := by
    apply (((hi.transport A hc hm columns weights).add (Expansion.column 0 _ ((hm 0).vert (k+1) u))).add
      (Expansion.weighted 0 _ ((hc 0).vert (k+1) u))).congr
    filter_upwards [hs.near, (hc 0).near, (hm 0).near, vert_congr dyn (k+1) u] with z h₁ h₂ h₃ heq
    have h := (vert_total s h₁ k u).symm.trans heq
    have la := h₁.map A A.contDiff
    rw [vert_add (la.add (observable_const z gravity)) (h₃.smul h₂),
      vert_add la (observable_const z gravity), vert_linear h₁ A, vert_smul h₃ h₂] at h
    have hcst : vert (k+1) u (fun _ => gravity) z = 0 := by simp [vert]
    rw [hcst, add_zero] at h
    apply (eq_sub_of_add_eq h).trans
    unfold Necessary.transport; abel
  have down (d : ℕ) : ∀ k, q+1 = k+d → Expansion y c m (vert k u s) := by
    induction d with
    | zero => intro k hk; simpa only [← show q+1 = k by omega] using Expansion.zero.congr highest
    | succ d ih => intro k hk; exact step k (ih (k+1) (by omega))
  exact fun k hk => down (q+1-k) k (by omega)

end RigidBodyFlatness.M3.Necessary
