/- A finite smooth combination of the actual input columns under an arbitrary time-varying drift. -/
module
public import RigidBodyFlatness.M3NecessaryCommute
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace RigidBodyFlatness.M5
open Filter M3.Necessary
open scoped Topology Matrix.Norms.Elementwise
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {y : OutputJet} {c : ℕ → Fin 4 → OutputJet → E}

/-- Finite local combinations of the four original input columns and their time iterates. -/
inductive Columns (y : OutputJet) (c : ℕ → Fin 4 → OutputJet → E) : (OutputJet → E) → Prop where
  | zero : Columns y c 0
  | term (k i) (f : OutputJet → ℝ) (hs : Observable y f) : Columns y c (fun z => f z • c k i z)
  | add {f g} (h : Columns y c f) (l : Columns y c g) : Columns y c (fun z => f z + g z)
  | congr {f g} (h : Columns y c f) (e : f =ᶠ[𝓝 y] g) : Columns y c g

/-- Every such expression evaluates into the true real span at the center. -/
theorem Columns.value {f} (h : Columns y c f) :
    f y ∈ Submodule.span ℝ (Set.range fun p : ℕ × Fin 4 => c p.1 p.2 y) := by
  let S := Submodule.span ℝ (Set.range fun p : ℕ × Fin 4 => c p.1 p.2 y)
  induction h with
  | zero => exact S.zero_mem
  | term k i f _ => exact S.smul_mem _ (Submodule.subset_span ⟨(k,i),rfl⟩)
  | add _ _ a b => exact S.add_mem a b
  | congr _ e a => exact e.self_of_nhds ▸ a

/-- Finite combinations remain local observables, so the true product rule applies. -/
theorem Columns.smooth {f} (h : Columns y c f) (hc : ∀ k i, Observable y (c k i)) : Observable y f := by
  induction h with
  | zero => exact observable_const y 0
  | term k i f a => exact a.smul (hc _ _)
  | add _ _ a b => exact a.add b
  | congr _ e a => exact a.congr e.symm

/-- The time-varying operator A(t)-D sends finite column combinations to finite combinations. -/
theorem Columns.step {f} (h : Columns y c f) (A : OutputJet → E →L[ℝ] E) (hc : ∀ k i, Observable y (c k i))
    (shift : ∀ k i, (fun z => A z (c k i z) - total (c k i) z) =ᶠ[𝓝 y] c (k+1) i) :
    Columns y c (fun z => A z (f z) - total f z) := by
  induction h with
  | zero => exact Columns.zero.congr (.of_forall fun z => by simp [total])
  | term k i f hf =>
    apply ((Columns.term (k+1) i f hf).add (Columns.term k i _ hf.total.neg)).congr
    filter_upwards [hf.near,(hc k i).near,shift k i] with z hs hn he
    rw [total_smul hs hn,map_smul,← he,smul_sub,neg_smul]; abel
  | add p q hp hq =>
    apply (hp.add hq).congr
    filter_upwards [(p.smooth hc).near,(q.smooth hc).near] with z a b
    rw [map_add,total_add a b]; abel
  | congr h e ih => exact ih.congr ((e.and (total_congr e)).mono fun _ h => by dsimp only; rw [h.1,h.2])

/-- Independent input amplitudes give a finite combination of the four zeroth columns. -/
theorem Columns.sum_terms (a : Fin 4 → OutputJet → ℝ) (ha : ∀ i, Observable y (a i)) :
    Columns y c (fun z => ∑ i, a i z • c 0 i z) := by
  apply ((Columns.term 0 0 _ (ha 0)).add ((Columns.term 0 1 _ (ha 1)).add
    ((Columns.term 0 2 _ (ha 2)).add (Columns.term 0 3 _ (ha 3))))).congr
  exact .of_forall fun z => by simp [Fin.sum_univ_four]; abel

end RigidBodyFlatness.M5
