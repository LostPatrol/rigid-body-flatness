/- Weighted vertical coefficients of a bounded complete inverse, in the actual Cartan direction. -/
module
public import RigidBodyFlatness.M3NecessaryCommute
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace RigidBodyFlatness.M6
open Filter M3.Necessary
open scoped Topology Matrix.Norms.Elementwise

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Physical-time derivatives of one scalar coefficient of a raw-input variation. -/
def coeffD (f : OutputJet → ℝ) : ℕ → OutputJet → ℝ
  | 0 => f
  | d+1 => total (coeffD f d)

/-- All derivatives of an actual smooth finite coefficient remain smooth finite germs. -/
theorem coeffD_observable {y : OutputJet} {f : OutputJet → ℝ} (h : Observable y f) (d : ℕ) :
    Observable y (coeffD f d) := by
  induction d with
  | zero => exact h
  | succ d ih => exact ih.total

/-- A state coefficient at output slot l uses scalar coefficients from input slot
n = l+1+k+d ≤ L. Here k is the original column index and d its coefficient's time-derivative order. -/
inductive WeightedColumns (y : OutputJet) (c : ℕ → Fin 4 → OutputJet → E)
    (a : ℕ → Fin 4 → OutputJet → ℝ) (L l : ℕ) : (OutputJet → E) → Prop where
  | zero : WeightedColumns y c a L l 0
  | term (n k d : ℕ) (i : Fin 4) (hn : n ≤ L) (weight : n = l+1+k+d) :
      WeightedColumns y c a L l (fun z => coeffD (a n i) d z • c k i z)
  | add {f g} (hf : WeightedColumns y c a L l f) (hg : WeightedColumns y c a L l g) :
      WeightedColumns y c a L l (fun z => f z + g z)
  | neg {f} (hf : WeightedColumns y c a L l f) :
      WeightedColumns y c a L l (fun z => -f z)
  | congr {f g} (hf : WeightedColumns y c a L l f) (e : f =ᶠ[𝓝 y] g) :
      WeightedColumns y c a L l g

namespace WeightedColumns

variable {y : OutputJet} {c : ℕ → Fin 4 → OutputJet → E} {a : ℕ → Fin 4 → OutputJet → ℝ}
    {L l : ℕ} {f : OutputJet → E}

/-- Weighted expressions are finite smooth germs, including when their displayed representative changes. -/
theorem observable (h : WeightedColumns y c a L l f)
    (hc : ∀ k i, Observable y (c k i)) (ha : ∀ n i, Observable y (a n i)) : Observable y f := by
  induction h with
  | zero => exact observable_const y 0
  | term n k d i _ _ => exact (coeffD_observable (ha n i) d).smul (hc k i)
  | add _ _ hf hg => exact hf.add hg
  | neg _ hf => exact hf.neg
  | congr _ e hf => exact hf.congr e.symm

/-- Evaluating the weight identity bounds the contributing column indices by k < L-l. -/
theorem value (h : WeightedColumns y c a L l f) :
    f y ∈ Submodule.span ℝ (Set.range fun p : Fin (L-l) × Fin 4 => c p.1.val p.2 y) := by
  let W := Submodule.span ℝ (Set.range fun p : Fin (L-l) × Fin 4 => c p.1.val p.2 y)
  induction h with
  | zero => exact W.zero_mem
  | term n k d i hn weight => exact W.smul_mem _ (Submodule.subset_span ⟨(⟨k, by omega⟩,i),rfl⟩)
  | add _ _ hf hg => exact W.add_mem hf hg
  | neg _ hf => exact W.neg_mem hf
  | congr _ e hf => exact e.self_of_nhds ▸ hf

/-- The product rule assigns one unit to the physical column or one to the scalar coefficient.
The latter term has the minus sign from A-D. -/
theorem step (h : WeightedColumns y c a L (l+1) f) (A : OutputJet → E →L[ℝ] E)
    (hc : ∀ k i, Observable y (c k i)) (ha : ∀ n i, Observable y (a n i))
    (shift : ∀ k i, (fun z => A z (c k i z) - total (c k i) z) =ᶠ[𝓝 y] c (k+1) i) :
    WeightedColumns y c a L l (fun z => A z (f z) - total f z) := by
  induction h with
  | zero => exact zero.congr (.of_forall fun z => by simp [total])
  | term n k d i hn weight =>
    apply ((term n (k+1) d i hn (by omega)).add (term n k (d+1) i hn (by omega)).neg).congr
    filter_upwards [(coeffD_observable (ha n i) d).near,(hc k i).near,shift k i] with z hg ht he
    rw [total_smul hg ht,map_smul,←he,smul_sub]
    abel
  | add p q hp hq =>
    apply (hp.add hq).congr
    filter_upwards [(p.observable hc ha).near,(q.observable hc ha).near] with z hs ht
    rw [map_add,total_add hs ht]; abel
  | neg p hp =>
    apply hp.neg.congr
    filter_upwards [(p.observable hc ha).near] with z hs
    rw [map_neg,total_neg hs]; abel
  | congr _ e ih =>
    exact ih.congr ((e.and (total_congr e)).mono fun _ hz => by dsimp only; rw [hz.1,hz.2])

/-- The direct input of slot l+1 has column degree zero and undifferentiated coefficient. -/
theorem inputs (h : l+1 ≤ L) :
    WeightedColumns y c a L l (fun z => ∑ i, a (l+1) i z • c 0 i z) := by
  have b (i : Fin 4) := term (y:=y) (c:=c) (a:=a) (l+1) 0 0 i h (by omega : l+1=l+1+0+0)
  apply ((b 0).add ((b 1).add ((b 2).add (b 3)))).congr
  exact .of_forall fun z => by simp [Fin.sum_univ_four,coeffD]; abel

end WeightedColumns
end RigidBodyFlatness.M6
