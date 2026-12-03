/- Finite variational operators with formal physical-time coefficients, round9 §3.1. -/
module
public import RigidBodyFlatness.Height
public import RigidBodyFlatness.WeightedObstruction
public import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Tactic

@[expose] public section
noncomputable section

open PowerSeries

namespace RigidBodyFlatness.WeightedOperator

/-- Formal scalar Taylor series in physical time measured from the reference instant. -/
abbrev Series := PowerSeries ℝ

/-- Apply the consecutive left coefficients starting at `start` to successive derivatives of
the free variation `v`. In particular, `act a width 0 v` is the finite scalar operator. -/
def act (a : ℕ → Series) : (width start : ℕ) → Series → Series
  | 0, _, _ => 0
  | n + 1, j, v => a j * v + act a n (j + 1) (derivative v)

/-- The recursive action is the standard sum of left coefficients times iterated derivatives. -/
theorem act_eq_sum (a : ℕ → Series) (n j : ℕ) (v : Series) :
    act a n j v = ∑ k ∈ Finset.range n, a (j + k) * (derivative^[k] v) := by
  induction n generalizing j v with
  | zero => simp [act]
  | succ n ih =>
    rw [act, ih, Finset.sum_range_succ']
    simp only [Nat.add_zero, Function.iterate_zero_apply, Function.iterate_succ_apply,
      Nat.add_succ, Nat.succ_add, add_comm (a j * v)]

/-- Read a coefficient, extending a finite operator by zero. -/
def row (a : ℕ → Series) (width j : ℕ) : Series := if j < width then a j else 0

/-- The tail polynomial in the derivative after removing its first `j` coefficients. -/
private def tail (a : ℕ → Series) (width j : ℕ) (v : Series) : Series :=
  act a (width - j) j v

/-- A finite operator annihilates the zero variation. -/
private theorem act_zero (a : ℕ → Series) (n j : ℕ) : act a n j 0 = 0 := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih => simp [act, ih]

/-- Split off one left coefficient, including at and beyond the order cutoff. -/
private theorem tail_cons (a : ℕ → Series) (width j : ℕ) (v : Series) :
    tail a width j v = row a width j * v + tail a width (j + 1) (derivative v) := by
  by_cases h : j < width
  · have hs : width - j = (width - (j + 1)) + 1 := by omega
    simp only [tail, hs, act, row, ite_eq_left h]
  · simp [tail, row, h, show width - j = 0 by omega, show width - (j + 1) = 0 by omega, act]

/-- The constant free variation reads the leading coefficient of any tail. -/
private theorem tail_one (a : ℕ → Series) (width j : ℕ) :
    tail a width j 1 = row a width j := by
  rw [tail_cons, PowerSeries.derivative_one, tail, act_zero, mul_one, add_zero]

/-- Every formal real variation is itself the derivative of a freely specifiable variation. -/
private theorem derivative_surjective : Function.Surjective (derivative (R := ℝ)) := by
  intro v
  let antiderivative : ℕ → ℝ
    | 0 => 0
    | n + 1 => coeff n v / (n + 1)
  refine ⟨PowerSeries.mk antiderivative, ?_⟩
  ext n
  rw [coeff_derivative, coeff_mk]
  exact div_mul_cancel₀ _ (by positivity)

variable {ι : Type*} [Fintype ι]

/-- Separate the current weighted coefficient from the tails of all channels. -/
private theorem split_weighted (h : ι → Series) (m : ι → ℕ → Series) (width : ι → ℕ)
    (j : ℕ) (v : Series) :
    (∑ i, h i * tail (m i) (width i) j v) =
    (∑ i, h i * row (m i) (width i) j) * v +
      ∑ i, h i * tail (m i) (width i) (j + 1) (derivative v) := by
  rw [Finset.sum_mul, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [tail_cons (m i) (width i) j v]
  ring

/-- Left multiplication by the derivative also shifts the preceding operator coefficient. -/
private def previous (p : ℕ → Series) (width : ℕ) : ℕ → Series
  | 0 => 0
  | j + 1 => row p width j

/-- Extract all nonconstant differential coefficients from an identity on *every* formal
variation. Here `bound` and `width i` count the coefficient slots, starting at derivative zero. -/
theorem compare_coefficients (p : ℕ → Series) (bound : ℕ) (h : ι → Series)
    (m : ι → ℕ → Series) (width : ι → ℕ)
    (op : ∀ v : Series, derivative (act p bound 0 v) =
      ∑ i, h i * act (m i) (width i) 0 v) (j : ℕ) :
    row p bound j + derivative (row p bound (j + 1)) =
      ∑ i, h i * row (m i) (width i) (j + 1) := by
  have tails (k : ℕ) (v : Series) :
      previous p bound k * v + derivative (tail p bound k v) =
        ∑ i, h i * tail (m i) (width i) k v := by
    induction k generalizing v with
    | zero => simpa [previous, tail] using op v
    | succ k ih =>
      -- Evaluation at 1 removes all differentiated test terms at the current order.
      have hc := ih 1
      simp only [tail_one, mul_one] at hc
      -- Every new input v = Du occurs, so the shortened identity still holds for all v.
      obtain ⟨u, hu⟩ := derivative_surjective v
      have step := ih u
      rw [tail_cons p bound k u, map_add, Derivation.leibniz, split_weighted, ← hc, hu] at step
      simp only [smul_eq_mul] at step
      change row p bound k * v + derivative (tail p bound (k + 1) v) = _
      linear_combination step
  simpa only [tail_one, mul_one, previous] using tails (j + 1) 1

/-- In derivative-value coordinates, formal multiplication has the ordinary Leibniz weights. -/
theorem derivativeAt_product (u v : Series) (k : ℕ) :
    Height.derivativeAt (u * v) k =
      WeightedObstruction.weightedProduct (Height.derivativeAt u) (Height.derivativeAt v) k := by
  simp only [WeightedObstruction.weightedProduct, Height.derivativeAt_eq_factorial_mul_coeff,
    smul_eq_mul]
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => coeff a u * coeff b v),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  have hw : (k.choose a : ℝ) * (a.factorial : ℝ) * ((k - a).factorial : ℝ) = (k.factorial : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial (Finset.mem_range_succ_iff.mp ha)
  rw [← hw]
  ring

/-- An additional formal derivative shifts the derivative-value coordinate by one. -/
private theorem derivativeAt_shift (v : Series) (k : ℕ) :
    Height.derivativeAt (derivative v) k = Height.derivativeAt v (k + 1) := by
  simp only [Height.derivativeAt, Function.iterate_succ_apply]

/-- The derivative-value map respects finite channel sums. -/
private theorem derivativeAt_sum (f : ι → Series) (k : ℕ) :
    Height.derivativeAt (∑ i, f i) k = ∑ i, Height.derivativeAt (f i) k := by
  simp [Height.derivativeAt_eq_factorial_mul_coeff, Finset.mul_sum]

/-- Vanishing of all coefficient centers forces zero output at the center for every variation. -/
private theorem act_center_of_rows (p : ℕ → Series) (bound : ℕ)
    (hz : ∀ j < bound, constantCoeff (p j) = 0) (n j : ℕ) (hn : n + j ≤ bound) (v : Series) :
    constantCoeff (act p n j v) = 0 := by
  induction n generalizing j v with
  | zero => simp [act]
  | succ n ih =>
    rw [act, map_add, map_mul, hz j (by omega), ih (j + 1) (by omega)]
    simp

/-- Apply the derivative-value descent after choosing any genuine upper bounds on channel order. -/
private theorem center_with_bounds (p : ℕ → Series) (bound : ℕ) (h : ι → Series)
    (m : ι → ℕ → Series) (width ord : ι → ℕ)
    (orders : ∀ i, (ord i : ℕ∞) ≤ (h i).order)
    (channels : ∀ i j, ord i < j → row (m i) (width i) j = 0)
    (op : ∀ v : Series, derivative (act p bound 0 v) =
      ∑ i, h i * act (m i) (width i) 0 v) :
    (∀ j < bound, constantCoeff (p j) = 0) ∧ ∀ v : Series, constantCoeff (act p bound 0 v) = 0 := by
  let pp := fun j => Height.derivativeAt (row p bound j)
  let mm := fun i l => Height.derivativeAt (row (m i) (width i) l)
  have hc (j k : ℕ) : pp j k + pp (j + 1) (k + 1) =
      ∑ i, WeightedObstruction.weightedProduct (Height.derivativeAt (h i)) (mm i (j + 1)) k := by
    have c := congrArg (fun a => Height.derivativeAt a k)
      (compare_coefficients p bound h m width op j)
    have add (a b : Series) : Height.derivativeAt (a + b) k =
        Height.derivativeAt a k + Height.derivativeAt b k := by
      simp [Height.derivativeAt_eq_factorial_mul_coeff, mul_add]
    simpa only [add, derivativeAt_sum, derivativeAt_product, derivativeAt_shift] using c
  have descent := WeightedObstruction.weighted_descent ord (fun i => Height.derivativeAt (h i)) mm pp bound
    (fun i k hk => by
      rw [Height.derivativeAt_eq_factorial_mul_coeff, (nat_le_order_iff.mp (orders i)) k hk, mul_zero])
    (fun i l hl k => by simp [mm, channels i l hl, Height.derivativeAt_eq_factorial_mul_coeff])
    (fun j hj k => by simp [pp, row, Nat.not_lt.mpr hj, Height.derivativeAt_eq_factorial_mul_coeff]) hc
  have hz (j : ℕ) (hj : j < bound) : constantCoeff (p j) = 0 := by
    simpa [pp, row, hj, Height.derivativeAt] using descent j
  exact ⟨hz, act_center_of_rows p bound hz bound 0 (by simp)⟩

/-- The vanishing-order obstruction of §3.1, stated using the actual nonzero channel
coefficients. Each weight may have finite order or be the zero Taylor series. -/
theorem center_vanishes_of_support (p : ℕ → Series) (bound : ℕ) (h : ι → Series)
    (m : ι → ℕ → Series) (width : ι → ℕ)
    (support : ∀ i j, j < width i → m i j ≠ 0 → (j : ℕ∞) ≤ (h i).order)
    (op : ∀ v : Series, derivative (act p bound 0 v) =
      ∑ i, h i * act (m i) (width i) 0 v) :
    (∀ j < bound, constantCoeff (p j) = 0) ∧ ∀ v : Series, constantCoeff (act p bound 0 v) = 0 := by
  let ord := fun i => (min (h i).order (width i : ℕ∞)).toNat
  have hord (i : ι) : (ord i : ℕ∞) = min (h i).order (width i : ℕ∞) :=
    ENat.natCast_toNat (ne_top_of_le_ne_top (by simp) (min_le_right _ _))
  apply center_with_bounds p bound h m width ord (fun i => (hord i).le.trans (min_le_left _ _)) _ op
  intro i j hj
  by_cases hw : j < width i
  · rw [row, ite_eq_left hw]
    by_contra hn
    have hle : (j : ℕ∞) ≤ (ord i : ℕ∞) := by
      rw [hord]
      exact le_min (support i j hw hn) (by exact_mod_cast hw.le)
    exact (Nat.not_le_of_gt hj) (by exact_mod_cast hle)
  · simp [row, hw]

/-- In particular, it suffices that each channel be presented through derivative order
`ord i` and its weight have formal vanishing order at least `ord i`. -/
theorem center_vanishes (p : ℕ → Series) (bound : ℕ) (h : ι → Series)
    (m : ι → ℕ → Series) (ord : ι → ℕ)
    (orders : ∀ i, (ord i : ℕ∞) ≤ (h i).order)
    (op : ∀ v : Series, derivative (act p bound 0 v) =
      ∑ i, h i * act (m i) (ord i + 1) 0 v) :
    (∀ j < bound, constantCoeff (p j) = 0) ∧ ∀ v : Series, constantCoeff (act p bound 0 v) = 0 :=
  center_vanishes_of_support p bound h m (fun i => ord i + 1)
    (fun i _ hj _ => le_trans (by exact_mod_cast Nat.le_of_lt_succ hj) (orders i)) op

/-- If one free variation gives a nonzero central invariant, a genuinely nonzero channel
coefficient has derivative order strictly above its weight's vanishing order. -/
theorem order_witness (p : ℕ → Series) (bound : ℕ) (h : ι → Series)
    (m : ι → ℕ → Series) (width : ι → ℕ)
    (op : ∀ v : Series, derivative (act p bound 0 v) =
      ∑ i, h i * act (m i) (width i) 0 v)
    (live : ∃ v : Series, constantCoeff (act p bound 0 v) ≠ 0) :
    ∃ i j, j < width i ∧ m i j ≠ 0 ∧ (h i).order < (j : ℕ∞) := by
  by_contra hn
  obtain ⟨v, hv⟩ := live
  refine hv ((center_vanishes_of_support p bound h m width ?_ op).2 v)
  intro i j hj hm
  exact le_of_not_gt (fun bad => hn ⟨i, j, hj, hm, bad⟩)

/-- For a row acting on several independent free outputs, a nonzero central invariant
forces a genuine coefficient in one output component above its channel's vanishing order. -/
theorem row_order_witness {κ : Type*} [Fintype κ] (p : κ → ℕ → Series) (bound : κ → ℕ)
    (h : ι → Series) (m : ι → κ → ℕ → Series) (width : ι → κ → ℕ)
    (op : ∀ v : κ → Series, derivative (∑ k, act (p k) (bound k) 0 (v k)) =
      ∑ i, h i * ∑ k, act (m i k) (width i k) 0 (v k))
    (live : ∃ v : κ → Series, constantCoeff (∑ k, act (p k) (bound k) 0 (v k)) ≠ 0) :
    ∃ k i j, j < width i k ∧ m i k j ≠ 0 ∧ (h i).order < (j : ℕ∞) := by
  classical
  obtain ⟨v, hv⟩ := live
  obtain ⟨k, hk⟩ : ∃ k, constantCoeff (act (p k) (bound k) 0 (v k)) ≠ 0 := by
    by_contra! hz
    exact hv (by simp [map_sum, hz])
  -- Test the full operator with one free output at a time.
  have single (a : κ → ℕ → Series) (b : κ → ℕ) (w : Series) :
      ∑ t, act (a t) (b t) 0 ((Pi.single k w : κ → Series) t) = act (a k) (b k) 0 w := by
    rw [Finset.sum_eq_single k]
    · simp
    · intro t _ ht
      simp [Pi.single_eq_of_ne ht, act_zero]
    · simp
  refine ⟨k, order_witness (p k) (bound k) h (fun i => m i k) (fun i => width i k) ?_ ⟨v k, hk⟩⟩
  intro w
  simpa only [single] using op (Pi.single k w)

end RigidBodyFlatness.WeightedOperator
