/- Leibniz laws and arbitrary-layer Cartan commutation for finite smooth free-jet germs. -/
module
public import RigidBodyFlatness.M3NecessaryCalc

@[expose] public section
noncomputable section
open Filter
open scoped Topology ContDiff Matrix.Norms.Elementwise

namespace RigidBodyFlatness.M3.Necessary

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {y : OutputJet}

/-- Smooth sums of finite observables have a common finite arity. -/
theorem Observable.add {f g : OutputJet → E} (hf : Observable y f) (hg : Observable y g) :
    Observable y (fun z => f z + g z) := (hf.pair hg).map (fun a : E × E => a.1 + a.2) (by fun_prop)

/-- Smooth scalar products of finite observables have a common finite arity. -/
theorem Observable.smul {a : OutputJet → ℝ} {f : OutputJet → E} (ha : Observable y a)
    (hf : Observable y f) : Observable y (fun z => a z • f z) :=
  (ha.pair hf).map (fun v : ℝ × E => v.1 • v.2) (by fun_prop)

/-- Negation preserves the chosen finite local arity. -/
theorem Observable.neg {f : OutputJet → E} (hf : Observable y f) : Observable y (fun z => -f z) :=
  hf.map Neg.neg (by fun_prop)

/-- The Cartan derivative is additive on smooth output germs. -/
theorem total_add {f g : OutputJet → E} (hf : Observable y f) (hg : Observable y g) :
    total (fun z => f z + g z) y = total f y + total g y := (hf.time_deriv.add hg.time_deriv).deriv

/-- The Cartan derivative commutes with additive inverses. -/
theorem total_neg {f : OutputJet → E} (hf : Observable y f) :
    total (fun z => -f z) y = -total f y := hf.time_deriv.neg.deriv

/-- Leibniz's rule on the physical-time probe. -/
theorem total_smul {a : OutputJet → ℝ} {f : OutputJet → E} (ha : Observable y a) (hf : Observable y f) :
    total (fun z => a z • f z) y = a y • total f y + total a y • f y := by
  have h := (ha.time_deriv.smul hf.time_deriv).deriv
  rw [(timeLine_curve y).center] at h
  exact h

/-- Arbitrary-layer variations add on sums of smooth observables. -/
theorem vert_add {f g : OutputJet → E} (hf : Observable y f) (hg : Observable y g) (k) (u) :
    vert k u (fun z => f z + g z) y = vert k u f y + vert k u g y :=
  ((hf.vert_deriv k u).add (hg.vert_deriv k u)).deriv

/-- Leibniz's rule on the independent vertical probe. -/
theorem vert_smul {a : OutputJet → ℝ} {f : OutputJet → E} (ha : Observable y a) (hf : Observable y f)
    (k) (u) : vert k u (fun z => a z • f z) y = a y • vert k u f y + vert k u a y • f y := by
  have h := ((ha.vert_deriv k u).smul (hf.vert_deriv k u)).deriv
  simp only [show verticalLine k u y 0 = y by simp [verticalLine]] at h
  exact h

/-- A fixed linear readout commutes with every vertical variation. -/
theorem vert_linear {f : OutputJet → E} (hf : Observable y f) (L : E →L[ℝ] F) (k) (u) :
    vert k u (fun z => L (f z)) y = L (vert k u f y) :=
  (L.hasFDerivAt.comp_hasDerivAt 0 (hf.vert_deriv k u)).deriv

/-- At every layer the two finite-prefix probes have the exact commutator required for
descending coefficient comparison. The proof uses symmetry of the actual second derivative. -/
theorem vert_total (f : OutputJet → E) (hf : Observable y f) (k : ℕ) (u : Four) :
    vert (k+1) u (total f) y = vert k u f y + total (vert (k+1) u f) y := by
  obtain ⟨n, g, hs, he⟩ := hf
  let A := fderiv ℝ g
  let H := fderiv ℝ A (freePrefix n y)
  let d := slot n (k+1) u
  let v := velocity n y
  have smooth := hs.self_of_nhds
  have hdA : DifferentiableAt ℝ A (freePrefix n y) :=
    (smooth.fderiv_right (m := 1) (by simp)).differentiableAt (by simp)
  have h0 : verticalLine (k+1) u y 0 = y := by simp [verticalLine]
  have t0 := (timeLine_curve y).center
  have ht : total f =ᶠ[𝓝 y] fun z => A (freePrefix n z) (velocity n z) :=
    (total_congr he).trans (hs.mono fun z hz =>
      ((timeLine_curve z).deriv n g (hz.differentiableAt (by simp))).deriv)
  have hv (j : ℕ) : vert j u f =ᶠ[𝓝 y] fun z => A (freePrefix n z) (slot n j u) :=
    (vert_congr he j u).trans (hs.mono fun z hz => vert_rep n j u g z (hz.differentiableAt (by simp)))
  have vd : HasDerivAt (fun s => freePrefix n (verticalLine (k+1) u y s)) d 0 :=
    affine_deriv (freePrefix n y) d
  have td : HasDerivAt (fun s => freePrefix n (timeLine y s)) v 0 := affine_deriv (freePrefix n y) v
  have shift : HasDerivAt (fun s => velocity n (verticalLine (k+1) u y s)) (slot n k u) 0 := by
    refine (hasDerivAt_const _ _).prodMk (hasDerivAt_pi.mpr fun i => ?_)
    simpa [velocity, verticalLine, slot] using affine_deriv (y.2 (i.val + 1))
      (if i.val = k then u else 0)
  have dAv := hdA.hasFDerivAt.comp_hasDerivAt_of_eq 0 vd (congrArg (freePrefix n) h0.symm)
  have dAt := hdA.hasFDerivAt.comp_hasDerivAt_of_eq 0 td (congrArg (freePrefix n) t0.symm)
  have c₁ : vert (k+1) u (total f) y = H d v + A (freePrefix n y) (slot n k u) := by
    apply (vert_congr ht (k+1) u).self_of_nhds.trans
    have h := (dAv.clm_apply shift).deriv
    simp only [Function.comp_apply, h0] at h
    exact h
  have c₂ : total (vert (k+1) u f) y = H v d := by
    apply (total_congr (hv (k+1))).self_of_nhds.trans
    have h := (dAt.clm_apply (hasDerivAt_const (0 : ℝ) d)).deriv
    simp only [map_zero, add_zero] at h
    exact h
  rw [c₁, c₂, (hv k).self_of_nhds]
  exact (congrArg (· + A (freePrefix n y) (slot n k u))
    ((smooth.isSymmSndFDerivAt (by simp)).eq d v)).trans (add_comm _ _)

end RigidBodyFlatness.M3.Necessary
