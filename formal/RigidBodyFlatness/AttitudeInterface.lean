/- The zero-order rotation-to-axis-and-spin interface used in parallel-thrust reconstruction. -/
module
public import RigidBodyFlatness.Model

@[expose] public section
noncomputable section
open Matrix
open scoped Matrix.Norms.Elementwise ContDiff

namespace RigidBodyFlatness.M2

/-- An ambiently smooth chart on the rotation manifold, with a freely varying real spin and
the physical unit thrust axis as its other coordinate. -/
structure AttitudePatch (a : V3) (R₀ : Mat3) where
  source : Set Mat3
  target : Set (V3 × ℝ)
  spin : Mat3 → ℝ
  decode : V3 × ℝ → Mat3
  source_open : IsOpen source
  target_open : IsOpen target
  reference_mem : R₀ ∈ source
  spin_smooth : ∀ R ∈ source, ContDiffAt ℝ ∞ spin R
  decode_smooth : ∀ z ∈ target, ContDiffAt ℝ ∞ decode z
  forward_into : ∀ R ∈ source, ProperRotation R → (R *ᵥ a, spin R) ∈ target
  decode_encode : ∀ R ∈ source, ProperRotation R → decode (R *ᵥ a, spin R) = R
  decode_proper : ∀ z ∈ target, z.1 ⬝ᵥ z.1 = 1 → ProperRotation (decode z)
  decode_into : ∀ z ∈ target, z.1 ⬝ᵥ z.1 = 1 → decode z ∈ source
  encode_decode : ∀ z ∈ target, z.1 ⬝ᵥ z.1 = 1 → ((decode z) *ᵥ a, spin (decode z)) = z

end RigidBodyFlatness.M2
