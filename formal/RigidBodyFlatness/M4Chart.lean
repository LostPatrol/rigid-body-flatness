/- The complete fifth-order local chart for both regular implicit planar reconstructions. -/
module
public import RigidBodyFlatness.M4ChartTarget

@[expose] public section
noncomputable section
namespace RigidBodyFlatness.M4
open Matrix Filter M3
open scoped Topology Matrix.Norms.Elementwise

/-- The physical signed planar design and the two motion-specific tests suffice for a
genuine two-sided chart with all four original rotor inputs reconstructed through order five. -/
theorem regular_planar_chart (P : Plant) (j : MotionJet) (β : ℝ) (F : PlanarFrame P)
    (hMc : P.mass⁻¹ • (P.coupling * P.inertia) = β • hat P.axis)
    (hF : Chart.physicalForce F β j.val ≠ 0)
    (hG : angularJac F β (centerThrust P j) (F.Eᵀ *ᵥ j.val.state.2.2) ≠ 0) :
    ∃ C : FlatChart P j, C.CompleteOrderLE 5 := by
  let K : Chart.Reference P j β := ⟨F,hMc,hF,hG⟩
  have phys : ∀ᶠ x in 𝓝 K.Y, ProperRotation (K.X.val x).1.2.1 := K.free_pose.mono fun _ h => h.1
  exact flatOrderLE_of_signals K.O K.X K.source_recovery phys K.dynamics K.output_recovery K.inverse_order.le

end RigidBodyFlatness.M4
