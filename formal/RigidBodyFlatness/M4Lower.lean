/- A genuine nonlinear obstruction to every four-derivative inverse at a planar constant attitude. -/
module
public import RigidBodyFlatness.M4LowerObstruction
public import RigidBodyFlatness.M4RankTwo

@[expose] public section
noncomputable section
namespace RigidBodyFlatness.M4

/-- A nonzero signed reference thrust and a torque-free constant attitude force the complete
inverse order above four. The argument permits arbitrary higher derivatives of scalar thrust. -/
theorem planar_constant_not_four (P : Plant) (j : MotionJet) (β : ℝ)
    (hP : Planar P β) (hj : ConstantAttitude P j) (hμ : centerThrust P j ≠ 0)
    (C : FlatChart P j) : ¬ C.CompleteOrderLE 4 := by
  intro h4
  obtain ⟨F⟩ := exists_planarFrame P hP.1 hP.2.1
  obtain ⟨u,v,huv⟩ := rank_two_body P j β hP hj hμ C h4
  exact Lower.ChartData.excludes_four C (C.forward_into j C.at_reference) F β hP h4 u v huv

end RigidBodyFlatness.M4
