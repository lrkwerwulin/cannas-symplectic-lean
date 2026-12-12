import CannasHarness.Chapter24ActualHW18ReducedRoundHamiltonian

set_option autoImplicit false
set_option warningAsError true
open scoped Manifold ContDiff InnerProductSpace
open CannasHarness.Smooth.Ch24HW18
namespace CannasHarness.Smooth.Ch24HW18.ReducedEnergyRaw

theorem raw_smooth_round_meridian_representative (j : ℝ) :
    ContMDiff (ModelWithCorners.prod 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ)) PhaseI ∞
      (fun p : AxialHeightDomain × ℝ => meridianCotangentPoint p.1 j p.2) ∧
    ∀ (z : AxialHeightDomain) (k : ℝ), nativeAngularMomentum (meridianCotangentPoint z j k) = j :=
  ⟨meridianCotangentPoint_smooth j,fun z k => meridianCotangentPoint_J z j k⟩

theorem raw_true_circle_orbit_conjugate_height_momentum (j : ℝ) (hj : j ≠ 0)
    (p : MomentumLevel j) : let s := normalizePendulumLevel hj p
    (actualPendulumReducedHeightMomentum hj (pendulumOrbitProjection p)).2 =
      s.val.val.snd ((meridianFibreCLE (meridianSliceHeight s)).symm (0,1)) := by
  change meridianCoheight (normalizePendulumLevel hj p) = _
  rfl

theorem raw_intrinsic_kinetic_energy_in_actual_orbit_coordinates (j : ℝ) (hj : j ≠ 0)
    (p : MomentumLevel j) :
    let c := actualPendulumReducedHeightMomentum hj (pendulumOrbitProjection p)
    ∃ v : Model, (∀ w : Model, (show ℝ from p.val.snd w) =
        ⟪sphereInclusionDerivative p.val.proj v,sphereInclusionDerivative p.val.proj w⟫_ℝ) ∧
      ‖sphereInclusionDerivative p.val.proj v‖^2/2 + axialHeight p.val.proj =
        ((1-c.1.val^2)*c.2^2+j^2/(1-c.1.val^2))/2+c.1.val := by
  exact ⟨nativeRoundMetricDual p.val,nativeRoundMetricDual_spec p.val,
    actualSphericalPendulumEnergy_descends_height_momentum hj p⟩

#print axioms raw_smooth_round_meridian_representative
#print axioms raw_true_circle_orbit_conjugate_height_momentum
#print axioms raw_intrinsic_kinetic_energy_in_actual_orbit_coordinates
end CannasHarness.Smooth.Ch24HW18.ReducedEnergyRaw
