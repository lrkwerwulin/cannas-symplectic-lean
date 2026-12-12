import CannasHarness.Chapter24ActualHW18QuadratureLift

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Manifold ContDiff
open Set
open CannasHarness.Smooth CannasHarness.Smooth.Ch24HW18
namespace CannasHarness.Smooth.Ch24HW18.OriginalQuadratureForward

local instance actualQuadratureAuditFinrank : Fact (Module.finrank ℝ Ambient = 2 + 1) := ⟨by simp⟩

theorem raw_original_quadrature_lift_at_any_actual_initial_point {j : ℝ} (hj : j ≠ 0)
    {U : Set ℝ} (hU : IsOpen U) (hConn : OrdConnected U)
    (r : ℝ → ActualPendulumOrbit j) (hr : IsActualReducedPendulumIntegralCurveOn hj r U)
    (t₀ : ℝ) (ht₀ : t₀ ∈ U) (p₀ : MomentumLevel j)
    (h₀ : pendulumOrbitProjection p₀ = r t₀) :
    let g₀ := (actualPendulumLevelHeightProduct hj p₀).1
    let f := actualPendulumQuadratureLevelLift hj r g₀ t₀
    f t₀ = p₀ ∧ IsActualOriginalSphericalPendulumIntegralCurveOn (fun t => (f t).val) U ∧
      (∀ t, pendulumOrbitProjection (f t) = r t) ∧
      ∀ t ∈ U, HasDerivAt
        (sphericalPendulumAngularQuadrature j (actualReducedPendulumHeightPath hj r) t₀)
        (j/(1-((actualReducedPendulumHeightPath hj r) t).val^2)) t := by
  let g₀ := (actualPendulumLevelHeightProduct hj p₀).1
  refine ⟨actualPendulumQuadratureLevelLift_initial hj r t₀ p₀ h₀,
    actualPendulumQuadratureLift_is_original hj r hU hConn hr g₀ ht₀,
    actualPendulumQuadratureLevelLift_projects hj r g₀ t₀,?_⟩
  intro t ht
  have hZ : ContinuousOn (actualReducedPendulumHeightPath hj r) U :=
    continuousOn_of_forall_continuousAt fun s hs =>
      (actualReducedTrajectoryCoordinates_derivative hj r hr hs).1.continuousAt.fst
  exact sphericalPendulumAngularQuadrature_hasDerivAt j _ hU hConn hZ ht₀ ht

theorem raw_no_height_velocity_division {j : ℝ} (hj : j ≠ 0) (z : AxialHeightDomain) :
    (1-z.val^2)>0 ∧ j/(1-z.val^2) ≠ 0 :=
  ⟨axialRadicand_positive z,sphericalAngularSpeed_ne_zero hj z⟩

#print axioms raw_original_quadrature_lift_at_any_actual_initial_point
#print axioms raw_no_height_velocity_division
end CannasHarness.Smooth.Ch24HW18.OriginalQuadratureForward
