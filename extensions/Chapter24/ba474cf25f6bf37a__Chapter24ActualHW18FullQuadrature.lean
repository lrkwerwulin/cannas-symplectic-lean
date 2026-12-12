import CannasHarness.Chapter24ActualHW18OriginalTrajectoryProjects
import CannasHarness.Chapter24ActualHW18OriginalTrajectoryAzimuth

/-! Exhaustion of the actual nonzero angular-momentum trajectories by
time quadrature: after correcting by the integrated angular speed the
actual circle factor is constant on the whole connected time domain. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Manifold ContDiff Topology
open Set Function Filter Bundle
namespace CannasHarness.Smooth.Ch24HW18

theorem actualOriginalTrajectory_azimuth_is_quadrature {j : ℝ} (hj : j ≠ 0) (η : ℝ → MomentumLevel j)
    {U : Set ℝ} (hU : IsOpen U) (hConn : OrdConnected U)
    (hη : IsActualOriginalSphericalPendulumIntegralCurveOn (fun t => (η t).val) U)
    {t₀ t : ℝ} (ht₀ : t₀ ∈ U) (ht : t ∈ U) :
    actualOriginalPendulumAzimuth hj η t =
      Circle.exp (sphericalPendulumAngularQuadrature j
        (actualReducedPendulumHeightPath hj (pendulumOrbitProjection ∘ η)) t₀ t) *
        actualOriginalPendulumAzimuth hj η t₀ := by
  let r := pendulumOrbitProjection ∘ η
  let z := actualReducedPendulumHeightPath hj r
  let θ := sphericalPendulumAngularQuadrature j z t₀
  let G (s : ℝ) : ℂ := (actualOriginalPendulumAzimuth hj η s : ℂ)
  let F (s : ℝ) : ℂ := Complex.exp (((-(θ s) : ℝ) : ℂ) * Complex.I) * G s
  have hr := actualOriginalTrajectory_projectsTo_reduced hj η hη
  have hz : ContinuousOn z U := continuousOn_of_forall_continuousAt fun s hs =>
    (actualReducedTrajectoryCoordinates_derivative hj r hr hs).1.continuousAt.fst
  have hF (s : ℝ) (hs : s ∈ U) : HasDerivAt F 0 s := by
    let a := sphericalAngularSpeed j (z s).val
    have hθ : HasDerivAt θ a s :=
      sphericalPendulumAngularQuadrature_hasDerivAt j z hU hConn hz ht₀ hs
    have hG : HasDerivAt G ((a : ℂ)*Complex.I*G s) s :=
      actualOriginalTrajectory_azimuth_derivative hj η hη hs
    let E : ℝ → ℂ := fun u => Complex.exp (((-(θ u) : ℝ) : ℂ)*Complex.I)
    have hExp : HasDerivAt E (E s*(((-(a) : ℝ) : ℂ)*Complex.I)) s :=
      (hθ.neg.ofReal_comp.mul_const Complex.I).cexp
    have hs0 : HasDerivAt F (E s*(((-(a) : ℝ) : ℂ)*Complex.I)*G s + E s*((a : ℂ)*Complex.I*G s)) s :=
      hExp.mul hG
    exact hs0.congr_deriv (by push_cast; ring)
  have hDiff : DifferentiableOn ℝ F U := fun s hs => (hF s hs).differentiableAt.differentiableWithinAt
  have hZero : EqOn (deriv F) 0 U := fun s hs => (hF s hs).deriv
  have hConst : F t = F t₀ := hU.is_const_of_deriv_eq_zero (hConn.convex : Convex ℝ U).isPreconnected hDiff hZero ht ht₀
  have hStart : F t₀ = G t₀ := by
    simp [F,θ]
  have htEq : (Complex.exp ((θ t : ℂ) * Complex.I))⁻¹ * G t = G t₀ := by
    have h := hConst.trans hStart
    change Complex.exp (((-(θ t) : ℝ) : ℂ) * Complex.I) * G t = G t₀ at h
    simpa only [Complex.ofReal_neg,neg_mul,Complex.exp_neg] using h
  apply Subtype.ext
  change G t = Complex.exp ((θ t : ℂ)*Complex.I)*G t₀
  rw [← htEq,← mul_assoc,mul_inv_cancel₀ (Complex.exp_ne_zero _),one_mul]

theorem actualOriginalTrajectory_is_time_quadrature {j : ℝ} (hj : j ≠ 0)
    (η : ℝ → MomentumLevel j) {U : Set ℝ} (hU : IsOpen U) (hConn : OrdConnected U)
    (hη : IsActualOriginalSphericalPendulumIntegralCurveOn (fun t => (η t).val) U)
    {t₀ : ℝ} (ht₀ : t₀ ∈ U) :
    IsActualReducedPendulumIntegralCurveOn hj (pendulumOrbitProjection ∘ η) U ∧
    EqOn η (actualPendulumQuadratureLevelLift hj (pendulumOrbitProjection ∘ η)
        (actualOriginalPendulumAzimuth hj η t₀) t₀) U := by
  refine ⟨actualOriginalTrajectory_projectsTo_reduced hj η hη,?_⟩
  intro t ht
  rw [actualPendulumQuadratureLevelLift_coordinates hj]
  apply (actualPendulumLevelHeightProduct hj).injective
  rw [(actualPendulumLevelHeightProduct hj).apply_symm_apply]
  exact Prod.ext (actualOriginalTrajectory_azimuth_is_quadrature hj η hU hConn hη ht₀ ht)
    (actualPendulumLevelHeightProduct_projection hj (η t)).symm

#print axioms actualOriginalTrajectory_azimuth_is_quadrature
#print axioms actualOriginalTrajectory_is_time_quadrature
end CannasHarness.Smooth.Ch24HW18
