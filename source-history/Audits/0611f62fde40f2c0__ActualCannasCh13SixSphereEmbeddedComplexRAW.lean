import CannasHarness.Chapter13ActualSixSphereCurveTangent

set_option autoImplicit false
set_option warningAsError true
open scoped ContDiff RealInnerProductSpace
open CannasHarness.Chapter13ActualSixSphere
namespace RawCannas13SixSphere

/-- The literal actual unit sphere's defining derivative cuts out six-dimensional fibers. -/
theorem printed_p76_actual_regular_level_rank (p : Metric.sphere (0 : E7) 1) :
    Function.Surjective (fderiv ℝ (fun q : E7 => ‖q‖^2) (p : E7)) ∧
    Module.finrank ℝ ((fderiv ℝ (fun q : E7 => ‖q‖^2) (p : E7)).toLinearMap.ker) = 6 :=
  ⟨actual_six_sphere_level_deriv_surjective p, actual_six_sphere_tangent_rank p⟩

/-- The original geometric existence ingredient on the exact collection of true sphere velocities. -/
theorem printed_p76_actual_six_sphere_embedded_J (p : Metric.sphere (0 : E7) 1) :
    ∃ J : actualS6EmbeddedTangent p →L[ℝ] actualS6EmbeddedTangent p,
      (∀ v : actualS6EmbeddedTangent p, (J v : E7) = actualCrossSeven (p : E7) (v : E7)) ∧
      (∀ v : actualS6EmbeddedTangent p, J (J v) = -v) ∧
      (∀ u v : actualS6EmbeddedTangent p, ⟪(J u : E7),(J v : E7)⟫ = ⟪(u : E7),(v : E7)⟫) :=
  ⟨actualS6EmbeddedJ p, actual_six_sphere_embedded_J_apply p, actual_six_sphere_embedded_J_sq p,
    actual_six_sphere_embedded_J_isometry p⟩

theorem printed_p76_actual_sphere_curve_iff (p : Metric.sphere (0 : E7) 1) (v : E7) :
    (fderiv ℝ (fun q : E7 => ‖q‖^2) (p : E7)) v = 0 ↔
    ∃ c : ℝ → E7, ContDiff ℝ ∞ c ∧ c 0 = (p : E7) ∧
      (∀ t : ℝ, c t ∈ Metric.sphere (0 : E7) 1) ∧ HasDerivAt c v 0 :=
  actual_six_sphere_tangent_iff_curve_velocity p v

theorem printed_p76_actual_sphere_operator_ambient_smooth :
    ContDiff ℝ ∞ (fun q : E7 × E7 => (q.1, actualCrossSeven q.1 q.2)) :=
  actual_six_sphere_embedded_extension_smooth

#print axioms printed_p76_actual_regular_level_rank
#print axioms printed_p76_actual_six_sphere_embedded_J
#print axioms printed_p76_actual_sphere_curve_iff
#print axioms printed_p76_actual_sphere_operator_ambient_smooth
end RawCannas13SixSphere
