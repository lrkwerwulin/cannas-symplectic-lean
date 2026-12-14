import CannasHarness.Chapter24WeightedRegularEllipsoid

/-! Exact original finite complex coordinate carrier and signed
negative level, with the actual Euclidean quadratic sphere equation. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
open scoped Topology ContDiff BigOperators

namespace CannasHarness.Chapter24WeightedRegularEllipsoidRAW
open Chapter24WeightedSupportCircle Chapter24WeightedRegularEllipsoid

theorem literal_negative_weighted_ellipsoid_regular_and_sphere
    (n : ℕ) (w : Fin n → ℕ) (hw : ∀ i, 0 < w i) (ξ : ℝ) (hξ : ξ < 0) :
    let μ : (Fin n → ℂ) → ℝ := fun z ↦
      -(1/2 : ℝ) * (∑ i : Fin n, (w i : ℝ) * ‖z i‖ ^ 2)
    (∀ z : {x : Fin n → ℂ // μ x = ξ},
      Function.Surjective (fderiv ℝ μ z.val)) ∧
    ∃ e : {z : Fin n → ℂ // μ z = ξ} ≃ₜ
        {y : Fin n → ℂ // (∑ i : Fin n, ‖y i‖ ^ 2) = -2*ξ},
      ∀ z i, (e z).val i = (↑(Real.sqrt (w i : ℝ)) : ℂ) * z.val i := by
  exact ⟨fun z ↦ actual_weighted_negative_level_regular w z.val hξ z.property,
    actual_weighted_level_to_quadratic_sphere w hw ξ,actual_weighted_level_sphere_apply w hw ξ⟩

#print axioms literal_negative_weighted_ellipsoid_regular_and_sphere
end CannasHarness.Chapter24WeightedRegularEllipsoidRAW
