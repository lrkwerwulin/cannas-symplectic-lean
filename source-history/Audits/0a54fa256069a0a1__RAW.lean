import CannasHarness.Chapter22ActualRoundMomentCritical

/-! Literal statement of the attained set and endpoint for the exact
pre-existing function used to define the original unit-sphere reduction. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Metric
open CannasHarness.Smooth.Ch26HW20Hopf CannasHarness.Smooth.Ch22RoundImage
namespace RawCannasRoundImage

variable (n : ℕ)
local notation "V" => EuclideanSpace ℂ (Fin (n+1))

theorem original_normalized_image_and_fibers :
    Set.range (bookRoundMoment n) = Set.Iic (1/2 : ℝ) ∧
    ((bookRoundMoment n) ⁻¹' {(1/2 : ℝ)} : Set V) = {0} ∧
    (∀ η : ℝ, η < 1/2 → (bookRoundMoment n) ⁻¹' {η} =
      sphere (0 : V) (Real.sqrt (2*(1/2-η)))) ∧
    (∀ η : ℝ, (1/2 : ℝ) < η → (bookRoundMoment n) ⁻¹' {η} = ∅) := by
  rw [← roundMoment_normalized n]
  exact ⟨roundMoment_range n _,roundMoment_fiber_endpoint n _,
    roundMoment_fiber_below n _,roundMoment_fiber_above n _⟩

theorem original_normalized_endpoint_and_regular_values :
    {z : V | fderiv ℝ (bookRoundMoment n) z = 0} = {0} ∧
    ((bookRoundMoment n) '' {z : V | fderiv ℝ (bookRoundMoment n) z = 0}) = {1/2} ∧
    (∀ z : V, (fderiv ℝ (bookRoundMoment n) z = 0) ↔
      ∀ t : Circle, (t : ℂ) • z = z) ∧
    (∀ η : ℝ, (η ∈ range (bookRoundMoment n) ∧
      ∀ z : V, bookRoundMoment n z = η →
        Function.Surjective (fderiv ℝ (bookRoundMoment n) z)) ↔ η < 1/2) := by
  rw [← roundMoment_normalized n]
  exact ⟨Set.ext (roundMoment_critical_iff n _),roundMoment_critical_values n _,
    critical_iff_scalarCircleFixed n _,attained_regular_value_iff n _⟩

#print axioms original_normalized_image_and_fibers
#print axioms original_normalized_endpoint_and_regular_values
end RawCannasRoundImage
