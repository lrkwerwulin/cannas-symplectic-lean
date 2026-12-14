import CannasHarness.Chapter25ActualCompactLieGaugePairing

set_option autoImplicit false
set_option warningAsError true
open Manifold MeasureTheory
open scoped ContDiff Manifold
open CannasHarness.Smooth.Ch25CompactAdjoint
open CannasHarness.Chapter28ActualStockHaarSliceMetric

namespace CannasRaw25CompactAd

variable {D G : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [Group G] [TopologicalSpace G] [ChartedSpace D G] [LieGroup 𝓘(ℝ,D) ∞ G] [CompactSpace G]
local notation "J" => 𝓘(ℝ,D)
local notation "Δ" => fun g : G ↦ mfderiv J J (fun h : G ↦ g * h * g⁻¹) (1 : G)

theorem normalizedActualAverage (x y : D) :
    letI : MeasurableSpace G := borel G
    let P := compactLieGaugeHaar (D := D) (G := G)
    let B := actualSliceBasisDot (Module.finBasis ℝ D)
    P Set.univ = 1 ∧ compactLieGaugePairing (D := D) (G := G) x y =
      ∫ g : G, B (Δ (g⁻¹) x) (Δ (g⁻¹) y) ∂P :=
  ⟨compactLieGaugeHaar_univ (D := D) (G := G), compactLieGaugeAverage_apply _ x y⟩

theorem actualAdInvariantPositive :
    ∃ κ : D →L[ℝ] D →L[ℝ] ℝ,
      (∀ x y, κ x y = κ y x) ∧ (∀ x, x ≠ 0 → 0 < κ x x) ∧
        ∀ (g : G) (x y : D), κ (Δ g x) (Δ g y) = κ x y :=
  ⟨compactLieGaugePairing (G := G), compactLieGaugePairing_properties (G := G)⟩

theorem literalLocalGaugeCoefficient (g : G) (a₀ a₁ b₀ b₁ : D) :
    let κ := compactLieGaugePairing (D := D) (G := G)
    κ (Δ g a₀) (Δ g b₁) - κ (Δ g a₁) (Δ g b₀) = κ a₀ b₁ - κ a₁ b₀ :=
  compactLieGaugePairing_frameWedge g a₀ a₁ b₀ b₁

#print axioms normalizedActualAverage
#print axioms actualAdInvariantPositive
#print axioms literalLocalGaugeCoefficient
end CannasRaw25CompactAd

