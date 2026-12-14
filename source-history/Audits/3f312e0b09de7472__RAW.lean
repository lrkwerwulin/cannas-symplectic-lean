import CannasHarness.Chapter25ActualGaugeAdNaturalPairing

set_option autoImplicit false
set_option warningAsError true
open Manifold MeasureTheory Function
open scoped ContDiff Manifold
open LinearMap (BilinForm)
open CannasHarness.Smooth.Ch25CompactAdjoint

namespace CannasRaw25GaugeAdNatural

variable {D E G H : Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Group G] [TopologicalSpace G] [CompactSpace G] [ChartedSpace D G] [LieGroup 𝓘(ℝ,D) ∞ G]
  [Group H] [TopologicalSpace H] [CompactSpace H] [ChartedSpace E H] [LieGroup 𝓘(ℝ,E) ∞ H]
local notation "IG" => 𝓘(ℝ,D)
local notation "IH" => 𝓘(ℝ,E)

omit [FiniteDimensional ℝ D] [FiniteDimensional ℝ E] in
theorem wholeHaarPushforward (f : G →* H) (hf : ContMDiff IG IH ∞ f) (hs : Surjective f) :
    letI : MeasurableSpace G := borel G
    letI : MeasurableSpace H := borel H
    Measure.map f (compactLieGaugeHaar (D := D)) = compactLieGaugeHaar (D := E) := by
  letI : MeasurableSpace G := borel G
  letI : MeasurableSpace H := borel H
  exact (compactLieGaugeHaar_preserving f hf hs).map_eq

theorem literalSeedTransport (f : G →* H) (hf : ContMDiff IG IH ∞ f)
    (hs : Surjective f) (B : BilinForm ℝ E) (x y : D) :
    let T : D →L[ℝ] E := mfderiv IG IH f (1 : G)
    compactLieGaugeAverage (G := G) (B.compl₁₂ T.toLinearMap T.toLinearMap) x y =
      compactLieGaugeAverage (G := H) B (T x) (T y) :=
  compactLieGaugeAverage_natural f hf hs B x y

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Group H] [TopologicalSpace H] [ChartedSpace E H] [LieGroup IH ∞ H] [CompactSpace H] in
theorem literalInnerGaugeSeedIndependence (g : G) (B : BilinForm ℝ D)
    (hS : ∀ x y, B x y = B y x) (hP : ∀ x : D, x ≠ 0 → 0 < B x x) :
    let T : D →L[ℝ] D := mfderiv IG IG (fun h : G ↦ g * h * g⁻¹) (1 : G)
    compactLieGaugeAverage (G := G) (B.compl₁₂ T.toLinearMap T.toLinearMap) =
      compactLieGaugeAverage (G := G) B :=
  compactLieGaugeAverage_conjugateSeed g B hS hP

#print axioms wholeHaarPushforward
#print axioms literalSeedTransport
#print axioms literalInnerGaugeSeedIndependence
end CannasRaw25GaugeAdNatural

