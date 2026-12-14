import CannasHarness.Chapter25ActualHopfNativeCaps

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open scoped ContDiff Manifold
open CannasHarness.Chapter25ActualHopfRoundProjection
open CannasHarness.Chapter25ActualHopfCapTrivializations
open CannasHarness.Chapter25ActualHopfNativeRoundMap
open CannasHarness.Chapter25ActualHopfNativeCaps
open CannasHarness.Chapter29LiteralBookRoundSphereNativeAtlas

attribute [local instance] hopfS3ChartedSpace bookRoundSphereChartedSpace

theorem rawNorthOriginalSmoothSection :
    ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) ∞
      (fun b : hopfCapOpen 0 => actualCapSection 0 b) ∧
    (∀ b : hopfCapOpen 0, actualHopfRound (actualCapSection 0 b) = b.val) :=
  actualCapSection_smooth_right_inverse 0

theorem rawSouthOriginalSmoothSection :
    ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) ∞
      (fun b : hopfCapOpen 1 => actualCapSection 1 b) ∧
    (∀ b : hopfCapOpen 1, actualHopfRound (actualCapSection 1 b) = b.val) :=
  actualCapSection_smooth_right_inverse 1

#print axioms rawNorthOriginalSmoothSection
#print axioms rawSouthOriginalSmoothSection
