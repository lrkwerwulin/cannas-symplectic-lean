import CannasHarness.Chapter25ActualHopfNativeRoundMap

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open scoped ContDiff Manifold
open CannasHarness.Chapter25ActualHopfRoundProjection
open CannasHarness.Chapter25ActualHopfNativeRoundMap
open CannasHarness.Chapter29LiteralBookRoundSphereNativeAtlas
open CannasHarness.Smooth.Ch11ActualS3Stereo

attribute [local instance] hopfS3ChartedSpace bookRoundSphereChartedSpace

theorem rawHopfActualUnitStereographicDomain :
    IsManifold 𝓘(ℝ, Fin 3 → ℝ) ∞ HopfS3 :=
  hopfS3_real_isManifold

theorem rawOriginalRoundHopfFormulaSmooth :
    ContMDiff 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, ℂ) ∞
      (actualHopfRound : HopfS3 → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
  actualHopfRound_contMDiff

#print axioms rawHopfActualUnitStereographicDomain
#print axioms rawOriginalRoundHopfFormulaSmooth
