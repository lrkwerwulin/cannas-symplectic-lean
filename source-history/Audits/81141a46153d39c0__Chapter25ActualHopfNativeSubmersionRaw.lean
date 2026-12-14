import CannasHarness.Chapter25ActualHopfNativeSubmersion

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open scoped ContDiff Manifold
open CannasHarness.Chapter25ActualHopfRoundProjection
open CannasHarness.Chapter25ActualHopfNativeRoundMap
open CannasHarness.Chapter25ActualHopfNativeSubmersion
open CannasHarness.Chapter29LiteralBookRoundSphereNativeAtlas

attribute [local instance] hopfS3ChartedSpace bookRoundSphereChartedSpace

theorem rawActualOriginalHopfSplitDifferential (z : HopfS3) :
    ∃ R : TangentSpace 𝓘(ℝ,ℂ) (actualHopfRound z) →L[ℝ]
        TangentSpace 𝓘(ℝ,Fin 3 → ℝ) z,
      (mfderiv 𝓘(ℝ,Fin 3 → ℝ) 𝓘(ℝ,ℂ) actualHopfRound z).comp R =
        ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ,ℂ) (actualHopfRound z)) :=
  actualHopfRound_mfderiv_split z

theorem rawActualOriginalHopfOntoDifferential (z : HopfS3) :
    Function.Surjective (mfderiv 𝓘(ℝ,Fin 3 → ℝ) 𝓘(ℝ,ℂ) actualHopfRound z) :=
  actualHopfRound_mfderiv_surjective z

#print axioms rawActualOriginalHopfSplitDifferential
#print axioms rawActualOriginalHopfOntoDifferential
