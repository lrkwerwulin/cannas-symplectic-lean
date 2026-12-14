import CannasHarness.Chapter25ActualHopfNativeSmoothHorizontal

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Bundle
open scoped ContDiff Manifold Bundle
open CannasHarness.Chapter25ActualHopfRoundProjection
open CannasHarness.Chapter25ActualHopfNativeRoundMap
open CannasHarness.Chapter25ActualHopfNativeFibreDivision
open CannasHarness.Chapter25ActualHopfNativeVerticalKernel
open CannasHarness.Chapter25ActualHopfNativeConnectionSplit
open CannasHarness.Chapter25ActualHopfNativeSmoothHorizontal

attribute [local instance] hopfS3ChartedSpace hopfS3_real_isManifold
local notation "IT" => 𝓘(ℝ,Fin 3 → ℝ)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "TB" => TangentBundle IT HopfS3
local notation "ITB" => ModelWithCorners.tangent IT

theorem rawOriginalHopfConnectionDerivativeIsNativeSmooth :
    ContMDiff ITB IR ∞ (fun p : TB =>
      (mfderiv IT IR (fun w : HopfS3 => (actualHopfFibreScalar (p.1,w)).im) p.1 p.2 : ℝ)) ∧
    ContMDiff IT ITB ∞ (fun z : HopfS3 => (⟨z,actualHopfVerticalGenerator z⟩ : TB)) :=
  ⟨actualHopfConnectionEvaluation_contMDiff,actualHopfVerticalSection_contMDiff⟩

theorem rawOriginalHopfHorizontalTangentOperatorSmooth :
    ContMDiff ITB ITB ∞ (fun p : TB =>
      (⟨p.1,p.2 - actualHopfConnection p.1 p.2 • actualHopfVerticalGenerator p.1⟩ : TB)) :=
  actualHopfHorizontalTangentProjector_contMDiff

theorem rawOriginalHopfProjectorHasActualRankTwoHorizontalRange (z : HopfS3) :
    (actualHopfHorizontalProjection z).range = (actualHopfConnection z).ker ∧
    Module.finrank ℝ ((actualHopfConnection z).ker) = 2 ∧
    (∀ v, actualHopfHorizontalProjection z (actualHopfHorizontalProjection z v) =
      actualHopfHorizontalProjection z v) :=
  ⟨actualHopfHorizontalProjection_range z,actualHopfHorizontal_finrank z,
    actualHopfHorizontalProjection_idempotent z⟩

#print axioms rawOriginalHopfConnectionDerivativeIsNativeSmooth
#print axioms rawOriginalHopfHorizontalTangentOperatorSmooth
#print axioms rawOriginalHopfProjectorHasActualRankTwoHorizontalRange
