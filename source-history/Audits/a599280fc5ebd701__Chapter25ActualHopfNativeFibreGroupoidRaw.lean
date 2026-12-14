import CannasHarness.Chapter25ActualHopfNativeFibreGroupoid

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open scoped ContDiff Manifold
open CannasHarness.Chapter24WeightedSupportCircle (RadianGroup)
open CannasHarness.Chapter25ActualHopfRoundProjection
open CannasHarness.Chapter25ActualHopfNativeRoundMap
open CannasHarness.Chapter25ActualHopfNativeRadianAction
open CannasHarness.Chapter25ActualHopfNativeFibreDivision
open CannasHarness.Chapter25ActualHopfNativeFibreProduct
open CannasHarness.Chapter25ActualHopfNativeFibreGroupoid

attribute [local instance] actualHopfRadianGroupChartedSpace hopfS3ChartedSpace actualHopfFibrePairChartedSpace
local notation "IT" => 𝓘(ℝ,Fin 3 → ℝ)
local notation "IJ" => ModelWithCorners.prod IT 𝓘(ℝ,ℝ)

theorem rawOriginalHopfIdentityReversalAndPhaseAreSmooth :
    ContMDiff IT IJ ∞ actualHopfArrowId ∧
    ContMDiff IJ IJ ∞ actualHopfArrowInv ∧
    ContMDiff IJ 𝓘(ℝ,ℝ) ∞ (fun a : ActualHopfFibrePair => actualHopfDivision a.val) :=
  ⟨actualHopfArrowId_contMDiff,actualHopfArrowInv_contMDiff,actualHopfArrowPhase_contMDiff⟩

theorem rawOriginalHopfDivisionMultiplies (ab : ActualHopfComposable) :
    actualHopfDivision (actualHopfArrowSource ab.val.1,actualHopfArrowTarget ab.val.2) =
      actualHopfDivision ab.val.2.val * actualHopfDivision ab.val.1.val :=
  actualHopfArrowPhase_comp ab

theorem rawOriginalHopfDivisionOnReversal (a : ActualHopfFibrePair) :
    actualHopfDivision (a.val.2,a.val.1) = (actualHopfDivision a.val)⁻¹ :=
  actualHopfArrowPhase_inv a

#print axioms rawOriginalHopfIdentityReversalAndPhaseAreSmooth
#print axioms rawOriginalHopfDivisionMultiplies
#print axioms rawOriginalHopfDivisionOnReversal
