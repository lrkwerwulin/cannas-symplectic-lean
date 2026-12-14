import CannasHarness.Chapter25ActualHopfNativeArrowSubmersion

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Function
open scoped ContDiff Manifold
open CannasHarness.Chapter24WeightedSupportCircle (RadianGroup)
open CannasHarness.Chapter25ActualHopfRoundProjection
open CannasHarness.Chapter25ActualHopfNativeRoundMap
open CannasHarness.Chapter25ActualHopfNativeRadianAction
open CannasHarness.Chapter25ActualHopfNativeFibreProduct
open CannasHarness.Chapter25ActualHopfNativeFibreGroupoid
open CannasHarness.Chapter25ActualHopfNativeArrowSubmersion

attribute [local instance] hopfS3ChartedSpace actualHopfRadianGroupChartedSpace actualHopfFibrePairChartedSpace
local notation "IT" => 𝓘(ℝ,Fin 3 → ℝ)
local notation "IJ" => ModelWithCorners.prod IT 𝓘(ℝ,ℝ)

theorem rawOriginalHopfArrowBothGlobalFirstProjections :
    (actualHopfArrowSource ∘ actualHopfFibrePairDiffeomorph = Prod.fst) ∧
    (actualHopfArrowTarget ∘ actualHopfArrowTargetProductDiffeomorph = Prod.fst) :=
  ⟨actualHopfArrowSource_product_fst,actualHopfArrowTarget_product_fst⟩

theorem rawOriginalHopfArrowBothLiteralTangentSplittings (a : ActualHopfFibrePair) :
    (((mfderiv IJ IT (fun x : ActualHopfFibrePair => x.val.1) a).comp
      (mfderiv IT IJ (actualHopfArrowSourceSection a) a.val.1)) =
        ContinuousLinearMap.id ℝ (TangentSpace IT a.val.1)) ∧
    (((mfderiv IJ IT (fun x : ActualHopfFibrePair => x.val.2) a).comp
      (mfderiv IT IJ (actualHopfArrowTargetSection a) a.val.2)) =
        ContinuousLinearMap.id ℝ (TangentSpace IT a.val.2)) :=
  ⟨actualHopfArrowSource_mfderiv_split a,actualHopfArrowTarget_mfderiv_split a⟩

theorem rawOriginalHopfArrowBothTangentMapsOnto (a : ActualHopfFibrePair) :
    Surjective (mfderiv IJ IT (fun x : ActualHopfFibrePair => x.val.1) a) ∧
    Surjective (mfderiv IJ IT (fun x : ActualHopfFibrePair => x.val.2) a) :=
  ⟨actualHopfArrowSource_mfderiv_surjective a,actualHopfArrowTarget_mfderiv_surjective a⟩

#print axioms rawOriginalHopfArrowBothGlobalFirstProjections
#print axioms rawOriginalHopfArrowBothLiteralTangentSplittings
#print axioms rawOriginalHopfArrowBothTangentMapsOnto
