import CannasHarness.Chapter25ActualHopfNativeComposable

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open scoped ContDiff Manifold
open CannasHarness.Chapter24WeightedSupportCircle (RadianGroup)
open CannasHarness.Chapter25ActualHopfNativeRoundMap
open CannasHarness.Chapter25ActualHopfNativeRadianAction
open CannasHarness.Chapter25ActualHopfNativeFibreDivision
open CannasHarness.Chapter25ActualHopfNativeFibreProduct
open CannasHarness.Chapter25ActualHopfNativeFibreGroupoid
open CannasHarness.Chapter25ActualHopfNativeComposable

attribute [local instance] hopfS3ChartedSpace actualHopfRadianGroupChartedSpace actualHopfFibrePairChartedSpace
local notation "IT" => 𝓘(ℝ,Fin 3 → ℝ)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IJ" => ModelWithCorners.prod IT IR
local notation "IK" => ModelWithCorners.prod IJ IR
private abbrev RawComposable :=
  {q : ActualHopfFibrePair × ActualHopfFibrePair // q.1.val.2 = q.2.val.1}
local instance : ChartedSpace (ModelProd (ModelProd (Fin 3 → ℝ) ℝ) ℝ) RawComposable :=
  actualHopfComposableChartedSpace

theorem rawOriginalHopfLiteralComposedArrowSmooth :
    ContMDiff IK IJ ∞ (fun q : RawComposable => actualHopfArrowComp q.val.1 q.val.2 q.property) :=
  actualHopfArrowCompose_contMDiff

theorem rawOriginalHopfCompositionInActualCoordinates (a : ActualHopfFibrePair) (g : RadianGroup) :
    actualHopfFibrePairDiffeomorph.symm (actualHopfArrowCompose (actualHopfComposableDiffeomorph (a,g))) =
      (a.val.1,g * actualHopfDivision a.val) :=
  actualHopfCompose_native_formula (a,g)

theorem rawOriginalHopfComposableSmoothTests
    {EN HN N : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN]
    [TopologicalSpace HN] [TopologicalSpace N] [ChartedSpace HN N]
    (IN : ModelWithCorners ℝ EN HN) (f : N → RawComposable) :
    ContMDiff IN IK ∞ f ↔
      ContMDiff IN IJ ∞ (fun x => (f x).val.1) ∧
      ContMDiff IN IJ ∞ (fun x => (f x).val.2) :=
  actualHopfComposable_contMDiff_iff IN f

#print axioms rawOriginalHopfLiteralComposedArrowSmooth
#print axioms rawOriginalHopfCompositionInActualCoordinates
#print axioms rawOriginalHopfComposableSmoothTests
