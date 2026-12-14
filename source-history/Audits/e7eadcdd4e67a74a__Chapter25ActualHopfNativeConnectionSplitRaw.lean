import CannasHarness.Chapter25ActualHopfNativeConnectionSplit

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open scoped ContDiff Manifold
open CannasHarness.Chapter24WeightedSupportCircle (RadianGroup)
open CannasHarness.Chapter25ActualHopfRoundProjection
open CannasHarness.Chapter25ActualHopfNativeRoundMap
open CannasHarness.Chapter25ActualHopfNativeRadianAction
open CannasHarness.Chapter25ActualHopfNativeFibreDivision
open CannasHarness.Chapter25ActualHopfNativeVerticalKernel
open CannasHarness.Chapter25ActualHopfNativeConnectionSplit
open CannasHarness.Chapter29LiteralBookRoundSphereNativeAtlas

attribute [local instance] hopfS3ChartedSpace bookRoundSphereChartedSpace actualHopfRadianGroupChartedSpace
local notation "IT" => 𝓘(ℝ,Fin 3 → ℝ)
local notation "IB" => 𝓘(ℝ,ℂ)
local notation "IR" => 𝓘(ℝ,ℝ)

theorem rawActualHopfConnectionEvaluatesOneOnOriginalGenerator (z : HopfS3) :
    mfderiv IT IR (fun w : HopfS3 => (actualHopfFibreScalar (z,w)).im) z
      (actualHopfVerticalGenerator z) = (1 : ℝ) :=
  actualHopfConnection_generator_one z

theorem rawActualHopfInvariantComplementToLiteralVertical (g : RadianGroup) (z : HopfS3)
    (v : TangentSpace IT z) :
    IsCompl (mfderiv IT IB actualHopfRound z).ker (actualHopfConnection z).ker ∧
    (actualHopfConnection (rotate g z) (mfderiv IT IT (rotate g) z v) =
      actualHopfConnection z v) :=
  ⟨actualHopfHorizontal_isCompl_vertical z,actualHopfConnection_fixed_phase_invariant g z v⟩

theorem rawActualHopfHorizontalSplittingFormula (z : HopfS3) (v : TangentSpace IT z) :
    (v - actualHopfConnection z v • actualHopfVerticalGenerator z) ∈
      (actualHopfConnection z).ker ∧
    actualHopfConnection z v • actualHopfVerticalGenerator z ∈
      (mfderiv IT IB actualHopfRound z).ker := by
  constructor
  · rw [← actualHopfHorizontalProjection_apply]
    exact actualHopfHorizontalProjection_mem z v
  · have h := actualHopfHorizontalProjection_vertical_remainder z v
    rw [actualHopfHorizontalProjection_apply,sub_sub_cancel] at h
    exact h

#print axioms rawActualHopfConnectionEvaluatesOneOnOriginalGenerator
#print axioms rawActualHopfInvariantComplementToLiteralVertical
#print axioms rawActualHopfHorizontalSplittingFormula
