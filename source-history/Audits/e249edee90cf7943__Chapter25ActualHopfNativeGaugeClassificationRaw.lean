import CannasHarness.Chapter25ActualHopfNativeGaugeClassification

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace CannasHarness.Chapter25ActualHopfNativeGaugeClassificationRaw
open Function
open scoped ContDiff Manifold
open CannasHarness.Smooth.Ch11ActualS3Stereo
open CannasHarness.Chapter24WeightedSupportCircle (RadianGroup)
open CannasHarness.Chapter25ActualHopfRoundProjection
open CannasHarness.Chapter25ActualHopfNativeRoundMap
open CannasHarness.Chapter25ActualHopfNativeRadianAction
open CannasHarness.Chapter25ActualHopfNativeGaugeClassification
open CannasHarness.Chapter29LiteralBookRoundSphereNativeAtlas
attribute [local instance] bookRoundSphereChartedSpace hopfS3ChartedSpace
  actualHopfRadianGroupChartedSpace
local notation "IT" => 𝓘(ℝ,X3)
local notation "IB" => 𝓘(ℝ,ℂ)
local notation "IR" => 𝓘(ℝ,ℝ)

theorem rawOriginalGaugeUniqueSmoothPhase (F : HopfS3 → HopfS3)
    (hF : ContMDiff IT IT ∞ F) (hbase : ∀ z, actualHopfRound (F z) = actualHopfRound z)
    (heq : ∀ g z, F (rotate g z) = rotate g (F z)) :
    ∃! f : HopfS2 → RadianGroup,
      ContMDiff IB IR ∞ f ∧ (fun z => rotate (f (actualHopfRound z)) z) = F :=
  actualHopfGaugeMap_unique_phase F ⟨hF,hbase,heq⟩

theorem rawOriginalGaugeMapsProduct (f g : HopfS2 → RadianGroup) :
    (fun z : HopfS3 => rotate (f (actualHopfRound z) * g (actualHopfRound z)) z) =
      (fun z : HopfS3 => rotate (f (actualHopfRound z)) z) ∘
        (fun z : HopfS3 => rotate (g (actualHopfRound z)) z) :=
  actualHopfGaugeAct_mul f g

theorem rawOriginalGaugeActualInverse (f : HopfS2 → RadianGroup)
    (hf : ContMDiff IB IR ∞ f) (z : HopfS3) :
    (actualHopfGaugeDiffeomorph f hf).symm z = rotate ((f (actualHopfRound z))⁻¹) z := rfl

#print axioms rawOriginalGaugeActualInverse
#print axioms rawOriginalGaugeUniqueSmoothPhase
#print axioms rawOriginalGaugeMapsProduct
end CannasHarness.Chapter25ActualHopfNativeGaugeClassificationRaw
