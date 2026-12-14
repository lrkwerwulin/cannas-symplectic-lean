import CannasHarness.Chapter30ActualOriginalRankOneFreeRegular

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1750000
noncomputable section
open Set Function Topology Manifold
open scoped Manifold ContDiff
namespace CannasHarness.Smooth.Ch30OriginalFreeReferenceIndependent
open Ch30ActualBasicBand Ch30ActualSliceLevelAtlas
open CannasHarness.Chapter29StandardCircleProductManifold

variable {K : Type} [Fintype K] [Unique K] {M : Type} {n : ℕ}
  [TopologicalSpace M] [ChartedSpace (RealCoordinates (2*n)) M]
  [IsManifold 𝓘(ℝ,RealCoordinates (2*n)) ∞ M]
local notation "D" => CircleProductModel K
local notation "TD" => (D→L[ℝ]ℝ)
local notation "ES" => RealCoordinates (2*n)
local instance actualNativeFreeReferenceAuditCharts : ChartedSpace D (K→Circle) :=
  standardCircleProductChartedSpace K
variable {ψ : SmoothAction (CircleProductModel K) (K→Circle) (RealCoordinates (2*n)) M}
  {w : SymplecticForm (RealCoordinates (2*n)) M} {μ : M→(CircleProductModel K→L[ℝ]ℝ)}
  (hμ : IsMomentMap ψ w μ)

include hμ in
theorem literal_original_rank_one_free_is_regular (p : M) (hf : ψ.stabilizer p=⊥) :
    Surjective (mfderiv 𝓘(ℝ,ES) 𝓘(ℝ,TD) μ p : ES→L[ℝ]TD) :=
  actual_rank_one_original_free_point_moment_regular hμ p hf

include hμ in
theorem literal_book_zero_rank_from_only_free
    (hf : ∀ p : ActualNativeFixedLevel μ (0:TD),ψ.stabilizer p.val=⊥)
    (p : ActualNativeFixedLevel μ (0:TD)) :
    Surjective
      (mfderiv 𝓘(ℝ,RealCoordinates (2*n)) 𝓘(ℝ,CircleProductModel K→L[ℝ]ℝ) μ p.val :
        RealCoordinates (2*n)→L[ℝ](CircleProductModel K→L[ℝ]ℝ)) :=
  actual_rank_one_original_free_reference_moment_regular hμ (0:TD) hf p

#print axioms literal_original_rank_one_free_is_regular
#print axioms literal_book_zero_rank_from_only_free
end CannasHarness.Smooth.Ch30OriginalFreeReferenceIndependent
