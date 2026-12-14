import CannasHarness.Chapter30ActualNativeOddChartOrientation
import CannasHarness.Chapter30ActualRankOneOriginalReferenceTopFrame
import CannasHarness.Chapter30ActualFreeOriginalQuotientForm
import CannasHarness.Chapter30ActualNativeOrientedTopRatio

/-! The alternating top section on the SAME true original rank-one
reference level, for a prescribed normalized connection. Interpret the
literal affine normalized power in Cannas §30.3 p203:b006 before integration. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6400000
set_option synthInstance.maxHeartbeats 90000
noncomputable section
open Set Function Topology Manifold
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30ActualFreeOriginalReduction
open Ch30ActualRankOneRechart Ch30BookCircle Ch30NativeChern
open Ch30ActualSliceLevelAtlas Ch30ActualCrossWindow Ch30ActualReferenceTopFrame
open Ch30ActualTopWedge Ch30NativeVolume Ch30ActualPrincipalOdd
open CannasHarness.Chapter29StandardCircleProductManifold

variable {I : Type} [Fintype I] [Unique I] {M : Type*} {n : ℕ}
  [TopologicalSpace M] [ChartedSpace (RealCoordinates (2*n)) M]
  [IsManifold 𝓘(ℝ,RealCoordinates (2*n)) ∞ M] [T2Space M]
local notation "D" => CircleProductModel I
local notation "G" => (I→Circle)
local notation "TD" => (D→L[ℝ]ℝ)
local notation "ES" => RealCoordinates (2*n)
local notation "EL" => ActualStandardLevelCoordinates ES TD
local notation "N" => actualFreeReducedHalfDimension I n
local notation "EF" => RealCoordinates (2*N)
local notation "IL" => 𝓘(ℝ,EL)
local notation "IR" => 𝓘(ℝ,ℝ)
local instance originalReferenceOddTensorProduct : ChartedSpace D G := standardCircleProductChartedSpace I
variable {ψ : SmoothAction (CircleProductModel I) (I→Circle) (RealCoordinates (2*n)) M}
  {w : SymplecticForm (RealCoordinates (2*n)) M} {μ : M→(CircleProductModel I→L[ℝ]ℝ)}
  (hμ : IsMomentMap ψ w μ) (c : CircleProductModel I→L[ℝ]ℝ)
local notation "L" => ActualNativeFixedLevel μ c
local notation "Q" => ActualOriginalLiteralMomentOrbitSpace μ hμ c
local notation "p" => actualOriginalLiteralFixedLevelOrbitClass μ hμ c
variable (hR : ∀ z : ActualNativeFixedLevel μ c,
  Surjective (mfderiv 𝓘(ℝ,RealCoordinates (2*n)) 𝓘(ℝ,CircleProductModel I→L[ℝ]ℝ) μ z.val :
    RealCoordinates (2*n)→L[ℝ](CircleProductModel I→L[ℝ]ℝ)))
  (hω : ψ.IsSymplectic w) (hFree : ∀ z : ActualNativeFixedLevel μ c,ψ.stabilizer z.val=⊥)
local notation "Act" => actualRankOneOriginalReferenceStockAction hμ c hR
local notation "Atlas" => actualRankOneOriginalReferenceStockAtlas hμ c hR hω hFree
local notation "W₀" => actualFreeOriginalReducedSymplectic hμ c hω hR hFree

include hμ hR hω hFree in
theorem actual_rank_one_reference_top_dimension (z : L) :
    Module.finrank ℝ EL=2*N+1 := by
  rw [actual_rank_one_reference_level_finrank hμ c hR hω hFree (p z),
    finrank_euclideanSpace_fin,Nat.add_comm]

theorem actual_rank_one_prescribed_reference_top_smooth_ne_zero :
    letI := actualOriginalRegularLevelChartedSpace hμ c hR
    letI := actual_original_regular_level_isManifold hμ c hR
    letI := actualFreeOriginalQuotientChartedSpace hμ c hω hR hFree
    letI := actual_free_original_quotient_isManifold hμ c hω hR hFree
    ∀ (α : Form EL L 1) (W : SymplecticForm EF Q), α.IsSmooth →
      BookNativePeriodOneAlphaNormalized Act α →
      let Ω := actualNativePrincipalOddTop p α (actualOriginalSmoothSymplecticVolume W)
      Ω.IsSmooth ∧ ∀ z,Ω z ≠ 0 := by
  letI := actualOriginalRegularLevelChartedSpace hμ c hR
  letI := actual_original_regular_level_isManifold hμ c hR
  letI := actualFreeOriginalQuotientChartedSpace hμ c hω hR hFree
  letI := actual_free_original_quotient_isManifold hμ c hω hR hFree
  intro α W hα hN
  exact ⟨actual_native_principal_odd_top_smooth (Atlas).projectionSmooth α hα _
      (actual_original_symplectic_volume_smooth W),
    actual_native_principal_odd_top_nonzero Atlas
      (actual_rank_one_original_reference_stock_projection_invariant hμ c hR) α hN _
      (actual_original_symplectic_volume_ne_zero W)⟩

theorem actual_rank_one_prescribed_affine_odd_top_ratio :
    letI := actualOriginalRegularLevelChartedSpace hμ c hR
    letI := actual_original_regular_level_isManifold hμ c hR
    letI := actualFreeOriginalQuotientChartedSpace hμ c hω hR hFree
    letI := actual_free_original_quotient_isManifold hμ c hω hR hFree
    ∀ (α : Form EL L 1) (β : Form EF Q 2) (t : ℝ)
      (hB : ((W₀).form-t • β).IsSymplectic),
      BookNativePeriodOneAlphaNormalized Act α →
      let B : SymplecticForm EF Q := ⟨(W₀).form-t • β,hB⟩
      let R := actualNativePrincipalOddTop p α (actualOriginalSmoothSymplecticVolume W₀)
      let T := actualNativePrincipalOddTop p α (actualOriginalSmoothSymplecticVolume B)
      ∀ z : L,
        T z = actualOrientedTopRatio W₀ (actualOriginalSmoothSymplecticVolume B) (p z) • R z ∧
        actualNativeOrientedTopRatio (actual_rank_one_reference_top_dimension hμ c hR hω hFree) R T z =
          actualOrientedTopRatio W₀ (actualOriginalSmoothSymplecticVolume B) (p z) := by
  letI := actualOriginalRegularLevelChartedSpace hμ c hR
  letI := actual_original_regular_level_isManifold hμ c hR
  letI := actualFreeOriginalQuotientChartedSpace hμ c hω hR hFree
  letI := actual_free_original_quotient_isManifold hμ c hω hR hFree
  intro α β t hB hN
  dsimp only
  let B : SymplecticForm EF Q := ⟨(W₀).form-t • β,hB⟩
  let T₀ := actualOriginalSmoothSymplecticVolume W₀
  let T₁ := actualOriginalSmoothSymplecticVolume B
  let r := actualOrientedTopRatio W₀ T₁
  intro z
  have he := actual_native_principal_odd_top_same_scalar (π:=p) α T₀ T₁ r
    (actual_oriented_top_ratio_times_reference W₀ T₁) z
  exact ⟨he,actual_native_top_ratio_eq_of_tensor _ _ _
    (actual_native_principal_odd_top_nonzero Atlas
      (actual_rank_one_original_reference_stock_projection_invariant hμ c hR) α hN T₀
      (actual_original_symplectic_volume_ne_zero W₀)) z (r (p z)) he⟩

#print axioms actual_rank_one_reference_top_dimension
#print axioms actual_rank_one_prescribed_reference_top_smooth_ne_zero
#print axioms actual_rank_one_prescribed_affine_odd_top_ratio
end CannasHarness.Smooth.Ch30ActualFreeOriginalReduction
