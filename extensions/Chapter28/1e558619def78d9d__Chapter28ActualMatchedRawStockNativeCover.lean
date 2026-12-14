import CannasHarness.Chapter28ActualMatchedRawStockPairAt
import CannasHarness.Chapter28ActualNativeComparisonAtlas

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 17500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Module
open scoped ContDiff Manifold Topology
namespace CannasHarness.Chapter28ActualMatchedRawStockNativeCover
open CannasHarness.Smooth
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualRawMarkedTubeComparison
open CannasHarness.Chapter28ActualNativeSaturatedComparisonAlgebra
open CannasHarness.Chapter28ActualNativeComparisonAtlas
open CannasHarness.Chapter28ActualMatchedRawStockPairAt
open CannasHarness.Chapter28ActualUnitStockCenterGermAtlas

variable {N E F M P : Type} [Fintype N]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] [CompactSpace M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace P] [ChartedSpace F P] [IsManifold 𝓘(ℝ,F) ∞ P] [T2Space P] [CompactSpace P]
local notation "D" => CircleProductModel N
local notation "G" => (N → Circle)
local notation "V" => (D →L[ℝ] ℝ)
local notation "T" => PartialDiffeomorph 𝓘(ℝ,E) 𝓘(ℝ,F) M P ∞
local instance ambientAtlas : ChartedSpace D G := standardCircleProductChartedSpace N
local instance ambientManifold : IsManifold 𝓘(ℝ,D) ∞ G := standardCircleProductIsManifold N

/-- Normalize and compare the two matched original raw tubes.
The same physical original moments, all of the original
symplectic tensors, and the unchanged marked action are retained
on actual full inverse images of the same ambient open window. -/
theorem ActualMatchedRawStockPairAt.exists_nativeSaturatedComparison
    (ψ : SmoothAction D G E M) (Ω : SymplecticForm E M) (μ : M → V)
    (hψ : ψ.IsSymplectic Ω) (hμ : IsMomentMap ψ Ω μ)
    (φ : SmoothAction D G F P) (ζ : SymplecticForm F P) (ν : P → V)
    (hφ : φ.IsSymplectic ζ) (hν : IsMomentMap φ ζ ν)
    {y : P} (h : ActualMatchedRawStockPairAt ψ Ω μ φ ζ ν y)
    (hConn₀ : ∀ q ∈ range μ, IsPreconnected (μ ⁻¹' ({q} : Set V)))
    (hConn₁ : ∀ q ∈ range ν, IsPreconnected (ν ⁻¹' ({q} : Set V))) :
    ∃ O : Set V, ∃ e : T, ν y ∈ O ∧
      ActualNativeSaturatedComparison ψ.action φ.action μ ν Ω.form ζ.form O e := by
  cases h with
  | ofTubes B R hR H χ hMark A₀ A₁ hSame =>
    obtain ⟨O,e,hO,hq,hS,hT,hG,hIT,hFull⟩ :=
      exists_actualRawStockMarkedSaturatedComparison B R hR H χ hMark
        ψ Ω hψ μ hμ φ ζ hφ ν hν A₀ A₁ hSame
        (hConn₀ _ (mem_range_self _)) (hConn₁ _ (mem_range_self _))
    exact ⟨O,e,hSame ▸ hq,actualNativeSaturatedComparison_ofTimeOneData ψ.action φ.action μ ν Ω.form ζ.form
      O e hO hS hT hG hIT hFull⟩

/-- The all-point paired raw input yields an actual comparison
atlas over the whole target range and exact normalized centers
on that same target. Both outputs are constructed independently
from the same matched original marks, with no local readouts or
gluing supplied. -/
theorem exists_actualNativeCover_and_targetCenters_ofMatchedRawStockPairs
    (ψ : SmoothAction D G E M) (Ω : SymplecticForm E M) (μ : M → V)
    (hψ : ψ.IsSymplectic Ω) (hμ : IsMomentMap ψ Ω μ)
    (φ : SmoothAction D G F P) (ζ : SymplecticForm F P) (ν : P → V)
    (hφ : φ.IsSymplectic ζ) (hν : IsMomentMap φ ζ ν)
    (hPair : ∀ y : P, ActualMatchedRawStockPairAt ψ Ω μ φ ζ ν y)
    (hConn₀ : ∀ q ∈ range μ, IsPreconnected (μ ⁻¹' ({q} : Set V)))
    (hConn₁ : ∀ q ∈ range ν, IsPreconnected (ν ⁻¹' ({q} : Set V))) :
    (∀ y : P, ActualNativeUnitStockCenter φ ν y) ∧
      range ν ⊆ range μ ∧
      ∃ A : ActualNativeComparisonAtlas P ψ.action φ.action μ ν Ω.form ζ.form,
        (∀ y : P, ν y ∈ A.windows y) ∧ range ν ⊆ ⋃ i, A.windows i := by
  have hL (y : P) : ∃ O : Set V, ∃ e : T, ν y ∈ O ∧
      ActualNativeSaturatedComparison ψ.action φ.action μ ν Ω.form ζ.form O e :=
    ActualMatchedRawStockPairAt.exists_nativeSaturatedComparison
      ψ Ω μ hψ hμ φ ζ ν hφ hν (hPair y) hConn₀ hConn₁
  obtain ⟨A,hA⟩ := exists_actualNativeComparisonAtlas_of_centerWitnesses ν hL
  refine ⟨fun y ↦ (hPair y).normalizedTargetCenter ψ Ω μ φ ζ ν hφ hν,?_,A,hA,?_⟩
  · rintro _ ⟨y,rfl⟩
    exact (hPair y).targetValueAttainedOnSource ψ Ω μ φ ζ ν
  · rintro _ ⟨y,rfl⟩
    exact mem_iUnion.mpr ⟨y,hA y⟩

#print axioms ActualMatchedRawStockPairAt.exists_nativeSaturatedComparison
#print axioms exists_actualNativeCover_and_targetCenters_ofMatchedRawStockPairs
end CannasHarness.Chapter28ActualMatchedRawStockNativeCover
