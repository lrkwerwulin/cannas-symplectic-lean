import CannasHarness.Chapter28ActualRepeatedComparisonGeneratingPotential
import CannasHarness.Chapter28ActualNativeComparisonAtlas
import CannasHarness.Chapter28ActualStockAffineWholeCenterFiber
import CannasHarness.Chapter28ActualCompactMomentSaturation

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 16000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Module
open scoped ContDiff Manifold Topology
namespace CannasHarness.Chapter28ActualRepeatedStockSaturatedWindow
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch27IntegerSubtorus
open CannasHarness.Smooth.Ch27ClosedLiftLattice
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualNativeOriginalAffineSignedChart
open CannasHarness.Chapter28ActualBookComparisonFromOriginalAffineCharts
open CannasHarness.Chapter28ActualSignedChartAffineEntry
open CannasHarness.Chapter28ActualNativeMarkedTransitionTransport
open CannasHarness.Chapter28ActualNativeComparisonAtlas
open CannasHarness.Chapter28ActualNativeSaturatedComparisonAlgebra
open CannasHarness.Chapter28ActualStockAffineWholeCenterFiber
open CannasHarness.Chapter28ActualCompactMomentSaturation
open CannasHarness.Chapter28ActualRepeatedComparisonGeneratingPotential

variable {ι I J N E F M P : Type} [Fintype I] [Fintype J] [Fintype N]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [TopologicalSpace P]
  [ChartedSpace F P] [IsManifold 𝓘(ℝ,F) ∞ P] [T2Space P] [CompactSpace P]
local notation "D" => CircleProductModel N
local notation "G" => (N → Circle)
local notation "V" => (D →L[ℝ] ℝ)
local notation "Dₗ" => CircleProductModel J
local notation "L" => (J → Circle)
local notation "Y" => (J → ℝ)
local notation "W" => (I → ℂ)
local notation "X" => (L × (Y × W))
local instance ambientAtlas : ChartedSpace D G := standardCircleProductChartedSpace N
local instance ambientManifold : IsManifold 𝓘(ℝ,D) ∞ G := standardCircleProductIsManifold N
local instance freeAtlas : ChartedSpace Dₗ L := standardCircleProductChartedSpace J
local instance stockAtlas : ChartedSpace (Dₗ × (Y × W)) X := prodChartedSpace Dₗ L (Y × W) (Y × W)

/-- The centered stock chart canonically contains the actual
whole centered fiber under its true preconnectedness. Shrink
both parent comparison windows so that BOTH points of the true
repeated comparison lie in this single target chart on the
whole small actual preimage. -/
theorem exists_actualRepeatedStockSaturatedWindow
    (φ : SmoothAction D G F P) (ζ : SymplecticForm F P) (ν : P → V) (hν : IsMomentMap φ ζ ν)
    {a : G → M → M} {μ : M → V} {Ω : Form E M 2}
    (S : ActualNativeComparisonAtlas ι a φ.action μ ν Ω ζ.form) (i j : ι)
    (B : Basis (I ⊕ J) ℤ (N → ℤ)) (R : Basis (I ⊕ J) ℝ (N → ℝ))
    (hR : ∀ k, realIntegerLatticePoint (B k) = R k)
    (H : Subgroup G) (χ : H ≃* (I → Circle))
    (hMark : ∀ t : I → Circle, (χ.symm t).val =
      integerTorusHom (fun n i ↦ B (Sum.inl i) n) t)
    (A : ActualStockMixedAffineChart Y B R H (actualFullStockCharacterRepresentation I H χ.toMonoidHom)
      (ContinuousLinearEquiv.refl ℝ W) (Equiv.refl I) 1 φ ν)
    (hConn : IsPreconnected (ν ⁻¹' ({ν (A.nativeChart (1,0))} : Set V)))
    (hq : ν (A.nativeChart (1,0)) ∈ S.windows i ∩ S.windows j) :
    let δ := actualNativeMarkedTransition A.nativeChart (S.transition i j) A.nativeChart
    ((1,0):X) ∈ δ.source ∧
    ∃ O : Set V, IsOpen O ∧ ν (A.nativeChart (1,0)) ∈ O ∧ O ⊆ S.windows i ∩ S.windows j ∧
      ∀ y : P, ν y ∈ O → A.nativeChart.symm y ∈ δ.source ∧ A.nativeChart (A.nativeChart.symm y) = y := by
  let p := A.nativeChart (1,0)
  let c := ν p
  let T := S.transition i j
  let δ := actualNativeMarkedTransition A.nativeChart T A.nativeChart
  have hWhole : ν ⁻¹' ({c} : Set V) ⊆ A.nativeChart.target := by
    change ν ⁻¹' ({ν (A.nativeChart (1,0,0))} : Set V) ⊆ A.nativeChart.target
    rw [actualStockAffineChart_wholeCenterFiber φ ζ ν hν H χ _ _ _ B R hR
      (by simpa using hMark) 1 one_ne_zero (fun _ _ _ ↦ rfl) A hConn]
    rintro y ⟨l, rfl⟩
    exact A.nativeChart.map_source (A.axis l)
  obtain ⟨O,hO,hcO,hPre⟩ := exists_actualMomentSaturatedOpenNeighborhood ν hν.smooth.continuous
    A.nativeChart.target A.nativeChart.open_target c hWhole
  let U := O ∩ (S.windows i ∩ S.windows j)
  have hU : IsOpen U := hO.inter ((S.checked i).window_open.inter (S.checked j).window_open)
  have hTU (y : P) (hy : ν y ∈ U) : T y ∈ A.nativeChart.target := by
    have hm := (S.transition_checked i j).physical_moment y
      ((S.transition_checked i j).source_iff y |>.mpr hy.2)
    apply hPre
    change ν (T y) ∈ O
    change ν (T y) = ν y at hm
    exact hm.symm ▸ hy.1
  have hIff (x : X) : x ∈ δ.source ↔
      x ∈ A.nativeChart.source ∧ ν (A.nativeChart x) ∈ S.windows i ∩ S.windows j ∧
        T (A.nativeChart x) ∈ A.nativeChart.target :=
    actualRepeatedComparison_stockSource_iff a φ.action μ ν Ω ζ.form (S.windows i) (S.windows j)
      (S.arrows i) (S.arrows j) (S.checked i) (S.checked j) A.nativeChart x
  refine ⟨(hIff (1,0)).mpr ⟨A.axis 1,hq,hTU p ⟨hcO,hq⟩⟩,
    U,hU,⟨hcO,hq⟩,inter_subset_right,?_⟩
  intro y hy
  have hAy : y ∈ A.nativeChart.target := hPre hy.1
  have hE : A.nativeChart (A.nativeChart.symm y) = y := A.nativeChart.right_inv hAy
  refine ⟨(hIff (A.nativeChart.symm y)).mpr ⟨A.nativeChart.map_target hAy,?_,?_⟩,hE⟩
  · rw [hE]; exact hy.2
  · rw [hE]; exact hTU y hy

#print axioms exists_actualRepeatedStockSaturatedWindow
end CannasHarness.Chapter28ActualRepeatedStockSaturatedWindow
