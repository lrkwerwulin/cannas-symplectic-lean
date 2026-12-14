import CannasHarness.Chapter24ActualFirstLevelOrbitSmoothOverlap

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Topology Manifold TopologicalSpace
open scoped ContDiff Manifold

namespace CannasHarness.Smooth.Ch24ActualFirstLevelOrbitSmoothOverlapRaw

open Ch24ActualFirstLevel Ch24ActualFirstLevelSubgroup Ch24ActualFirstLevelForm
open Ch24ActualSliceComplement Ch24ActualFreeActionSlice Ch24ActualSaturatedInverseWindow
open Ch24ActualOrbitPatchCoordinates Ch24ActualFirstLevelOrbitSmoothOverlap Ch30ActualSliceLevelAtlas

variable {C D E G M : Type}
  [NormedAddCommGroup C] [NormedSpace ℝ C] [FiniteDimensional ℝ C]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Group G] [TopologicalSpace G] [CompactSpace G] [ChartedSpace D G] [LieGroup 𝓘(ℝ,D) ∞ G]
  [TopologicalSpace M] [T2Space M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  (ψ : SmoothAction D G E M) (w : SymplecticForm E M)
  (μ : M → D →L[ℝ] ℝ) (hm : IsMomentMap ψ w μ)
  (N : Subgroup G) [ChartedSpace C N] [LieGroup 𝓘(ℝ,C) ∞ N]
  (hi : ContMDiff 𝓘(ℝ,C) 𝓘(ℝ,D) ∞ (N.subtype : N → G))

local notation "A" => actualFirstWindowLevelAtlas ψ w μ hm N hi
local notation "K" => ActualStandardLevelCoordinates E (C →L[ℝ] ℝ)
local notation "IK" => 𝓘(ℝ,K)
local notation "L" => NativeFirstWindowLevel (C := C) ψ w μ hm N

/-- Literal two transitions on the whole explicit overlap sets and
the actual underlying partial homeomorphism of their smooth realization. -/
theorem literalFirstLevelOverlapTwoWays (p₁ p₂ : L) :
    letI := A
    let a : SmoothAction C N K L := actualFirstLevelSubgroupSmoothAction ψ w μ hm N hi
    let S₁ : C →L[ℝ] K := mfderiv 𝓘(ℝ,C) IK (fun n : N ↦ a.action n p₁) 1
    let S₂ : C →L[ℝ] K := mfderiv 𝓘(ℝ,C) IK (fun n : N ↦ a.action n p₂) 1
    let V₁ := actualSliceComplement S₁
    let V₂ := actualSliceComplement S₂
    letI := nativeActionSliceProductCharts C N V₁
    letI := nativeActionSliceProductCharts C N V₂
    ∀ (B₁ : Opens V₁) (R₁ : Opens L) (B₂ : Opens V₂) (R₂ : Opens L)
      (d₁ : Diffeomorph 𝓘(ℝ,C × V₁) IK (nativeSaturatedProductDomain (H := N) B₁) R₁ ∞)
      (d₂ : Diffeomorph 𝓘(ℝ,C × V₂) IK (nativeSaturatedProductDomain (H := N) B₂) R₂ ∞)
      (c₁ : NativeOrbitPatchChart a B₁ R₁ d₁.toHomeomorph)
      (c₂ : NativeOrbitPatchChart a B₂ R₂ d₂.toHomeomorph),
      (∀ n : N, a.action n '' (R₁ : Set L) = R₁) →
      (∀ n : N, a.action n '' (R₂ : Set L) = R₂) →
      ContDiffOn ℝ ∞ (fun v ↦ c₂.chart (c₁.chart.symm v))
        (c₁.chart.target ∩ c₁.chart.symm ⁻¹' c₂.chart.source) ∧
      ContDiffOn ℝ ∞ (fun v ↦ c₁.chart (c₂.chart.symm v))
        (c₂.chart.target ∩ c₂.chart.symm ⁻¹' c₁.chart.source) ∧
      ∃ d : PartialDiffeomorph 𝓘(ℝ,V₁) 𝓘(ℝ,V₂) V₁ V₂ ∞,
        d.toOpenPartialHomeomorph = c₁.chart.symm.trans c₂.chart := by
  letI := A
  letI := nativeActionSliceProductCharts C N (actualSliceComplement (actualFirstLevelGeneratorMap ψ w μ hm N hi p₁))
  letI := nativeActionSliceProductCharts C N (actualSliceComplement (actualFirstLevelGeneratorMap ψ w μ hm N hi p₂))
  dsimp only
  intro B₁ R₁ B₂ R₂ d₁ d₂ c₁ c₂ hs₁ hs₂
  exact actual_firstLevel_orbitCharts_smoothOverlap ψ w μ hm N hi p₁ p₂
    B₁ R₁ B₂ R₂ d₁ d₂ c₁ c₂ hs₁ hs₂

#print axioms literalFirstLevelOverlapTwoWays
end CannasHarness.Smooth.Ch24ActualFirstLevelOrbitSmoothOverlapRaw

