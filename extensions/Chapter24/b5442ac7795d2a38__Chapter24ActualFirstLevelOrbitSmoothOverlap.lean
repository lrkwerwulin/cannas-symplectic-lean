import CannasHarness.Chapter24ActualOrbitPartialDiffeomorphOverlap

/-! Cannas §24.3 b010: actual restricted first-window orbit-chart
changes are C-infinity before any global quotient atlas is installed. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Topology Manifold TopologicalSpace
open scoped ContDiff Manifold

namespace CannasHarness.Smooth.Ch24ActualFirstLevelOrbitSmoothOverlap

open Ch24ActualFirstLevel Ch24ActualFirstLevelSubgroup Ch24ActualFirstLevelForm
open Ch24ActualSliceComplement Ch24ActualFreeActionSlice Ch24ActualSaturatedInverseWindow
open Ch24ActualOrbitPatchCoordinates Ch24ActualOrbitPartialDiffeomorphOverlap Ch30ActualSliceLevelAtlas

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
local notation "aN" => actualFirstLevelSubgroupSmoothAction ψ w μ hm N hi
local notation "S" => actualFirstLevelGeneratorMap ψ w μ hm N hi

/-- True full overlap changes between two genuine first-level
quotient charts, using their different actual complement models.
No global charted-space assumption or construction on the quotient. -/
theorem actual_firstLevel_orbitCharts_smoothOverlap (p₁ p₂ : L) :
    letI := A
    let V₁ := actualSliceComplement (S p₁)
    let V₂ := actualSliceComplement (S p₂)
    letI := nativeActionSliceProductCharts C N V₁
    letI := nativeActionSliceProductCharts C N V₂
    ∀ (B₁ : Opens V₁) (R₁ : Opens L) (B₂ : Opens V₂) (R₂ : Opens L)
      (d₁ : Diffeomorph 𝓘(ℝ,C × V₁) IK (nativeSaturatedProductDomain (H := N) B₁) R₁ ∞)
      (d₂ : Diffeomorph 𝓘(ℝ,C × V₂) IK (nativeSaturatedProductDomain (H := N) B₂) R₂ ∞)
      (c₁ : NativeOrbitPatchChart aN B₁ R₁ d₁.toHomeomorph)
      (c₂ : NativeOrbitPatchChart aN B₂ R₂ d₂.toHomeomorph),
      (∀ n : N, (aN).action n '' (R₁ : Set L) = R₁) →
      (∀ n : N, (aN).action n '' (R₂ : Set L) = R₂) →
      ContDiffOn ℝ ∞ (c₂.chart ∘ c₁.chart.symm) (c₁.chart.symm.trans c₂.chart).source ∧
      ContDiffOn ℝ ∞ (c₁.chart ∘ c₂.chart.symm) (c₁.chart.symm.trans c₂.chart).target ∧
      ∃ e : PartialDiffeomorph 𝓘(ℝ,V₁) 𝓘(ℝ,V₂) V₁ V₂ ∞,
        e.toOpenPartialHomeomorph = c₁.chart.symm.trans c₂.chart := by
  letI := A
  letI := nativeActionSliceProductCharts C N (actualSliceComplement (S p₁))
  letI := nativeActionSliceProductCharts C N (actualSliceComplement (S p₂))
  dsimp only
  intro B₁ R₁ B₂ R₂ d₁ d₂ c₁ c₂ hs₁ hs₂
  obtain ⟨hF,hB⟩ :=
    native_orbitPatch_transition_both_contDiffOn aN B₁ R₁ B₂ R₂ d₁ d₂ c₁ c₂ hs₁ hs₂
  exact ⟨hF,hB,native_orbitPatch_transition_partialDiffeomorph aN B₁ R₁ B₂ R₂ d₁ d₂ c₁ c₂ hs₁ hs₂⟩

#print axioms actual_firstLevel_orbitCharts_smoothOverlap
end CannasHarness.Smooth.Ch24ActualFirstLevelOrbitSmoothOverlap

