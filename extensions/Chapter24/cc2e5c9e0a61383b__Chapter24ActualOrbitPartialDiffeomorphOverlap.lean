import CannasHarness.Chapter24ActualOrbitCInfinityChange

/-! The actual original open-partial coordinate change and its
inverse are smooth on the whole original overlap domains. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Topology Manifold TopologicalSpace
open scoped ContDiff Manifold

namespace CannasHarness.Smooth.Ch24ActualOrbitPartialDiffeomorphOverlap

open Ch24ActualFreeActionSlice Ch24ActualSaturatedInverseWindow
open Ch24ActualOrbitPatchCoordinates Ch24ActualOrbitCInfinityChange

variable {C K H M F₁ F₂ : Type}
  [NormedAddCommGroup C] [NormedSpace ℝ C]
  [NormedAddCommGroup K] [NormedSpace ℝ K]
  [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
  [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
  [Group H] [TopologicalSpace H] [ChartedSpace C H]
  [TopologicalSpace M] [ChartedSpace K M]
  (α : SmoothAction C H K M)
  (B₁ : Opens F₁) (R₁ : Opens M)
  (B₂ : Opens F₂) (R₂ : Opens M)

local notation "IK" => 𝓘(ℝ,K)
local notation "IF₁" => 𝓘(ℝ,F₁)
local notation "IF₂" => 𝓘(ℝ,F₂)
local notation "IP₁" => 𝓘(ℝ,C × F₁)
local notation "IP₂" => 𝓘(ℝ,C × F₂)
local notation "T₁" => nativeSaturatedProductDomain (H := H) B₁
local notation "T₂" => nativeSaturatedProductDomain (H := H) B₂

theorem native_orbitPatch_transition_both_contDiffOn :
    letI := nativeActionSliceProductCharts C H F₁
    letI := nativeActionSliceProductCharts C H F₂
    ∀ (d₁ : Diffeomorph IP₁ IK T₁ R₁ ∞) (d₂ : Diffeomorph IP₂ IK T₂ R₂ ∞)
      (c₁ : NativeOrbitPatchChart α B₁ R₁ d₁.toHomeomorph)
      (c₂ : NativeOrbitPatchChart α B₂ R₂ d₂.toHomeomorph),
      (∀ g : H, α.action g '' (R₁ : Set M) = R₁) →
      (∀ g : H, α.action g '' (R₂ : Set M) = R₂) →
      ContDiffOn ℝ ∞ (c₂.chart ∘ c₁.chart.symm) (c₁.chart.symm.trans c₂.chart).source ∧
      ContDiffOn ℝ ∞ (c₁.chart ∘ c₂.chart.symm) (c₁.chart.symm.trans c₂.chart).target := by
  letI := nativeActionSliceProductCharts C H F₁
  letI := nativeActionSliceProductCharts C H F₂
  intro d₁ d₂ c₁ c₂ hs₁ hs₂
  exact ⟨native_orbitPatch_transition_contDiffOn α B₁ R₁ B₂ R₂ d₁ d₂ c₁ c₂ hs₂,
    native_orbitPatch_transition_contDiffOn α B₂ R₂ B₁ R₁ d₂ d₁ c₂ c₁ hs₁⟩

/-- A genuine partial diffeomorphism whose underlying original
open-partial coordinate change is unchanged. The ambient quotient
itself is not equipped with a manifold structure. -/
theorem native_orbitPatch_transition_partialDiffeomorph :
    letI := nativeActionSliceProductCharts C H F₁
    letI := nativeActionSliceProductCharts C H F₂
    ∀ (d₁ : Diffeomorph IP₁ IK T₁ R₁ ∞) (d₂ : Diffeomorph IP₂ IK T₂ R₂ ∞)
      (c₁ : NativeOrbitPatchChart α B₁ R₁ d₁.toHomeomorph)
      (c₂ : NativeOrbitPatchChart α B₂ R₂ d₂.toHomeomorph),
      (∀ g : H, α.action g '' (R₁ : Set M) = R₁) →
      (∀ g : H, α.action g '' (R₂ : Set M) = R₂) →
      ∃ e : PartialDiffeomorph IF₁ IF₂ F₁ F₂ ∞,
        e.toOpenPartialHomeomorph = c₁.chart.symm.trans c₂.chart := by
  letI := nativeActionSliceProductCharts C H F₁
  letI := nativeActionSliceProductCharts C H F₂
  intro d₁ d₂ c₁ c₂ hs₁ hs₂
  let e := c₁.chart.symm.trans c₂.chart
  obtain ⟨hF,hB⟩ := native_orbitPatch_transition_both_contDiffOn α B₁ R₁ B₂ R₂ d₁ d₂ c₁ c₂ hs₁ hs₂
  let dd : PartialDiffeomorph IF₁ IF₂ F₁ F₂ ∞ :=
    { toPartialEquiv := e.toPartialEquiv
      open_source := e.open_source
      open_target := e.open_target
      contMDiffOn_toFun := hF.contMDiffOn
      contMDiffOn_invFun := hB.contMDiffOn }
  exact ⟨dd,rfl⟩

#print axioms native_orbitPatch_transition_both_contDiffOn
#print axioms native_orbitPatch_transition_partialDiffeomorph
end CannasHarness.Smooth.Ch24ActualOrbitPartialDiffeomorphOverlap

