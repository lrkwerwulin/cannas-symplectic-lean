import CannasHarness.Chapter24ActualOrbitPatchCoordinates

/-! Exact overlap domain and coordinate-change formula, with the
first chart's original unit representative in the actual level. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Topology Manifold TopologicalSpace
open scoped ContDiff Manifold

namespace CannasHarness.Smooth.Ch24ActualOrbitPatchTransition

open Ch24ActualOrbitPatchProjection Ch24ActualOrbitPatchCoordinates
open Ch24ActualSaturatedInverseWindow

variable {C K H M F₁ F₂ : Type}
  [NormedAddCommGroup C] [NormedSpace ℝ C]
  [NormedAddCommGroup K] [NormedSpace ℝ K]
  [Group H] [TopologicalSpace H] [ChartedSpace C H]
  [TopologicalSpace M] [ChartedSpace K M] [TopologicalSpace F₁] [TopologicalSpace F₂]
  (α : SmoothAction C H K M)
  (B₁ : Opens F₁) (R₁ : Opens M)
  (B₂ : Opens F₂) (R₂ : Opens M)
  (d₁ : nativeSaturatedProductDomain (H := H) B₁ ≃ₜ R₁)
  (d₂ : nativeSaturatedProductDomain (H := H) B₂ ≃ₜ R₂)
  (A₁ : NativeOrbitPatchChart α B₁ R₁ d₁)
  (A₂ : NativeOrbitPatchChart α B₂ R₂ d₂)
  (hs₂ : ∀ g : H, α.action g '' (R₂ : Set M) = R₂)

local notation "π" => nativeActionOrbitProjection α
local notation "a" => fun v : B₁ ↦ Subtype.val (d₁ (nativeOrbitUnit (H := H) B₁ v))

include hs₂ in
theorem native_orbitPatch_transition_mem (v : B₁) :
    A₁.chart.symm v.val ∈ A₂.chart.source ↔ a v ∈ (R₂ : Set M) := by
  rw [A₁.inverse_coordinate v,A₂.source_eq]
  change a v ∈ π ⁻¹' (nativeOrbitPatchOpen α R₂ : Set (NativeActionOrbitQuotient α)) ↔ a v ∈ (R₂ : Set M)
  rw [nativeOrbitPatch_preimage_eq α R₂ hs₂]

include hs₂ in
/-- The chart change is the literal second coordinate of the actual
second product inverse applied to the first chart's unit representative. -/
theorem native_orbitPatch_transition_formula (v : B₁)
    (h : A₁.chart.symm v.val ∈ A₂.chart.source) :
    ∃ hv : a v ∈ (R₂ : Set M),
      A₂.chart (A₁.chart.symm v.val) = (d₂.symm ⟨a v,hv⟩).val.2 := by
  have hv := (native_orbitPatch_transition_mem α B₁ R₁ B₂ R₂ d₁ d₂ A₁ A₂ hs₂ v).mp h
  refine ⟨hv,?_⟩
  rw [A₁.inverse_coordinate v]
  exact A₂.coordinate ⟨a v,hv⟩

#print axioms native_orbitPatch_transition_mem
#print axioms native_orbitPatch_transition_formula
end CannasHarness.Smooth.Ch24ActualOrbitPatchTransition

