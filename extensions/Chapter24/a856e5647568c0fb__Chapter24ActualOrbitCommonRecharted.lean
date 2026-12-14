import CannasHarness.Chapter24ActualOrbitCommonModel

/-! Postcompose actual quotient charts by genuine continuous linear
equivalences. The original open domains and quotient carrier stay put. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Topology
open scoped ContDiff Manifold

namespace CannasHarness.Smooth.Ch24ActualOrbitCommonRecharted

variable {Q V₁ V₂ F : Type}
  [TopologicalSpace Q]
  [NormedAddCommGroup V₁] [NormedSpace ℝ V₁]
  [NormedAddCommGroup V₂] [NormedSpace ℝ V₂]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Keep the same open source of the same quotient and genuinely
change coordinates by the displayed continuous linear equivalence. -/
def nativeOrbitRechart {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (c : OpenPartialHomeomorph Q V) (e : V ≃L[ℝ] F) : OpenPartialHomeomorph Q F :=
  c.transHomeomorph e.toHomeomorph

theorem nativeOrbitRechart_source {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (c : OpenPartialHomeomorph Q V) (e : V ≃L[ℝ] F) :
    (nativeOrbitRechart c e).source = c.source := rfl

variable (c₁ : OpenPartialHomeomorph Q V₁) (c₂ : OpenPartialHomeomorph Q V₂)
  (e₁ : V₁ ≃L[ℝ] F) (e₂ : V₂ ≃L[ℝ] F)

theorem nativeOrbitRechart_change_source :
    ((nativeOrbitRechart c₁ e₁).symm.trans (nativeOrbitRechart c₂ e₂)).source =
      e₁.symm ⁻¹' (c₁.symm.trans c₂).source := rfl

theorem nativeOrbitRechart_change_apply (x : F) :
    ((nativeOrbitRechart c₁ e₁).symm.trans (nativeOrbitRechart c₂ e₂)) x =
      e₂ ((c₁.symm.trans c₂) (e₁.symm x)) := rfl

/-- The new common-model overlap is exactly conjugation of the old
full overlap by the two proved Euclidean coordinate equivalences. -/
theorem nativeOrbitRechart_change_contDiffOn
    (h : ContDiffOn ℝ ∞ (c₁.symm.trans c₂) (c₁.symm.trans c₂).source) :
    ContDiffOn ℝ ∞ ((nativeOrbitRechart c₁ e₁).symm.trans (nativeOrbitRechart c₂ e₂))
      ((nativeOrbitRechart c₁ e₁).symm.trans (nativeOrbitRechart c₂ e₂)).source := by
  let D := ((nativeOrbitRechart c₁ e₁).symm.trans (nativeOrbitRechart c₂ e₂)).source
  have hMap : MapsTo e₁.symm D (c₁.symm.trans c₂).source := by
    intro x hx
    change x ∈ ((nativeOrbitRechart c₁ e₁).symm.trans (nativeOrbitRechart c₂ e₂)).source at hx
    rw [nativeOrbitRechart_change_source c₁ c₂ e₁ e₂] at hx
    exact hx
  have hInner := h.comp e₁.symm.contDiff.contDiffOn hMap
  have hOuter := e₂.contDiff.comp_contDiffOn hInner
  apply hOuter.congr
  intro x _
  exact nativeOrbitRechart_change_apply c₁ c₂ e₁ e₂ x

#print axioms nativeOrbitRechart_source
#print axioms nativeOrbitRechart_change_contDiffOn
end CannasHarness.Smooth.Ch24ActualOrbitCommonRecharted

