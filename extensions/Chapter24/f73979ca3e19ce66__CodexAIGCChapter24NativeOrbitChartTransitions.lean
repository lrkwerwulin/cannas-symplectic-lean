import CannasHarness.CodexAIGCChapter24NativeCommonOrbitRefinement

/-! Literal overlap maps and their cocycle at the quotient-chart
level. The cocycle is an equality of the actual chart inverses;
no compatible transitions are supplied as extra data. -/

set_option autoImplicit false
noncomputable section
open Set Topology

namespace CannasHarness.Smooth.Ch24FiniteSlice

variable {Y Q₀ Q₁ Q₂ : Type*} [TopologicalSpace Y]
  [TopologicalSpace Q₀] [TopologicalSpace Q₁] [TopologicalSpace Q₂]
  {U₀ U₁ U₂ : Set Y}

/-- Points of the first actual model whose chart image lies in the
second chart image. -/
abbrev nativeChartOverlap (c₀ : Q₀ ≃ₜ U₀) (U : Set Y) : Set Q₀ :=
  (fun x ↦ (c₀ x).val) ⁻¹' U

theorem isOpen_nativeChartOverlap (c₀ : Q₀ ≃ₜ U₀) (hU₁ : IsOpen U₁) :
    IsOpen (nativeChartOverlap c₀ U₁) :=
  hU₁.preimage (continuous_subtype_val.comp c₀.continuous)

/-- The actual transition at a point of overlap, with no arbitrary
extension of either chart formula off its domain. -/
def nativeChartTransitionAt (c₀ : Q₀ ≃ₜ U₀) (c₁ : Q₁ ≃ₜ U₁)
    (q : Q₀) (hq : q ∈ nativeChartOverlap c₀ U₁) : Q₁ :=
  c₁.symm ⟨(c₀ q).val,hq⟩

theorem nativeChartTransitionAt_project (c₀ : Q₀ ≃ₜ U₀) (c₁ : Q₁ ≃ₜ U₁)
    (q : Q₀) (hq : q ∈ nativeChartOverlap c₀ U₁) :
    (c₁ (nativeChartTransitionAt c₀ c₁ q hq)).val = (c₀ q).val :=
  congrArg Subtype.val (c₁.apply_symm_apply ⟨(c₀ q).val,hq⟩)

theorem nativeChartTransitionAt_mem_reverse (c₀ : Q₀ ≃ₜ U₀) (c₁ : Q₁ ≃ₜ U₁)
    (q : Q₀) (hq : q ∈ nativeChartOverlap c₀ U₁) :
    nativeChartTransitionAt c₀ c₁ q hq ∈ nativeChartOverlap c₁ U₀ := by
  change (c₁ (nativeChartTransitionAt c₀ c₁ q hq)).val ∈ U₀
  rw [nativeChartTransitionAt_project]
  exact (c₀ q).property

theorem nativeChartTransitionAt_inverse (c₀ : Q₀ ≃ₜ U₀) (c₁ : Q₁ ≃ₜ U₁)
    (q : Q₀) (hq : q ∈ nativeChartOverlap c₀ U₁) :
    nativeChartTransitionAt c₁ c₀ (nativeChartTransitionAt c₀ c₁ q hq)
      (nativeChartTransitionAt_mem_reverse c₀ c₁ q hq) = q := by
  apply c₀.injective
  apply Subtype.ext
  rw [nativeChartTransitionAt_project,nativeChartTransitionAt_project]

/-- The actual overlap is a homeomorphism of its two model subspaces.
When the image sets are open, both subspaces are open by
`isOpen_nativeChartOverlap`. -/
def nativeChartOverlapHomeomorph (c₀ : Q₀ ≃ₜ U₀) (c₁ : Q₁ ≃ₜ U₁) :
    nativeChartOverlap c₀ U₁ ≃ₜ nativeChartOverlap c₁ U₀ := by
  let f := fun q : nativeChartOverlap c₀ U₁ ↦
    (⟨nativeChartTransitionAt c₀ c₁ q.val q.property,
      nativeChartTransitionAt_mem_reverse c₀ c₁ q.val q.property⟩ : nativeChartOverlap c₁ U₀)
  let b := fun q : nativeChartOverlap c₁ U₀ ↦
    (⟨nativeChartTransitionAt c₁ c₀ q.val q.property,
      nativeChartTransitionAt_mem_reverse c₁ c₀ q.val q.property⟩ : nativeChartOverlap c₀ U₁)
  have hf₀ : Continuous (fun q : nativeChartOverlap c₀ U₁ ↦ (c₀ q.val).val) :=
    continuous_subtype_val.comp (c₀.continuous.comp continuous_subtype_val)
  have hb₀ : Continuous (fun q : nativeChartOverlap c₁ U₀ ↦ (c₁ q.val).val) :=
    continuous_subtype_val.comp (c₁.continuous.comp continuous_subtype_val)
  refine ⟨⟨f,b,?_,?_⟩,?_,?_⟩
  · intro q
    exact Subtype.ext (nativeChartTransitionAt_inverse c₀ c₁ q.val q.property)
  · intro q
    exact Subtype.ext (nativeChartTransitionAt_inverse c₁ c₀ q.val q.property)
  · exact (c₁.symm.continuous.comp (hf₀.subtype_mk _)).subtype_mk _
  · exact (c₀.symm.continuous.comp (hb₀.subtype_mk _)).subtype_mk _

theorem nativeChartOverlapHomeomorph_apply_val (c₀ : Q₀ ≃ₜ U₀) (c₁ : Q₁ ≃ₜ U₁)
    (q : nativeChartOverlap c₀ U₁) :
    (nativeChartOverlapHomeomorph c₀ c₁ q).val =
      nativeChartTransitionAt c₀ c₁ q.val q.property := rfl

theorem nativeChartTransitionAt_id (c₀ : Q₀ ≃ₜ U₀) (q : Q₀) :
    nativeChartTransitionAt c₀ c₀ q (c₀ q).property = q := by
  apply c₀.injective
  apply Subtype.ext
  exact nativeChartTransitionAt_project c₀ c₀ q (c₀ q).property

/-- Exact transition cocycle on the actual triple overlap. The
intermediate point is still in the third chart, and the composite
equals the direct map as an equality in the third model quotient. -/
theorem nativeChartTransitionAt_cocycle
    (c₀ : Q₀ ≃ₜ U₀) (c₁ : Q₁ ≃ₜ U₁) (c₂ : Q₂ ≃ₜ U₂)
    (q : Q₀) (h₁ : q ∈ nativeChartOverlap c₀ U₁) (h₂ : q ∈ nativeChartOverlap c₀ U₂) :
    ∃ h₁₂ : nativeChartTransitionAt c₀ c₁ q h₁ ∈ nativeChartOverlap c₁ U₂,
      nativeChartTransitionAt c₁ c₂ (nativeChartTransitionAt c₀ c₁ q h₁) h₁₂ =
        nativeChartTransitionAt c₀ c₂ q h₂ := by
  have h : nativeChartTransitionAt c₀ c₁ q h₁ ∈ nativeChartOverlap c₁ U₂ := by
    change (c₁ (nativeChartTransitionAt c₀ c₁ q h₁)).val ∈ U₂
    rw [nativeChartTransitionAt_project]
    exact h₂
  refine ⟨h,?_⟩
  apply c₂.injective
  apply Subtype.ext
  rw [nativeChartTransitionAt_project,nativeChartTransitionAt_project,nativeChartTransitionAt_project]

end CannasHarness.Smooth.Ch24FiniteSlice
