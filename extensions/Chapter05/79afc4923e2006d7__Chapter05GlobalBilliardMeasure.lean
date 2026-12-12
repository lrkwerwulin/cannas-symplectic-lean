import CannasHarness.Chapter05ChartPatchBilliardMeasure
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter Topology MeasureTheory MeasureTheory.Measure
open scoped ENNReal ContDiff RealInnerProductSpace
namespace CannasHarness.Smooth.Ch05GlobalBilliardMeasure
open Ch05ChartPatchBilliardMeasure Ch05CanonicalAnnulusArea Ch05NativeArclengthCharts
open Ch05PhaseProductHomeomorph Ch05NativeQuotientAnnulus Ch05OriginalChiCircle Ch05OriginalChiAnnulus

/-- Actual finite patch gluing: a measurable set is split into its
intersection with U and its complement in U. Injectivity ensures that
its image is the corresponding DISJOINT union. No null-overlap assertion
or infinite-chart selection is used. -/
theorem image_measure_of_two_patches
    {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    (e : X ≃ₜ X) (μ : Measure X) (U V : Set X) (hU : MeasurableSet U)
    (hcover : ∀ x, x ∈ U ∨ x ∈ V)
    (h0 : ∀ s, MeasurableSet s → s ⊆ U → μ (e '' s) = μ s)
    (h1 : ∀ s, MeasurableSet s → s ⊆ V → μ (e '' s) = μ s)
    (B : Set X) (hB : MeasurableSet B) : μ (e '' B) = μ B := by
  have hsub : B \ U ⊆ V := by
    intro x hx
    exact (hcover x).resolve_left hx.2
  calc
    μ (e '' B) = μ (e '' (B ∩ U) ∪ e '' (B \ U)) := by
      rw [← image_union, inter_union_sdiff]
    _ = μ (e '' (B ∩ U)) + μ (e '' (B \ U)) :=
      measure_union (disjoint_image_of_injective e.injective disjoint_sdiff_inter.symm)
        (e.measurableEmbedding.measurableSet_image.mpr (hB.diff hU))
    _ = μ (B ∩ U) + μ (B \ U) := by
      rw [h0 (B ∩ U) (hB.inter hU) inter_subset_right, h1 (B \ U) (hB.diff hU) hsub]
    _ = μ B := measure_inter_add_sdiff B hU

/-- GENUINE global standard-area preservation of the original billiard
return. TWO input cuts and TWO output cuts give four actual chart patches;
each is measured by the proved native chart identity and actual Jacobian.
Neither a global MeasurePreserving hypothesis nor a supplied area measure
is present. -/
theorem actual_billiard_area_image
    (K : Set ℂ) (hK : IsCompact K) (hs : StrictConvex ℝ K)
    (χ : ℝ → ℂ) (hχ : ContDiff ℝ ∞ χ) (hb : range χ = frontier K)
    (hu : ∀ a, ‖deriv χ a‖ = 1) (hp : Function.Periodic χ 1)
    (hId : BookOneTurnIdentification χ) (B : Set QuotientAnnulus) (hB : MeasurableSet B) :
    annulusArea ((chiAnnulusReturnHomeomorph K hK hs χ hχ hb hu hp hId) '' B) = annulusArea B := by
  let A := chiAnnulusReturnHomeomorph K hK hs χ hχ hb hu hp hId
  let U := (arclengthChart 0).target
  let V := (arclengthChart (1 / 2)).target
  have hU : MeasurableSet U := (arclengthChart 0).open_target.measurableSet
  have hcov : ∀ z, z ∈ U ∨ z ∈ V := two_arclength_targets_cover
  have hpatch (ci : ℝ) (s : Set QuotientAnnulus) (hsm : MeasurableSet s)
      (hsi : s ⊆ (arclengthChart ci).target) : annulusArea (A '' s) = annulusArea s := by
    -- Split into the two OUTPUT charts, keeping the actual INPUT constraint.
    have hAU : MeasurableSet (A ⁻¹' U) := hU.preimage A.continuous.measurable
    have hcv : ∀ z, z ∈ A ⁻¹' U ∨ z ∈ A ⁻¹' V := fun z => hcov (A z)
    have h0 (b : Set QuotientAnnulus) (hbm : MeasurableSet b) (hbu : b ⊆ A ⁻¹' U)
        (hbi : b ⊆ (arclengthChart ci).target) : annulusArea (A '' b) = annulusArea b :=
      actual_billiard_patch_measure K hK hs χ hχ hb hu hp hId ci 0 b hbm hbi hbu
    have h1 (b : Set QuotientAnnulus) (hbm : MeasurableSet b) (hbv : b ⊆ A ⁻¹' V)
        (hbi : b ⊆ (arclengthChart ci).target) : annulusArea (A '' b) = annulusArea b :=
      actual_billiard_patch_measure K hK hs χ hχ hb hu hp hId ci (1 / 2) b hbm hbi hbv
    have hrem : s \ (A ⁻¹' U) ⊆ A ⁻¹' V := by
      intro z hz
      exact (hcv z).resolve_left hz.2
    calc
      annulusArea (A '' s) = annulusArea (A '' (s ∩ (A ⁻¹' U)) ∪ A '' (s \ (A ⁻¹' U))) := by
        rw [← image_union, inter_union_sdiff]
      _ = annulusArea (A '' (s ∩ (A ⁻¹' U))) + annulusArea (A '' (s \ (A ⁻¹' U))) :=
        measure_union (disjoint_image_of_injective A.injective disjoint_sdiff_inter.symm)
          (A.measurableEmbedding.measurableSet_image.mpr (hsm.diff hAU))
      _ = annulusArea (s ∩ (A ⁻¹' U)) + annulusArea (s \ (A ⁻¹' U)) := by
        rw [h0 _ (hsm.inter hAU) inter_subset_right (inter_subset_left.trans hsi),
          h1 _ (hsm.diff hAU) hrem (sdiff_subset.trans hsi)]
      _ = annulusArea s := measure_inter_add_sdiff s hAU
  -- Split into the two INPUT charts. Combined with the output split above,
  -- these are exactly the four true source/target chart intersections.
  exact image_measure_of_two_patches A annulusArea U V hU hcov
    (hpatch 0) (hpatch (1 / 2)) B hB

/-- Original billiards preserve the ACTUAL finite standard quotient-annulus
measure, in Mathlib's full native map-equality sense. -/
theorem actual_billiard_measurePreserving
    (K : Set ℂ) (hK : IsCompact K) (hs : StrictConvex ℝ K)
    (χ : ℝ → ℂ) (hχ : ContDiff ℝ ∞ χ) (hb : range χ = frontier K)
    (hu : ∀ a, ‖deriv χ a‖ = 1) (hp : Function.Periodic χ 1)
    (hId : BookOneTurnIdentification χ) :
    MeasurePreserving (chiAnnulusReturnHomeomorph K hK hs χ hχ hb hu hp hId) annulusArea annulusArea := by
  let A := chiAnnulusReturnHomeomorph K hK hs χ hχ hb hu hp hId
  refine ⟨A.continuous.measurable, ?_⟩
  ext B hB
  rw [Measure.map_apply A.continuous.measurable hB]
  have h := actual_billiard_area_image K hK hs χ hχ hb hu hp hId (A ⁻¹' B) (hB.preimage A.continuous.measurable)
  have heq : A '' (A ⁻¹' B) = B := image_preimage_eq B A.surjective
  rw [heq] at h
  exact h.symm

#print axioms image_measure_of_two_patches
#print axioms actual_billiard_area_image
#print axioms actual_billiard_measurePreserving
end CannasHarness.Smooth.Ch05GlobalBilliardMeasure
