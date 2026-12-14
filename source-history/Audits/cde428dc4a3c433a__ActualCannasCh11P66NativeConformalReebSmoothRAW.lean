import CannasHarness.Chapter11ActualS3NativeConformalReebSmoothField

/-! Independent literal checks in the real pivot charts and actual
Mathlib tangent bundle. The vector functions are the old canonical
dependent choices, not newly selected smooth witnesses. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 7100000

noncomputable section
namespace ActualCannasCh11P66ConformalReebSmoothAudit
open CannasHarness.Smooth
open Ch11ActualS3Stereo Ch11ActualS3PrimitiveCoordinates Ch11ActualS3NativeTangent
open Set
open scoped Topology ContDiff Manifold
local notation "I₃" => 𝓘(ℝ, X)
local notation "I₁" => 𝓘(ℝ, ℝ)

local instance ch11ReebSmoothRaw_chartedSpace : ChartedSpace X S3 := actualS3TwoChartedSpace
local instance ch11ReebSmoothRaw_isManifold : IsManifold I₃ ∞ S3 :=
  actual_standard_s3_is_manifold_two_stereographic

theorem actual_original_signed_area_and_same_horizontal_formula_on_literal_pivot
    (f : S3 → ℝ) (hf : ContMDiff I₃ I₁ ∞ f)
    (α : NativeCotangentField) (B : ActualNativeAlternatingField 2) (R : ActualS3NativeTangentField)
    (hR : ActualS3NativeReebEquations α B R) (hμ : ∀ p, actualS3NativeWedgeOneTwo α B p ≠ 0)
    (s : ℝ) (hs : s^2 = 1) (j : Fin 3) (x : X)
    (hx : x ∈ actualS3ContactPivotOpen α s hs j) :
    let e := fun i : Fin 2 => actualContactPivotVector (actualS3NativeCovectorPullback α s hs x) j i
    let K := actualNativeAltStereoPullback B s hs x ![e 0,e 1]
    let F := (f ∘ ((actualStereo s hs).symm : X → S3))
    let l := fun i : Fin 2 => ((F x)^2)⁻¹ * fderiv ℝ F x (e i)
    K ≠ 0 ∧
      actualS3NativeVectorInTrueStereo
        (fun p => (actualS3NativeConformalReebHorizontalCorrection f α B R hR hμ p : ActualS3Tangent p))
        s hs x = (l 1 / K) • e 0 - (l 0 / K) • e 1 :=
  ⟨actual_s3_reeb_pivot_area_really_nonzero_on_each_true_patch α B R hR hμ s hs j x hx,
    actual_s3_native_horizontal_correction_matches_literal_smooth_pivot_formula f hf α B R hR hμ s hs j x hx⟩

theorem actual_horizontal_choice_is_a_smooth_tangent_section_into_the_original_plane
    (f : S3 → ℝ) (hf : ContMDiff I₃ I₁ ∞ f) (hnf : ∀ p, f p ≠ 0)
    (α : NativeCotangentField) (B : ActualNativeAlternatingField 2)
    (hα : ActualS3NativeCovectorSmoothInTrueCharts α) (hB : ActualS3NativeCovectorHasTrueExterior α B)
    (R : ActualS3NativeTangentField) (hR : ActualS3NativeReebEquations α B R)
    (hμ : ∀ p, actualS3NativeWedgeOneTwo α B p ≠ 0) :
    let Z := fun p => (actualS3NativeConformalReebHorizontalCorrection f α B R hR hμ p : ActualS3Tangent p)
    ContMDiff I₃ (ModelWithCorners.prod I₃ I₃) ∞ (fun p : S3 => (⟨p,Z p⟩ : TangentBundle I₃ S3)) ∧
      ∀ p, α p (Z p) = 0 :=
  ⟨actual_s3_native_tangent_field_is_smooth_section_of_true_chart_components _
      (actual_s3_native_conformal_horizontal_smooth_in_every_true_chart f hf hnf α B hα hB R hR hμ),
    fun p => (actualS3NativeConformalReebHorizontalCorrection f α B R hR hμ p).2⟩

theorem actual_same_rescaled_reeb_value_is_smooth_into_true_tangent_total_space
    (f : S3 → ℝ) (hf : ContMDiff I₃ I₁ ∞ f) (hnf : ∀ p, f p ≠ 0)
    (α : NativeCotangentField) (B : ActualNativeAlternatingField 2)
    (hα : ActualS3NativeCovectorSmoothInTrueCharts α) (hB : ActualS3NativeCovectorHasTrueExterior α B)
    (R : ActualS3NativeTangentField) (hR : ActualS3NativeReebEquations α B R)
    (hμ : ∀ p, actualS3NativeWedgeOneTwo α B p ≠ 0)
    (hRs : ActualS3NativeVectorSmoothInTrueCharts R) :
    let S := actualS3NativeConformalReebFieldValue f α B R hR hμ
    ContMDiff I₃ (ModelWithCorners.prod I₃ I₃) ∞ (fun p : S3 => (⟨p,S p⟩ : TangentBundle I₃ S3)) ∧
      ActualS3NativeReebEquations (actualS3ContactScaledCovector f α)
        (actualS3NativeContactRescaledExterior f α B) S :=
  (actual_s3_native_conformal_horizontal_and_reeb_are_the_actual_smooth_sections
    f hf hnf α B hα hB R hR hμ hRs).2

#print axioms actual_original_signed_area_and_same_horizontal_formula_on_literal_pivot
#print axioms actual_horizontal_choice_is_a_smooth_tangent_section_into_the_original_plane
#print axioms actual_same_rescaled_reeb_value_is_smooth_into_true_tangent_total_space
end ActualCannasCh11P66ConformalReebSmoothAudit
