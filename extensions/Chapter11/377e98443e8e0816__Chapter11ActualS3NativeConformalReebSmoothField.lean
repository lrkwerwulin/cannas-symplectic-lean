import CannasHarness.Chapter11ActualS3NativeConformalReebPivotAgreement
import CannasHarness.Chapter11ActualS3NativeVectorSectionAtlasBridge

/-! The original uniquely determined native horizontal correction and
the original Reeb assignment after rescaling are genuine global smooth
sections of the actual tangent bundle. No new vector is chosen by the
smoothness proof, and no flow assertion is made. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8200000

noncomputable section
namespace CannasHarness.Smooth.Ch11ActualS3NativeTangent
open Ch11ActualS3Stereo Ch11ActualS3PrimitiveCoordinates
open Set Filter
open scoped Topology Manifold ContDiff
local notation "I₃" => 𝓘(ℝ, X)
local notation "I₁" => 𝓘(ℝ, ℝ)

local instance ch11ConformalReebSmoothField_chartedSpace : ChartedSpace X S3 :=
  actualS3TwoChartedSpace
local instance ch11ConformalReebSmoothField_isManifold : IsManifold I₃ ∞ S3 :=
  actual_standard_s3_is_manifold_two_stereographic

theorem actual_s3_native_conformal_horizontal_smooth_in_every_true_chart
    (f : S3 → ℝ) (hf : ContMDiff I₃ I₁ ∞ f) (hnf : ∀ p, f p ≠ 0)
    (α : NativeCotangentField) (B : ActualNativeAlternatingField 2)
    (hα : ActualS3NativeCovectorSmoothInTrueCharts α) (hB : ActualS3NativeCovectorHasTrueExterior α B)
    (R : ActualS3NativeTangentField) (hR : ActualS3NativeReebEquations α B R)
    (hμ : ∀ p, actualS3NativeWedgeOneTwo α B p ≠ 0) :
    ActualS3NativeVectorSmoothInTrueCharts (actualS3NativeConformalReebAmbientCorrection f α B R hR hμ) := by
  intro s hs
  apply contDiff_iff_contDiffAt.2
  intro x
  obtain ⟨j,hj⟩ := actual_s3_contact_pivots_cover_for_unit_field α R hR.1 s hs x
  let U := actualS3ContactPivotOpen α s hs j
  have hO : IsOpen U := actual_s3_contact_pivot_locus_is_open hα s hs j
  have hK (y : X) (hy : y ∈ U) : actualS3ReebPivotSignedAreaChart α B s hs j y ≠ 0 :=
    actual_s3_reeb_pivot_area_really_nonzero_on_each_true_patch α B R hR hμ s hs j y hy
  have hT := actual_s3_reeb_horizontal_formula_chart_smooth_on_nondegenerate_pivot f hf hnf α B hα hB
    s hs j hK
  have hEq : EqOn (actualS3NativeVectorInTrueStereo
      (actualS3NativeConformalReebAmbientCorrection f α B R hR hμ) s hs)
      (actualS3ReebHorizontalFormulaChart f α B s hs j) U :=
    fun y hy => actual_s3_native_horizontal_correction_matches_literal_smooth_pivot_formula f hf α B R hR hμ
      s hs j y hy
  exact (hT.congr hEq).contDiffAt (hO.mem_nhds hj)

theorem actual_s3_native_conformal_reeb_value_true_chart_sum
    (f : S3 → ℝ) (α : NativeCotangentField) (B : ActualNativeAlternatingField 2)
    (R : ActualS3NativeTangentField) (hR : ActualS3NativeReebEquations α B R)
    (hμ : ∀ p, actualS3NativeWedgeOneTwo α B p ≠ 0)
    (s : ℝ) (hs : s^2 = 1) :
    actualS3NativeVectorInTrueStereo (actualS3NativeConformalReebFieldValue f α B R hR hμ) s hs =
      fun x => (actualS3ContactScaleChartFunction f s hs x)⁻¹ • actualS3NativeVectorInTrueStereo R s hs x +
        actualS3NativeVectorInTrueStereo (actualS3NativeConformalReebAmbientCorrection f α B R hR hμ) s hs x := by
  funext x
  let a := actualStereo s hs
  let p := a.symm x
  have ht : x ∈ a.target := by simp only [a,actual_stereo_target,mem_univ]
  let D := actualStereoNativeTangentChart s hs p (a.symm.map_source ht)
  let Z := (actualS3NativeConformalReebHorizontalCorrection f α B R hR hμ p : ActualS3Tangent p)
  change D ((f p)⁻¹ • R p + Z) = (f p)⁻¹ • D (R p) + D Z
  rw [map_add,map_smul]

theorem actual_s3_native_conformal_reeb_value_smooth_in_every_true_chart
    (f : S3 → ℝ) (hf : ContMDiff I₃ I₁ ∞ f) (hnf : ∀ p, f p ≠ 0)
    (α : NativeCotangentField) (B : ActualNativeAlternatingField 2)
    (hα : ActualS3NativeCovectorSmoothInTrueCharts α) (hB : ActualS3NativeCovectorHasTrueExterior α B)
    (R : ActualS3NativeTangentField) (hR : ActualS3NativeReebEquations α B R)
    (hμ : ∀ p, actualS3NativeWedgeOneTwo α B p ≠ 0)
    (hRs : ActualS3NativeVectorSmoothInTrueCharts R) :
    ActualS3NativeVectorSmoothInTrueCharts (actualS3NativeConformalReebFieldValue f α B R hR hμ) := by
  intro s hs
  rw [actual_s3_native_conformal_reeb_value_true_chart_sum]
  have hF := actual_s3_contact_scale_chart_function_is_smooth f hf s hs
  have hF0 (x : X) : actualS3ContactScaleChartFunction f s hs x ≠ 0 := hnf ((actualStereo s hs).symm x)
  exact ((hF.inv hF0).smul (hRs s hs)).add
    (actual_s3_native_conformal_horizontal_smooth_in_every_true_chart f hf hnf α B hα hB R hR hμ s hs)

theorem actual_s3_native_conformal_horizontal_and_reeb_are_the_actual_smooth_sections
    (f : S3 → ℝ) (hf : ContMDiff I₃ I₁ ∞ f) (hnf : ∀ p, f p ≠ 0)
    (α : NativeCotangentField) (B : ActualNativeAlternatingField 2)
    (hα : ActualS3NativeCovectorSmoothInTrueCharts α) (hB : ActualS3NativeCovectorHasTrueExterior α B)
    (R : ActualS3NativeTangentField) (hR : ActualS3NativeReebEquations α B R)
    (hμ : ∀ p, actualS3NativeWedgeOneTwo α B p ≠ 0)
    (hRs : ActualS3NativeVectorSmoothInTrueCharts R) :
    let Z := actualS3NativeConformalReebAmbientCorrection f α B R hR hμ
    let S := actualS3NativeConformalReebFieldValue f α B R hR hμ
    ContMDiff I₃ (ModelWithCorners.prod I₃ I₃) ∞ (actualS3NativeBundleSectionOfTangentField Z) ∧
      ContMDiff I₃ (ModelWithCorners.prod I₃ I₃) ∞ (actualS3NativeBundleSectionOfTangentField S) ∧
      ActualS3NativeReebEquations (actualS3ContactScaledCovector f α)
        (actualS3NativeContactRescaledExterior f α B) S := by
  refine ⟨actual_s3_native_tangent_field_is_smooth_section_of_true_chart_components _
    (actual_s3_native_conformal_horizontal_smooth_in_every_true_chart f hf hnf α B hα hB R hR hμ),
    actual_s3_native_tangent_field_is_smooth_section_of_true_chart_components _
      (actual_s3_native_conformal_reeb_value_smooth_in_every_true_chart f hf hnf α B hα hB R hR hμ hRs),?_⟩
  exact (actual_s3_native_conformal_reeb_field_has_true_exterior_equations_and_is_unique
    f hf hnf α B hα hB R hR hμ).2.1

#print axioms actual_s3_native_conformal_horizontal_smooth_in_every_true_chart
#print axioms actual_s3_native_conformal_reeb_value_true_chart_sum
#print axioms actual_s3_native_conformal_reeb_value_smooth_in_every_true_chart
#print axioms actual_s3_native_conformal_horizontal_and_reeb_are_the_actual_smooth_sections
end CannasHarness.Smooth.Ch11ActualS3NativeTangent
