import CannasHarness.Chapter11ActualS3NativeContactRescalingExterior

/-! Smoothness of the literal real pivot-window formula. The
denominator is the actual signed exterior evaluated on the actual
coordinate frame, and the numerator uses the true scalar derivative.
The separate native agreement proof supplies actual nonvanishing. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8100000

noncomputable section
namespace CannasHarness.Smooth.Ch11ActualS3NativeTangent
open Ch11ActualS3Stereo Ch11ActualS3PrimitiveCoordinates
open Set
open scoped Manifold ContDiff
local notation "I₃" => 𝓘(ℝ, X)
local notation "I₁" => 𝓘(ℝ, ℝ)

local instance ch11ReebSmoothPivot_chartedSpace : ChartedSpace X S3 :=
  actualS3TwoChartedSpace
local instance ch11ReebSmoothPivot_isManifold : IsManifold I₃ ∞ S3 :=
  actual_standard_s3_is_manifold_two_stereographic

def actualS3ReebPivotVectorChart (α : NativeCotangentField) (s : ℝ) (hs : s^2 = 1)
    (j : Fin 3) (i : Fin 2) : X → X :=
  fun x => actualContactPivotVector (actualS3NativeCovectorPullback α s hs x) j i

def actualS3ReebPivotSignedAreaChart (α : NativeCotangentField) (B : ActualNativeAlternatingField 2)
    (s : ℝ) (hs : s^2 = 1) (j : Fin 3) : X → ℝ :=
  fun x => actualNativeAltStereoPullback B s hs x
    ![actualS3ReebPivotVectorChart α s hs j 0 x,actualS3ReebPivotVectorChart α s hs j 1 x]

def actualS3ReebPivotNumeratorChart (f : S3 → ℝ) (α : NativeCotangentField)
    (s : ℝ) (hs : s^2 = 1) (j : Fin 3) (i : Fin 2) : X → ℝ :=
  let F := actualS3ContactScaleChartFunction f s hs
  fun x => ((F x)^2)⁻¹ * fderiv ℝ F x (actualS3ReebPivotVectorChart α s hs j i x)

def actualS3ReebHorizontalFormulaChart (f : S3 → ℝ) (α : NativeCotangentField)
    (B : ActualNativeAlternatingField 2) (s : ℝ) (hs : s^2 = 1) (j : Fin 3) : X → X :=
  let K := actualS3ReebPivotSignedAreaChart α B s hs j
  let l := actualS3ReebPivotNumeratorChart f α s hs j
  let e := actualS3ReebPivotVectorChart α s hs j
  fun x => (l 1 x / K x) • e 0 x - (l 0 x / K x) • e 1 x

theorem actual_s3_reeb_signed_pivot_area_is_smooth_on_true_patch
    (α : NativeCotangentField) (B : ActualNativeAlternatingField 2)
    (hα : ActualS3NativeCovectorSmoothInTrueCharts α)
    (hB : ActualS3NativeCovectorHasTrueExterior α B)
    (s : ℝ) (hs : s^2 = 1) (j : Fin 3) :
    ContDiffOn ℝ ∞ (actualS3ReebPivotSignedAreaChart α B s hs j) (actualS3ContactPivotOpen α s hs j) := by
  let U := actualS3ContactPivotOpen α s hs j
  let e := actualS3ReebPivotVectorChart α s hs j
  let A := actualS3NativeCovectorPullback α s hs
  have hDer : ContDiffOn ℝ ∞ (fderiv ℝ A) U :=
    ((hα s hs).fderiv_right (m := ∞) (by simp)).contDiffOn
  have hE (i : Fin 2) : ContDiffOn ℝ ∞ (e i) U :=
    actual_s3_contact_pivot_coordinate_field_smooth hα s hs j i
  have hD (i k : Fin 2) : ContDiffOn ℝ ∞ (fun x => fderiv ℝ A x (e i x) (e k x)) U :=
    (hDer.clm_apply (hE i)).clm_apply (hE k)
  refine ((hD 0 1).sub (hD 1 0)).congr ?_
  intro x _
  change actualNativeAltStereoPullback B s hs x ![e 0 x,e 1 x] =
    fderiv ℝ A x (e 0 x) (e 1 x) - fderiv ℝ A x (e 1 x) (e 0 x)
  rw [← hB s hs]
  exact actual_coordinate_exterior_on_slots ((hα s hs).differentiable (by simp) x) _

theorem actual_s3_reeb_scalar_pivot_numerator_is_smooth_on_true_patch
    (f : S3 → ℝ) (hf : ContMDiff I₃ I₁ ∞ f) (hnf : ∀ p, f p ≠ 0)
    (α : NativeCotangentField) (hα : ActualS3NativeCovectorSmoothInTrueCharts α)
    (s : ℝ) (hs : s^2 = 1) (j : Fin 3) (i : Fin 2) :
    ContDiffOn ℝ ∞ (actualS3ReebPivotNumeratorChart f α s hs j i) (actualS3ContactPivotOpen α s hs j) := by
  let F := actualS3ContactScaleChartFunction f s hs
  let U := actualS3ContactPivotOpen α s hs j
  have hF : ContDiff ℝ ∞ F := actual_s3_contact_scale_chart_function_is_smooth f hf s hs
  have hF0 (x : X) : F x ≠ 0 := hnf ((actualStereo s hs).symm x)
  have hDF : ContDiffOn ℝ ∞ (fderiv ℝ F) U :=
    (hF.fderiv_right (m := ∞) (by simp)).contDiffOn
  have hE : ContDiffOn ℝ ∞ (actualS3ReebPivotVectorChart α s hs j i) U :=
    actual_s3_contact_pivot_coordinate_field_smooth hα s hs j i
  have hinv : ContDiffOn ℝ ∞ (fun x => ((F x)^2)⁻¹) U :=
    ((hF.pow 2).inv (fun x => pow_ne_zero _ (hF0 x))).contDiffOn
  exact hinv.mul (hDF.clm_apply hE)

theorem actual_s3_reeb_horizontal_formula_chart_smooth_on_nondegenerate_pivot
    (f : S3 → ℝ) (hf : ContMDiff I₃ I₁ ∞ f) (hnf : ∀ p, f p ≠ 0)
    (α : NativeCotangentField) (B : ActualNativeAlternatingField 2)
    (hα : ActualS3NativeCovectorSmoothInTrueCharts α)
    (hB : ActualS3NativeCovectorHasTrueExterior α B)
    (s : ℝ) (hs : s^2 = 1) (j : Fin 3)
    (hK : ∀ x ∈ actualS3ContactPivotOpen α s hs j, actualS3ReebPivotSignedAreaChart α B s hs j x ≠ 0) :
    ContDiffOn ℝ ∞ (actualS3ReebHorizontalFormulaChart f α B s hs j) (actualS3ContactPivotOpen α s hs j) := by
  let U := actualS3ContactPivotOpen α s hs j
  let e := actualS3ReebPivotVectorChart α s hs j
  let l := actualS3ReebPivotNumeratorChart f α s hs j
  let K := actualS3ReebPivotSignedAreaChart α B s hs j
  have hE (i : Fin 2) : ContDiffOn ℝ ∞ (e i) U :=
    actual_s3_contact_pivot_coordinate_field_smooth hα s hs j i
  have hL (i : Fin 2) : ContDiffOn ℝ ∞ (l i) U :=
    actual_s3_reeb_scalar_pivot_numerator_is_smooth_on_true_patch f hf hnf α hα s hs j i
  have hA : ContDiffOn ℝ ∞ K U := actual_s3_reeb_signed_pivot_area_is_smooth_on_true_patch α B hα hB s hs j
  have hD (i : Fin 2) : ContDiffOn ℝ ∞ (fun x => l i x / K x) U := (hL i).fun_div hA hK
  exact ((hD 1).smul (hE 0)).sub ((hD 0).smul (hE 1))

#print axioms actual_s3_reeb_signed_pivot_area_is_smooth_on_true_patch
#print axioms actual_s3_reeb_scalar_pivot_numerator_is_smooth_on_true_patch
#print axioms actual_s3_reeb_horizontal_formula_chart_smooth_on_nondegenerate_pivot
end CannasHarness.Smooth.Ch11ActualS3NativeTangent
