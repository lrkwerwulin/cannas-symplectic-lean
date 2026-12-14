import CannasHarness.Chapter11ActualS3NativeContactScaleChart
import CannasHarness.Chapter11ActualS3NativeContactPlaneFrames

/-! The actual signed exterior of a rescaled native contact form, its
restriction to the literal original plane, and its native contact volume.
There is no assertion about the rescaled Reeb field or its trajectories. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8800000

noncomputable section
namespace CannasHarness.Smooth.Ch11ActualS3NativeTangent
open Ch11ActualS3Stereo Ch11ActualS3PrimitiveCoordinates
open Set Function
open scoped ContDiff Manifold
local notation "I₃" => 𝓘(ℝ, X)
local notation "I₁" => 𝓘(ℝ, ℝ)

local instance ch11ContactRescaling_chartedSpace : ChartedSpace X S3 :=
  actualS3TwoChartedSpace
local instance ch11ContactRescaling_isManifold : IsManifold I₃ ∞ S3 :=
  actual_standard_s3_is_manifold_two_stereographic

def actualS3NativeContactRescaledExterior (f : S3 → ℝ) (α : NativeCotangentField)
    (B : ActualNativeAlternatingField 2) : ActualNativeAlternatingField 2 :=
  fun p => f p • B p + actualS3NativeContactScaleWedgeCorrection f α p

theorem actual_s3_native_contact_rescaled_exterior_is_literal_chart_exterior
    (f : S3 → ℝ) (hf : ContMDiff I₃ I₁ ∞ f)
    (α : NativeCotangentField) (B : ActualNativeAlternatingField 2)
    (hα : ActualS3NativeCovectorSmoothInTrueCharts α) (hB : ActualS3NativeCovectorHasTrueExterior α B) :
    ActualS3NativeCovectorHasTrueExterior (actualS3ContactScaledCovector f α)
      (actualS3NativeContactRescaledExterior f α B) := by
  intro s hs
  rw [actual_s3_contact_scale_covector_uses_true_stereographic_value]
  funext x
  let a := actualStereo s hs
  let g := actualS3ContactScaleChartFunction f s hs
  let A := actualS3NativeCovectorPullback α s hs
  let C := actualS3NativeContactScaleWedgeCorrection f α
  have hg : DifferentiableAt ℝ g x :=
    ((actual_s3_contact_scale_chart_function_is_smooth f hf s hs).differentiable (by simp)) x
  have hA : DifferentiableAt ℝ A x := ((hα s hs).differentiable (by simp)) x
  change actualCoordinateExterior (fun y => g y • A y) x = _
  have hBA : actualCoordinateExterior A x = actualNativeAltStereoPullback B s hs x :=
    congrFun (hB s hs) x
  rw [actual_coordinate_signed_exterior_rescaling_leibniz hg hA,hBA]
  change g x • actualNativeAltStereoPullback B s hs x +
    actualTopologicalSignedWedgeOneOne (fderiv ℝ (actualS3ContactScaleChartFunction f s hs) x)
      (actualS3NativeCovectorPullback α s hs x) = _
  rw [← actual_s3_native_contact_scale_wedge_has_literal_signed_chart f hf α s hs x]
  apply ContinuousAlternatingMap.ext
  intro u
  let p := a.symm x
  have hx : x ∈ a.target := by simp only [a,actual_stereo_target,mem_univ]
  let D := actualStereoNativeTangentChart s hs p (a.symm.map_source hx)
  change f p * B p (fun i => D.symm (u i)) + C p (fun i => D.symm (u i)) =
    (f p • B p + C p) (fun i => D.symm (u i))
  rfl

theorem actual_s3_native_contact_rescaled_exterior_smooth_in_real_atlas
    (f : S3 → ℝ) (hf : ContMDiff I₃ I₁ ∞ f)
    (α : NativeCotangentField) (B : ActualNativeAlternatingField 2)
    (hα : ActualS3NativeCovectorSmoothInTrueCharts α) (hB : ActualS3NativeCovectorHasTrueExterior α B) :
    ∀ (s : ℝ) (hs : s^2 = 1),
      ContDiff ℝ ∞ (actualNativeAltStereoPullback (actualS3NativeContactRescaledExterior f α B) s hs) := by
  intro s hs
  rw [← actual_s3_native_contact_rescaled_exterior_is_literal_chart_exterior f hf α B hα hB s hs]
  exact actual_coordinate_exterior_one_is_smooth
    (actual_s3_contact_scaled_covector_is_smooth_in_true_charts f hf α hα s hs)

theorem actual_s3_native_true_exterior_is_unique_for_rescaled_form
    (f : S3 → ℝ) (hf : ContMDiff I₃ I₁ ∞ f)
    (α : NativeCotangentField) (B : ActualNativeAlternatingField 2)
    (hα : ActualS3NativeCovectorSmoothInTrueCharts α) (hB : ActualS3NativeCovectorHasTrueExterior α B) :
    ∃! C : ActualNativeAlternatingField 2,
      ActualS3NativeCovectorHasTrueExterior (actualS3ContactScaledCovector f α) C := by
  let Bf := actualS3NativeContactRescaledExterior f α B
  have hF := actual_s3_native_contact_rescaled_exterior_is_literal_chart_exterior f hf α B hα hB
  refine ⟨Bf,hF,?_⟩
  intro C hC
  have hChart (s : ℝ) (hs : s^2 = 1) : actualNativeAltStereoPullback C s hs =
      actualNativeAltStereoPullback Bf s hs := (hC s hs).symm.trans (hF s hs)
  obtain ⟨_,_,hU⟩ := actual_native_alt_field_unique_from_agreeing_stereo_data
    (actual_native_alt_pullbacks_always_agree_across_true_sphere Bf)
  exact (hU C ⟨hChart 1 actualNorthSign,hChart (-1) actualSouthSign⟩).trans (hU Bf ⟨rfl,rfl⟩).symm

theorem actual_s3_native_contact_rescaled_plane_is_same_if_nonzero
    (f : S3 → ℝ) (α : NativeCotangentField) (p : S3) (hf : f p ≠ 0) :
    actualS3NativeContactPlane (actualS3ContactScaledCovector f α) p = actualS3NativeContactPlane α p := by
  apply Submodule.ext
  intro v
  change f p * α p v = 0 ↔ α p v = 0
  exact ⟨fun h => (mul_eq_zero.mp h).resolve_left hf,fun h => by rw [h,mul_zero]⟩

theorem actual_s3_native_contact_rescaled_exterior_restriction_to_actual_xi
    (f : S3 → ℝ) (α : NativeCotangentField) (B : ActualNativeAlternatingField 2) (p : S3) :
    actualS3NativeRestrictedContactTwo α (actualS3NativeContactRescaledExterior f α B) p =
      f p • actualS3NativeRestrictedContactTwo α B p := by
  apply ContinuousAlternatingMap.ext
  intro u
  let v := fun i : Fin 2 => (u i : ActualS3Tangent p)
  change f p * B p v + actualTopologicalSignedWedgeOneOne (actualS3ContactScaleTangentCovector f p) (α p) v =
    f p * B p v
  have h : ∀ i, α p (v i) = 0 := fun i => (u i).2
  rw [actual_topological_signed_one_one_restriction_zero _ _ _ h,add_zero]

theorem actual_s3_native_contact_volume_scales_by_true_factor_squared
    (f : S3 → ℝ) (α : NativeCotangentField) (B : ActualNativeAlternatingField 2) :
    actualS3NativeWedgeOneTwo (actualS3ContactScaledCovector f α)
      (actualS3NativeContactRescaledExterior f α B) =
        fun p => (f p)^2 • actualS3NativeWedgeOneTwo α B p := by
  funext p
  exact actual_topological_contact_volume_after_signed_rescaling (f p) (α p)
    (actualS3ContactScaleTangentCovector f p) (B p)

theorem actual_s3_native_contact_rescaled_volume_true_coefficient
    (f : S3 → ℝ) (α : NativeCotangentField) (B : ActualNativeAlternatingField 2)
    (s : ℝ) (hs : s^2 = 1) (x : X) :
    actualS3NativeVolumeCoefficient
      (actualS3NativeWedgeOneTwo (actualS3ContactScaledCovector f α) (actualS3NativeContactRescaledExterior f α B))
      s hs x = actualS3ContactScaleChartFunction f s hs x ^ 2 *
        actualS3NativeVolumeCoefficient (actualS3NativeWedgeOneTwo α B) s hs x := by
  rw [actual_s3_native_contact_volume_scales_by_true_factor_squared]
  rfl

theorem actual_s3_native_contact_nonzero_volume_and_orientation_survive_rescaling
    (f : S3 → ℝ) (α : NativeCotangentField) (B : ActualNativeAlternatingField 2)
    (p : S3) (hf : f p ≠ 0) :
    0 < (f p)^2 ∧
      (actualS3NativeWedgeOneTwo (actualS3ContactScaledCovector f α)
          (actualS3NativeContactRescaledExterior f α B) p ≠ 0 ↔
        actualS3NativeWedgeOneTwo α B p ≠ 0) := by
  have hp := sq_pos_of_ne_zero hf
  refine ⟨hp,?_⟩
  rw [actual_s3_native_contact_volume_scales_by_true_factor_squared]
  change (f p)^2 • actualS3NativeWedgeOneTwo α B p ≠ 0 ↔ _
  exact not_congr ⟨fun h => (smul_eq_zero.mp h).resolve_left hp.ne',
    fun h => by rw [h,smul_zero]⟩

#print axioms actual_s3_native_contact_rescaled_exterior_is_literal_chart_exterior
#print axioms actual_s3_native_contact_rescaled_exterior_smooth_in_real_atlas
#print axioms actual_s3_native_true_exterior_is_unique_for_rescaled_form
#print axioms actual_s3_native_contact_rescaled_plane_is_same_if_nonzero
#print axioms actual_s3_native_contact_rescaled_exterior_restriction_to_actual_xi
#print axioms actual_s3_native_contact_volume_scales_by_true_factor_squared
#print axioms actual_s3_native_contact_rescaled_volume_true_coefficient
#print axioms actual_s3_native_contact_nonzero_volume_and_orientation_survive_rescaling
end CannasHarness.Smooth.Ch11ActualS3NativeTangent
