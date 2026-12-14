import CannasHarness.Chapter11ActualS3NativeContactRescalingExterior
import CannasHarness.Chapter11ActualS3NativeContactGaugeSmooth

/-! For two actual defining forms of the same plane, no scalar or second
exterior is supplied. The intrinsic unique smooth gauge produces the
second signed exterior, its actual plane restriction and contact volume. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 7700000

noncomputable section
namespace CannasHarness.Smooth.Ch11ActualS3NativeTangent
open Ch11ActualS3Stereo Ch11ActualS3PrimitiveCoordinates
open scoped Manifold ContDiff
local notation "I₃" => 𝓘(ℝ, X)
local notation "I₁" => 𝓘(ℝ, ℝ)

local instance ch11SamePlaneExteriorDensity_chartedSpace : ChartedSpace X S3 :=
  actualS3TwoChartedSpace
local instance ch11SamePlaneExteriorDensity_isManifold : IsManifold I₃ ∞ S3 :=
  actual_standard_s3_is_manifold_two_stereographic

theorem actual_s3_native_same_plane_signed_exterior_and_density
    (α β : NativeCotangentField) (B : ActualNativeAlternatingField 2)
    (hnα : ∀ p, α p ≠ 0)
    (hK : ∀ p, actualS3NativeContactPlane α p = actualS3NativeContactPlane β p)
    (hα : ActualS3NativeCovectorSmoothInTrueCharts α) (hβ : ActualS3NativeCovectorSmoothInTrueCharts β)
    (hB : ActualS3NativeCovectorHasTrueExterior α B) :
    let f := actualS3NativeSamePlaneGauge α β hnα hK
    ∃! C : ActualNativeAlternatingField 2,
      ActualS3NativeCovectorHasTrueExterior β C ∧
      (∀ p, actualS3NativeRestrictedContactTwo α C p = f p • actualS3NativeRestrictedContactTwo α B p) ∧
      actualS3NativeWedgeOneTwo β C = fun p => (f p)^2 • actualS3NativeWedgeOneTwo α B p := by
  let f := actualS3NativeSamePlaneGauge α β hnα hK
  have hf : ContMDiff I₃ I₁ ∞ f :=
    actual_s3_native_same_plane_gauge_is_true_global_manifold_smooth α β hnα hα hβ hK
  have hEq : β = actualS3ContactScaledCovector f α := funext fun p =>
    actual_s3_native_same_plane_gauge_recovers_true_covector α β hnα hK p
  let C := actualS3NativeContactRescaledExterior f α B
  have hCE := actual_s3_native_contact_rescaled_exterior_is_literal_chart_exterior f hf α B hα hB
  have hVol := actual_s3_native_contact_volume_scales_by_true_factor_squared f α B
  have hUnique := actual_s3_native_true_exterior_is_unique_for_rescaled_form f hf α B hα hB
  have hCB : ActualS3NativeCovectorHasTrueExterior β C := by
    rw [hEq]
    exact hCE
  have hVB : actualS3NativeWedgeOneTwo β C = fun p => (f p)^2 • actualS3NativeWedgeOneTwo α B p := by
    rw [hEq]
    exact hVol
  refine ⟨C,⟨hCB,actual_s3_native_contact_rescaled_exterior_restriction_to_actual_xi f α B,hVB⟩,?_⟩
  intro D hD
  obtain ⟨_,_,hOnly⟩ := hUnique
  have hDE : ActualS3NativeCovectorHasTrueExterior (actualS3ContactScaledCovector f α) D := by
    rw [← hEq]
    exact hD.1
  exact (hOnly D hDE).trans (hOnly C hCE).symm

#print axioms actual_s3_native_same_plane_signed_exterior_and_density
end CannasHarness.Smooth.Ch11ActualS3NativeTangent
