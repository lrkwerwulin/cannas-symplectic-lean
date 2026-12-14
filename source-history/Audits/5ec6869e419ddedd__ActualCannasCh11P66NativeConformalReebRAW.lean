import CannasHarness.Chapter11ActualS3NativeConformalReebField

/-! Literal actual tangent/covector checks of signs and normalization:
test every native tangent vector, not just the contact subspace. -/
set_option autoImplicit false
set_option warningAsError true

noncomputable section
namespace ActualCannasCh11P66ConformalReebAudit
open CannasHarness.Smooth
open Ch11ActualS3Stereo Ch11ActualS3PrimitiveCoordinates Ch11ActualS3NativeTangent
open Set
open scoped Manifold ContDiff
local notation "I₃" => 𝓘(ℝ, X)
local notation "I₁" => 𝓘(ℝ, ℝ)

local instance ch11ConformalReebRaw_chartedSpace : ChartedSpace X S3 := actualS3TwoChartedSpace
local instance ch11ConformalReebRaw_isManifold : IsManifold I₃ ∞ S3 :=
  actual_standard_s3_is_manifold_two_stereographic

theorem actual_original_native_conformal_reeb_full_signed_slot_test
    (f : S3 → ℝ) (α : NativeCotangentField) (B : ActualNativeAlternatingField 2)
    (R : ActualS3NativeTangentField) (hR : ActualS3NativeReebEquations α B R)
    (p : S3) (hnf : f p ≠ 0) (Z : actualS3NativeContactPlane α p)
    (hZ : ∀ v : actualS3NativeContactPlane α p,
      B p ![(Z : ActualS3Tangent p),(v : ActualS3Tangent p)] =
        ((f p)^2)⁻¹ * actualS3ContactScaleTangentCovector f p (v : ActualS3Tangent p)) :
    let Y := (f p)⁻¹ • R p + (Z : ActualS3Tangent p)
    let d := actualS3ContactScaleTangentCovector f p
    f p * α p Y = 1 ∧
      ∀ v : ActualS3Tangent p,
        f p * B p ![Y,v] + (d Y * α p v - d v * α p Y) = 0 := by
  have hZ' (v : actualS3NativeContactPlane α p) :
      actualS3NativeRestrictedContactTwo α B p ![Z,v] = actualS3NativeConformalHorizontalTarget f α p v := by
    rw [actual_s3_native_contact_restriction_on_true_slots]
    exact hZ v
  obtain ⟨h1,hA⟩ := actual_s3_native_conformal_reeb_point_has_normalization_and_full_kernel f α B R hR p hnf Z hZ'
  refine ⟨h1,fun v => ?_⟩
  have hh := hA v
  let Y := (f p)⁻¹ • R p + (Z : ActualS3Tangent p)
  let d := actualS3ContactScaleTangentCovector f p
  change f p * B p ![Y,v] + actualTopologicalSignedWedgeOneOne d (α p) ![Y,v] = 0 at hh
  rw [actual_topological_signed_one_one_slots] at hh
  exact hh

theorem actual_native_rescaled_contact_form_has_one_reeb_assignment_and_no_implicit_smoothness
    (f : S3 → ℝ) (hf : ContMDiff I₃ I₁ ∞ f) (hnf : ∀ p, f p ≠ 0)
    (α : NativeCotangentField) (B : ActualNativeAlternatingField 2)
    (hα : ActualS3NativeCovectorSmoothInTrueCharts α) (hB : ActualS3NativeCovectorHasTrueExterior α B)
    (R : ActualS3NativeTangentField) (hR : ActualS3NativeReebEquations α B R)
    (hμ : ∀ p, actualS3NativeWedgeOneTwo α B p ≠ 0) :
    let β := actualS3ContactScaledCovector f α
    let C := actualS3NativeContactRescaledExterior f α B
    ActualS3NativeCovectorHasTrueExterior β C ∧
      ∃! Y : (∀ p : S3, ActualS3Tangent p),
        (∀ p, β p (Y p) = 1) ∧ (∀ (p : S3) (v : ActualS3Tangent p), C p ![Y p,v] = 0) := by
  obtain ⟨hE,hY,hOnly⟩ := actual_s3_native_conformal_reeb_field_has_true_exterior_equations_and_is_unique
    f hf hnf α B hα hB R hR hμ
  exact ⟨hE,actualS3NativeConformalReebFieldValue f α B R hR hμ,hY,hOnly⟩

theorem actual_nonzero_horizontal_gauge_differential_prevents_pure_inverse_multiple
    (f : S3 → ℝ) (α : NativeCotangentField) (B : ActualNativeAlternatingField 2)
    (R : ActualS3NativeTangentField) (hR : ActualS3NativeReebEquations α B R)
    (hμ : ∀ p, actualS3NativeWedgeOneTwo α B p ≠ 0) (p : S3) (hp : f p ≠ 0)
    (v : actualS3NativeContactPlane α p)
    (hv : actualS3ContactScaleTangentCovector f p (v : ActualS3Tangent p) ≠ 0) :
    actualS3NativeConformalReebFieldValue f α B R hR hμ p ≠ (f p)⁻¹ • R p := by
  intro e
  exact hv ((actual_s3_native_conformal_reeb_point_is_only_inverse_multiple_iff_df_vanishes_on_xi
    f α B R hR hμ p hp).mp e v)

#print axioms actual_original_native_conformal_reeb_full_signed_slot_test
#print axioms actual_native_rescaled_contact_form_has_one_reeb_assignment_and_no_implicit_smoothness
#print axioms actual_nonzero_horizontal_gauge_differential_prevents_pure_inverse_multiple
end ActualCannasCh11P66ConformalReebAudit
