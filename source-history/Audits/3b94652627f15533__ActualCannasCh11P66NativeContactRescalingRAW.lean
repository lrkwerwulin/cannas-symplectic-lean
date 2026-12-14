import CannasHarness.Chapter11ActualS3NativeSamePlaneExteriorDensity

/-! Independent actual-carrier checks: literal signed two slots, a
literal native top form instead of a proxy coefficient, and the
canonical same-plane result without a supplied multiplier or exterior. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 7100000

noncomputable section
namespace ActualCannasCh11P66ContactRescalingAudit
open CannasHarness.Smooth
open Ch11ActualS3Stereo Ch11ActualS3PrimitiveCoordinates Ch11ActualS3NativeTangent
open Function
open scoped Topology ContDiff Manifold
local notation "I₃" => 𝓘(ℝ, X)
local notation "I₁" => 𝓘(ℝ, ℝ)

local instance ch11ContactRescalingRaw_chartedSpace : ChartedSpace X S3 := actualS3TwoChartedSpace
local instance ch11ContactRescalingRaw_isManifold : IsManifold I₃ ∞ S3 :=
  actual_standard_s3_is_manifold_two_stereographic

theorem actual_rescaled_contact_exterior_has_literal_signed_chart_slots
    (f : S3 → ℝ) (hf : ContMDiff I₃ I₁ ∞ f)
    (α : NativeCotangentField) (B : ActualNativeAlternatingField 2)
    (hα : ActualS3NativeCovectorSmoothInTrueCharts α) (hB : ActualS3NativeCovectorHasTrueExterior α B)
    (s : ℝ) (hs : s^2 = 1) (x : X) (u : Fin 2 → X) :
    let F := f ∘ ((actualStereo s hs).symm : X → S3)
    let A := actualS3NativeCovectorPullback α s hs
    actualNativeAltStereoPullback (actualS3NativeContactRescaledExterior f α B) s hs x u =
      F x * actualNativeAltStereoPullback B s hs x u +
      (fderiv ℝ F x (u 0) * A x (u 1) - fderiv ℝ F x (u 1) * A x (u 0)) := by
  let F := f ∘ ((actualStereo s hs).symm : X → S3)
  let A := actualS3NativeCovectorPullback α s hs
  have hF : DifferentiableAt ℝ F x :=
    (actual_s3_contact_scale_chart_function_is_smooth f hf s hs).differentiable (by simp) x
  have hA : DifferentiableAt ℝ A x := (hα s hs).differentiable (by simp) x
  rw [← actual_s3_native_contact_rescaled_exterior_is_literal_chart_exterior f hf α B hα hB s hs,
    actual_s3_contact_scale_covector_uses_true_stereographic_value]
  change actualCoordinateExterior (fun y => F y • A y) x u = _
  rw [actual_coordinate_signed_exterior_rescaling_leibniz hF hA,ContinuousAlternatingMap.add_apply,
    ContinuousAlternatingMap.smul_apply,show actualCoordinateExterior A x = _ from congrFun (hB s hs) x,
    actual_topological_signed_one_one_slots]
  rfl

theorem actual_rescaling_true_plane_true_volume_and_true_density
    (f : S3 → ℝ) (α : NativeCotangentField) (B : ActualNativeAlternatingField 2)
    (p : S3) (hp : f p ≠ 0) (u : Fin 3 → ActualS3Tangent p)
    (s : ℝ) (hs : s^2 = 1) (x : X) :
    let β := fun q => f q • α q
    let B' := actualS3NativeContactRescaledExterior f α B
    ((β p).toLinearMap.ker = (α p).toLinearMap.ker) ∧
      actualS3NativeRestrictedContactTwo α B' p = f p • actualS3NativeRestrictedContactTwo α B p ∧
      actualS3NativeWedgeOneTwo β B' p u = (f p)^2 * actualS3NativeWedgeOneTwo α B p u ∧
      actualS3NativeVolumeCoefficient (actualS3NativeWedgeOneTwo β B') s hs x =
        (f ((actualStereo s hs).symm x))^2 *
          actualS3NativeVolumeCoefficient (actualS3NativeWedgeOneTwo α B) s hs x := by
  refine ⟨actual_s3_native_contact_rescaled_plane_is_same_if_nonzero f α p hp,
    actual_s3_native_contact_rescaled_exterior_restriction_to_actual_xi f α B p,?_,
    actual_s3_native_contact_rescaled_volume_true_coefficient f α B s hs x⟩
  exact congrArg (fun T : ActualNativeAlternatingField 3 => T p u)
    (actual_s3_native_contact_volume_scales_by_true_factor_squared f α B)

theorem actual_same_plane_has_unique_true_contact_exterior_and_squared_volume_without_supplied_factor
    (α β : NativeCotangentField) (B : ActualNativeAlternatingField 2)
    (hnα : ∀ p, α p ≠ 0)
    (hK : ∀ p, (α p).toLinearMap.ker = (β p).toLinearMap.ker)
    (hα : ActualS3NativeCovectorSmoothInTrueCharts α) (hβ : ActualS3NativeCovectorSmoothInTrueCharts β)
    (hB : ActualS3NativeCovectorHasTrueExterior α B) :
    let f := actualS3NativeSamePlaneGauge α β hnα hK
    ∃! C : ActualNativeAlternatingField 2,
      (∀ (s : ℝ) (hs : s^2 = 1),
        actualCoordinateExterior (actualS3NativeCovectorPullback β s hs) = actualNativeAltStereoPullback C s hs) ∧
      (∀ p, actualS3NativeRestrictedContactTwo α C p = f p • actualS3NativeRestrictedContactTwo α B p) ∧
      actualS3NativeWedgeOneTwo β C = fun p => (f p)^2 • actualS3NativeWedgeOneTwo α B p :=
  actual_s3_native_same_plane_signed_exterior_and_density α β B hnα hK hα hβ hB

#print axioms actual_rescaled_contact_exterior_has_literal_signed_chart_slots
#print axioms actual_rescaling_true_plane_true_volume_and_true_density
#print axioms actual_same_plane_has_unique_true_contact_exterior_and_squared_volume_without_supplied_factor
end ActualCannasCh11P66ContactRescalingAudit
