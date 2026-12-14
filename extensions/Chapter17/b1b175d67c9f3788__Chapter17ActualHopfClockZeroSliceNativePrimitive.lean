import CannasHarness.Chapter17ActualHopfNativeClockZeroSlice

/-! An actual smooth primitive for the same exact native time-zero
pullback. The signed chart exterior is the original two vertical slots,
and the primitives' genuine stereo covariance follows from their common
native cotangent field. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2900000

noncomputable section
open Bundle Set Function
open scoped Manifold ContDiff

namespace CannasHarness.Ch17ActualHopf
open Smooth.Ch11ActualS3Stereo
open Smooth.Ch11ActualS3NativeTangent
open Smooth.Ch11ActualS3PrimitiveCoordinates
open Smooth.Ch11ActualS3RadialTwo
attribute [local instance] hopfProductCircleCharts hopfProductSphereCharts

local notation "I₃" => 𝓘(ℝ,X3)
local instance hopfZeroPrimitive_isManifold : IsManifold I₃ ∞ S3 :=
  actual_standard_s3_is_manifold_two_stereographic

structure HopfActualZeroSlicePrimitive (Ω : HopfProductNativeBilinearField) where
  α : NativeCotangentField
  native_smooth : ContMDiff I₃ (ModelWithCorners.prod I₃ (𝓘(ℝ, Cov))) ∞
    (actualS3NativeCovectorSection α)
  chart_smooth : ∀ (s : ℝ) (hs : s^2=1),
    ContDiff ℝ ∞ (actualS3NativeCovectorPullback α s hs)
  true_signed_exterior : ∀ (s : ℝ) (hs : s^2=1) (x u v : X3),
    fderiv ℝ (actualS3NativeCovectorPullback α s hs) x u v -
      fderiv ℝ (actualS3NativeCovectorPullback α s hs) x v u =
      hopfClockPullback Ω s hs (0,x) (0,u) (0,v)
  true_chart_covariance : ∀ (s : ℝ) (hs : s^2=1) (ht : (-s)^2=1) (x : X3), x ≠ 0 →
    actualS3NativeCovectorPullback α s hs x =
      (actualS3NativeCovectorPullback α (-s) ht (actualStereoSwitch s hs ht x)).comp
        (fderiv ℝ (actualStereoSwitch s hs ht : X3 → X3) x)

private theorem hopfNativeSliceCovectorOverlap
    (α : NativeCotangentField) (s : ℝ) (hs : s^2=1) (ht : (-s)^2=1) (x : X3) (hx : x ≠ 0) :
    actualS3NativeCovectorPullback α s hs x =
      (actualS3NativeCovectorPullback α (-s) ht (actualStereoSwitch s hs ht x)).comp
        (fderiv ℝ (actualStereoSwitch s hs ht : X3 → X3) x) := by
  let a := actualStereo s hs
  let b := actualStereo (-s) ht
  let p := a.symm x
  have hxT : x ∈ a.target := by simp only [a,actual_stereo_target,mem_univ]
  have hpa : p ∈ a.source := a.symm.map_source hxT
  have hpb : p ∈ b.source :=
    (actual_stereo_from_eq_opposite_pole_iff s hs ht x).not.mpr hx
  have hax : a p = x := a.right_inv hxT
  have hN := actual_s3_native_covector_pullback_at_covered_point α s hs p hpa
  have hS := actual_s3_native_covector_pullback_at_covered_point α (-s) ht p hpb
  have he := actual_stereo_overlap_native_tangent_equiv_chain s hs ht p hpa hpb
  change actualS3NativeCovectorPullback α s hs (a p) = _ at hN
  rw [hax] at hN
  change fderiv ℝ (actualStereoSwitch s hs ht : X3 → X3) (a p) = _ at he
  rw [hax] at he
  change actualS3NativeCovectorPullback α s hs x =
    (actualS3NativeCovectorPullback α (-s) ht (b p)).comp
      (fderiv ℝ (actualStereoSwitch s hs ht : X3 → X3) x)
  rw [hN,hS,he]
  apply ContinuousLinearMap.ext
  intro v
  let D₁ := actualStereoNativeTangentChart s hs p hpa
  let D₂ := actualStereoNativeTangentChart (-s) ht p hpb
  change α p (D₁.symm v) = α p (D₂.symm (D₂ (D₁.symm v)))
  rw [ContinuousLinearEquiv.symm_apply_apply]

theorem hopfActualZeroSlice_has_native_primitive (Ω : HopfProductNativeBilinearField)
    (hN : ContDiff ℝ ∞ (hopfClockPullback Ω 1 actualNorthSign))
    (hS : ContDiff ℝ ∞ (hopfClockPullback Ω (-1) actualSouthSign))
    (hk : HopfNativeFiberSkew Ω)
    (hcN : HopfClockSignedClosed (hopfClockPullback Ω 1 actualNorthSign))
    (hcS : HopfClockSignedClosed (hopfClockPullback Ω (-1) actualSouthSign)) :
    Nonempty (HopfActualZeroSlicePrimitive Ω) := by
  let η := hopfActualClockZeroNativeTwoForm Ω hN hS hk
  have hc := hopfActualClockZeroNativeTwoForm_closed Ω hN hS hk hcN hcS
  obtain ⟨α,hα,hcharts,_⟩ := (actual_s3_native_closed_two_iff_true_native_primitive η).1 hc
  refine ⟨⟨α,hα,fun s hs => (hcharts s hs).1, ?_, hopfNativeSliceCovectorOverlap α⟩⟩
  intro s hs x u v
  have he := congrArg (fun A : X3 → AltTwo => A x ![u,v]) (hcharts s hs).2
  rw [show actualNativeAltStereoPullback η.1 s hs =
      hopfClockZeroSpatialAlt (hopfClockPullback Ω s hs) from
    hopfActualClockZeroNativeTwoForm_chart Ω hN hS hk s hs] at he
  change actualCoordinateExterior (actualS3NativeCovectorPullback α s hs) x ![u,v] =
    hopfClockZeroSpatialAlt (hopfClockPullback Ω s hs) x ![u,v] at he
  rw [actual_coordinate_exterior_on_slots ((hcharts s hs).1.differentiable (by simp) x),
    hopfClockZeroSpatialAlt_slots (hopfClockPullback_skew Ω hk s hs)] at he
  exact he

#print axioms hopfActualZeroSlice_has_native_primitive

end CannasHarness.Ch17ActualHopf
