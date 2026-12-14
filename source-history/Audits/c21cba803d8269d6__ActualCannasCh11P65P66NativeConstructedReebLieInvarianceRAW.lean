import CannasHarness.Chapter11ActualS3NativeConstructedReebLieInvariance

/-! Exact original carrier checks for the actual Lie jets and the
actual composed differential of the realized first-order motion. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

noncomputable section
open scoped Manifold ContDiff BigOperators
open CannasHarness.Smooth
open Ch11ActualS3Stereo Ch11ActualS3PrimitiveCoordinates Ch11ActualS3RadialTwo
open Ch11ActualS3NativeTangent Ch11OriginalVolumeContraction
local notation "I₃" => 𝓘(ℝ, X)

local instance ch11ConstructedReebLieRaw_chartedSpace : ChartedSpace X S3 := actualS3TwoChartedSpace
local instance ch11ConstructedReebLieRaw_isManifold : IsManifold I₃ ∞ S3 :=
  actual_standard_s3_is_manifold_two_stereographic

theorem auditActualNativeS3ReebSignedLieJets
    (a : NativeCotangentField) (b : ActualNativeAlternatingField 2)
    (ha : ActualS3NativeCovectorSmoothInTrueCharts a)
    (hb : ActualS3NativeCovectorHasTrueExterior a b)
    (hv : ∀ p, actualS3NativeWedgeOneTwo a b p ≠ 0)
    (s : ℝ) (hs : s^2 = 1) (x : X) :
    let A := actualS3NativeCovectorPullback a s hs
    let R := actualS3NativeVectorInTrueStereo (actualS3NativeReebFromContactVolume a b hv) s hs
    let g := actualS3NativeVolumeCoefficient (actualS3NativeWedgeOneTwo a b) s hs
    (fderiv ℝ A x (R x) + (A x).comp (fderiv ℝ R x) = 0) ∧
      (∑ j : Fin 3, (fderiv ℝ (fun y => g y • R y) x (coordinateBasis3 j)) j) = 0 :=
  actual_s3_native_constructed_reeb_both_lie_jets_zero a b ha hb hv s hs x

theorem auditActualNativeS3SameMotionTwoLiteralTangentPullbacks
    (a : NativeCotangentField) (b : ActualNativeAlternatingField 2)
    (ha : ActualS3NativeCovectorSmoothInTrueCharts a)
    (hb : ActualS3NativeCovectorHasTrueExterior a b)
    (hv : ∀ p, actualS3NativeWedgeOneTwo a b p ≠ 0)
    (s : ℝ) (hs : s^2 = 1) (p : S3) (hp : p ∈ (actualStereo s hs).source) :
    let φ := actualS3NativeFirstOrderChartMotion (actualS3NativeReebFromContactVolume a b hv) s hs
    let D := actualStereoNativeTangentChart s hs p hp
    let Q := fun t : ℝ => (mfderiv I₃ I₃ (fun q => φ (t,q)) p).comp D.symm.toContinuousLinearMap
    HasDerivAt (fun t : ℝ => (a (φ (t,p))).comp (Q t)) (0 : Cov) 0 ∧
      HasDerivAt (fun t : ℝ => (actualS3NativeWedgeOneTwo a b (φ (t,p))).compContinuousLinearMap (Q t))
        (0 : AltThree) 0 :=
  actual_s3_native_constructed_reeb_first_order_chart_motion_realizes_zero_variations a b ha hb hv s hs p hp

#print axioms auditActualNativeS3ReebSignedLieJets
#print axioms auditActualNativeS3SameMotionTwoLiteralTangentPullbacks
