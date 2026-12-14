import CannasHarness.Chapter11ActualS3NativeReebContactLieCoefficients

/-! Actual manifold pullbacks of α and the same α∧dα in one real
local-motion germ. Both operator-valued derivatives are zero at the
identity germ when that motion has the same Reeb velocity. The input
is not assumed to be a group flow, and no all-time claim is made. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace CannasHarness.Smooth.Ch11ActualS3NativeTangent
open Ch11ActualS3Stereo Ch11ActualS3PrimitiveCoordinates Ch11ActualS3RadialTwo
open Ch11OriginalVolumeContraction
open Filter Set Function
open scoped Manifold ContDiff Topology

local notation "I₃" => 𝓘(ℝ, X)
local instance ch11ReebLocalPullbackLie_chartedSpace : ChartedSpace X S3 :=
  actualS3TwoChartedSpace
local instance ch11ReebLocalPullbackLie_isManifold : IsManifold I₃ ∞ S3 :=
  actual_standard_s3_is_manifold_two_stereographic

structure ActualS3LocalMotionWithInitialNativeVelocity
    (V : ActualS3NativeTangentField) (Φ : ℝ × S3 → S3)
    (s : ℝ) (hs : s^2 = 1) (p : S3) : Prop where
  chartC2 : ContDiffAt ℝ 2 (actualS3NativeLocalChartMotion Φ s hs) (0,(actualStereo s hs) p)
  initialIdentity : ∀ᶠ y in 𝓝 ((actualStereo s hs) p),
    Φ (0,(actualStereo s hs).symm y) = (actualStereo s hs).symm y
  motionRegular : ∀ᶠ t : ℝ in 𝓝 0,
    Φ (t,p) ∈ (actualStereo s hs).source ∧
      MDifferentiableAt I₃ I₃ (fun q : S3 => Φ (t,q)) p
  initialVelocity : ∀ᶠ y in 𝓝 ((actualStereo s hs) p),
    HasDerivAt (fun t : ℝ => actualS3NativeLocalChartMotion Φ s hs (t,y))
      (actualS3NativeVectorInTrueStereo V s hs y) 0

def actualS3NativeCovectorPullbackObservedAt (α : NativeCotangentField)
    (Φ : ℝ × S3 → S3) (s : ℝ) (hs : s^2 = 1)
    (p : S3) (hp : p ∈ (actualStereo s hs).source) (t : ℝ) : Cov :=
  (α (Φ (t,p))).comp
    ((mfderiv I₃ I₃ (fun q : S3 => Φ (t,q)) p).comp
      (actualStereoNativeTangentChart s hs p hp).symm.toContinuousLinearMap)

theorem actual_s3_native_covector_observed_pullback_eq_true_local_chart
    (α : NativeCotangentField) (Φ : ℝ × S3 → S3) (s : ℝ) (hs : s^2 = 1)
    (p : S3) (hp : p ∈ (actualStereo s hs).source) {t : ℝ}
    (hq : Φ (t,p) ∈ (actualStereo s hs).source)
    (hF : MDifferentiableAt I₃ I₃ (fun q : S3 => Φ (t,q)) p) :
    actualS3NativeCovectorPullbackObservedAt α Φ s hs p hp t =
      actualCoordinatePullOne (actualVolumeSlice3 (actualS3NativeLocalChartMotion Φ s hs) t)
        (actualS3NativeCovectorPullback α s hs) ((actualStereo s hs) p) := by
  let a := actualStereo s hs
  let q := Φ (t,p)
  have hAt : actualVolumeSlice3 (actualS3NativeLocalChartMotion Φ s hs) t (a p) = a q := by
    change a (Φ (t,a.symm (a p))) = a q
    rw [a.left_inv hp]
  rw [actualCoordinatePullOne,hAt,actual_s3_native_covector_pullback_at_covered_point α s hs q hq,
    actual_s3_local_chart_motion_spatial_fderiv Φ s hs p hp hq hF]
  let Dp := actualStereoNativeTangentChart s hs p hp
  let Dq := actualStereoNativeTangentChart s hs q hq
  let L := mfderiv I₃ I₃ (fun z : S3 => Φ (t,z)) p
  apply ContinuousLinearMap.ext
  intro u
  change α q (L (Dp.symm u)) = α q (Dq.symm (Dq (L (Dp.symm u))))
  rw [ContinuousLinearEquiv.symm_apply_apply]

theorem actual_s3_native_local_covector_pullback_derivative_is_true_lie_jet
    (α : NativeCotangentField) (hα : ActualS3NativeCovectorSmoothInTrueCharts α)
    (V : ActualS3NativeTangentField) (Φ : ℝ × S3 → S3)
    (s : ℝ) (hs : s^2 = 1) (p : S3) (hp : p ∈ (actualStereo s hs).source)
    (h : ActualS3LocalMotionWithInitialNativeVelocity V Φ s hs p) :
    HasDerivAt (actualS3NativeCovectorPullbackObservedAt α Φ s hs p hp)
      (actualCoordinateCovectorLieJet3 (actualS3NativeCovectorPullback α s hs)
        (actualS3NativeVectorInTrueStereo V s hs) ((actualStereo s hs) p)) 0 := by
  let a := actualStereo s hs
  let x := a p
  let Γ := actualS3NativeLocalChartMotion Φ s hs
  let A := actualS3NativeCovectorPullback α s hs
  let v := actualS3NativeVectorInTrueStereo V s hs
  have h0 : actualVolumeSlice3 Γ 0 =ᶠ[𝓝 x] id := by
    filter_upwards [h.initialIdentity] with y hy
    change a (Φ (0,a.symm y)) = y
    rw [hy]
    exact a.right_inv (by simp only [a,actual_stereo_target,mem_univ])
  have hline : ContinuousAt (fun y : X => ((0 : ℝ),y)) x :=
    (continuous_const.prodMk continuous_id).continuousAt
  have hNear : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ Γ (0,y) :=
    hline.eventually (actual_volume3_c2_germ_eventually_differentiable h.chartC2)
  have hV : actualZeroTimeGenerator3 Γ =ᶠ[𝓝 x] v := by
    filter_upwards [hNear,h.initialVelocity] with y hy hVy
    exact (actual_volume3_zero_time_velocity_of_differentiableAt hy).deriv.symm.trans hVy.deriv
  have hD := actual_coordinate_covector_pullback_derivative_from_true_local_germ A Γ v x
    ((hα s hs).differentiable (by simp) x) h.chartC2 h0 hV
  have hEq : actualS3NativeCovectorPullbackObservedAt α Φ s hs p hp =ᶠ[𝓝 (0 : ℝ)]
      fun t => actualCoordinatePullOne (actualVolumeSlice3 Γ t) A x := by
    filter_upwards [h.motionRegular] with t ht
    exact actual_s3_native_covector_observed_pullback_eq_true_local_chart α Φ s hs p hp ht.1 ht.2
  exact hD.congr_of_eventuallyEq hEq

theorem actual_s3_native_reeb_true_local_germ_both_pullbacks_stationary
    (α : NativeCotangentField) (B : ActualNativeAlternatingField 2)
    (hα : ActualS3NativeCovectorSmoothInTrueCharts α)
    (hB : ActualS3NativeCovectorHasTrueExterior α B)
    (R : ActualS3NativeTangentField) (hR : ActualS3NativeReebEquations α B R)
    (hRs : ActualS3NativeVectorSmoothInTrueCharts R)
    (hIns : actualS3NativeVolumeContraction (actualS3NativeWedgeOneTwo α B) R = B)
    (Φ : ℝ × S3 → S3) (s : ℝ) (hs : s^2 = 1)
    (p : S3) (hp : p ∈ (actualStereo s hs).source)
    (h : ActualS3LocalMotionWithInitialNativeVelocity R Φ s hs p) :
    HasDerivAt (actualS3NativeCovectorPullbackObservedAt α Φ s hs p hp) 0 0 ∧
      HasDerivAt (actualS3NativeVolumePullbackObservedAt (actualS3NativeWedgeOneTwo α B) Φ s hs p hp) 0 0 := by
  have hA := actual_s3_native_local_covector_pullback_derivative_is_true_lie_jet
    α hα R Φ s hs p hp h
  have hA0 := actual_s3_native_reeb_covector_lie_jet_zero α B hα hB R hR hRs s hs ((actualStereo s hs) p)
  have hM := actual_s3_native_local_pullback_derivative_is_exterior_contraction
    (actualS3NativeWedgeOneTwo α B) R
    (actual_s3_native_true_contact_wedge_smooth_without_auxiliary_volume α B hα hB) hRs
    Φ s hs p hp h.chartC2 h.initialIdentity h.motionRegular h.initialVelocity
  rw [actual_s3_native_reeb_contact_volume_contracted_exterior_zero α B hα hB R hRs hIns] at hM
  exact ⟨hA.congr_deriv hA0,hM⟩

#print axioms actual_s3_native_covector_observed_pullback_eq_true_local_chart
#print axioms actual_s3_native_local_covector_pullback_derivative_is_true_lie_jet
#print axioms actual_s3_native_reeb_true_local_germ_both_pullbacks_stationary

end CannasHarness.Smooth.Ch11ActualS3NativeTangent
