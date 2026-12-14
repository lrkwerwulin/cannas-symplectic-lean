import CannasHarness.Chapter11ActualS3NativeVolumeContraction
import CannasHarness.Chapter11OriginalVolume3LocalPullbackGerm

/-! A true local chart motion on the original S³. The volume pullback
being differentiated uses the actual manifold derivative of the supplied
motion; the chart C² and source conditions are germs on honest two-sided
neighborhoods. It has as derivative the true chart of the one native
three-form d₂(ι_V γ). No global chart flow or existence of a local motion
is claimed. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5700000

noncomputable section
namespace CannasHarness.Smooth.Ch11ActualS3NativeTangent
open Ch11ActualS3Stereo Ch11ActualS3PrimitiveCoordinates Ch11ActualS3RadialTwo
open Ch11OriginalVolumeContraction
open Filter Set Function
open scoped Manifold ContDiff Topology

local instance ch11NativeVolumePullbackGerm_chartedSpace : ChartedSpace X S3 := actualS3TwoChartedSpace
local instance ch11NativeVolumePullbackGerm_isManifold : IsManifold (𝓘(ℝ, X)) ∞ S3 :=
  actual_standard_s3_is_manifold_two_stereographic
local notation "I₃" => 𝓘(ℝ, X)

def actualS3NativeLocalChartMotion (Φ : ℝ × S3 → S3) (s : ℝ) (hs : s^2 = 1) (z : TimeSpace3) : X :=
  (actualStereo s hs) (Φ (z.1, (actualStereo s hs).symm z.2))

def actualS3NativeVolumePullbackObservedAt (γ : ActualNativeAlternatingField 3)
    (Φ : ℝ × S3 → S3) (s : ℝ) (hs : s^2 = 1)
    (p : S3) (hp : p ∈ (actualStereo s hs).source) (t : ℝ) : AltThree :=
  (γ (Φ (t,p))).compContinuousLinearMap
    ((mfderiv I₃ I₃ (fun q : S3 => Φ (t,q)) p).comp
      (actualStereoNativeTangentChart s hs p hp).symm.toContinuousLinearMap)

theorem actual_s3_local_chart_motion_spatial_fderiv
    (Φ : ℝ × S3 → S3) (s : ℝ) (hs : s^2 = 1)
    (p : S3) (hp : p ∈ (actualStereo s hs).source) {t : ℝ}
    (hq : Φ (t,p) ∈ (actualStereo s hs).source)
    (hF : MDifferentiableAt I₃ I₃ (fun q : S3 => Φ (t,q)) p) :
    fderiv ℝ (actualVolumeSlice3 (actualS3NativeLocalChartMotion Φ s hs) t) ((actualStereo s hs) p) =
      (actualStereoNativeTangentChart s hs (Φ (t,p)) hq).toContinuousLinearMap.comp
        ((mfderiv I₃ I₃ (fun q : S3 => Φ (t,q)) p).comp
          (actualStereoNativeTangentChart s hs p hp).symm.toContinuousLinearMap) := by
  let a := actualStereo s hs
  let F := fun q : S3 => Φ (t,q)
  have he : a.symm (a p) = p := a.left_inv hp
  have hs' : MDifferentiableAt I₃ I₃ (a.symm : X → S3) (a p) :=
    (actual_stereo_is_genuine_manifold_chart s hs).mdifferentiableAt_symm (a.map_source hp)
  have ha' : MDifferentiableAt I₃ I₃ (a : S3 → X) (F p) :=
    (actual_stereo_is_genuine_manifold_chart s hs).mdifferentiableAt hq
  have hW := mfderiv_comp_of_eq (I := I₃) (I' := I₃) (I'' := I₃) hF hs' he
  rw [he] at hW
  have hW' : mfderiv I₃ I₃ (F ∘ (a.symm : X → S3)) (a p) =
      (mfderiv I₃ I₃ F p).comp (mfderiv I₃ I₃ (a.symm : X → S3) (a p)) := hW
  have hm : MDifferentiableAt I₃ I₃ (F ∘ (a.symm : X → S3)) (a p) :=
    hF.comp_of_eq (a p) hs' he
  have hc := mfderiv_comp_of_eq (I := I₃) (I' := I₃) (I'' := I₃) ha' hm (congrArg F he)
  rw [mfderiv_eq_fderiv] at hc
  change fderiv ℝ (fun y => a (F (a.symm y))) (a p) =
    (mfderiv I₃ I₃ (a : S3 → X) (F (a.symm (a p)))).comp
      (mfderiv I₃ I₃ (F ∘ (a.symm : X → S3)) (a p)) at hc
  rw [he,hW'] at hc
  apply ContinuousLinearMap.ext
  intro w
  exact congrArg (fun L : X →L[ℝ] X => L w) hc

theorem actual_s3_native_observed_pullback_eq_true_local_chart
    (γ : ActualNativeAlternatingField 3) (Φ : ℝ × S3 → S3)
    (s : ℝ) (hs : s^2 = 1) (p : S3) (hp : p ∈ (actualStereo s hs).source) {t : ℝ}
    (hq : Φ (t,p) ∈ (actualStereo s hs).source)
    (hF : MDifferentiableAt I₃ I₃ (fun q : S3 => Φ (t,q)) p) :
    actualS3NativeVolumePullbackObservedAt γ Φ s hs p hp t =
      actualPullbackVolume3 (actualS3NativeVolumeCoefficient γ s hs)
        (actualVolumeSlice3 (actualS3NativeLocalChartMotion Φ s hs)) t ((actualStereo s hs) p) := by
  let a := actualStereo s hs
  let q := Φ (t,p)
  have hAt : actualVolumeSlice3 (actualS3NativeLocalChartMotion Φ s hs) t (a p) = a q := by
    change a (Φ (t,a.symm (a p))) = a q
    rw [a.left_inv hp]
  have hβ : actualVolume3 (actualS3NativeVolumeCoefficient γ s hs) (a q) =
      actualNativeAltStereoPullback γ s hs (a q) :=
    (actual_top3_form_eq_coefficient_times_standard_volume (actualNativeAltStereoPullback γ s hs (a q))).symm
  rw [actualPullbackVolume3,hAt,hβ,actual_native_alt_stereo_pullback_at_covered_point γ s hs q hq,
    actual_s3_local_chart_motion_spatial_fderiv Φ s hs p hp hq hF]
  let Dp := actualStereoNativeTangentChart s hs p hp
  let Dq := actualStereoNativeTangentChart s hs q hq
  let L := mfderiv I₃ I₃ (fun z : S3 => Φ (t,z)) p
  apply ContinuousAlternatingMap.ext
  intro u
  change γ q (fun i => L (Dp.symm (u i))) =
    γ q (fun i => Dq.symm (Dq (L (Dp.symm (u i)))))
  apply congrArg (fun m : Fin 3 → ActualS3Tangent q => γ q m)
  funext i
  rw [ContinuousLinearEquiv.symm_apply_apply]

theorem actual_s3_native_local_pullback_derivative_is_exterior_contraction
    (γ : ActualNativeAlternatingField 3) (V : ActualS3NativeTangentField)
    (hγ : ActualS3NativeVolumeSmoothInTrueCharts γ) (hV : ActualS3NativeVectorSmoothInTrueCharts V)
    (Φ : ℝ × S3 → S3) (s : ℝ) (hs : s^2 = 1) (p : S3) (hp : p ∈ (actualStereo s hs).source)
    (hΓ : ContDiffAt ℝ 2 (actualS3NativeLocalChartMotion Φ s hs) (0,(actualStereo s hs) p))
    (h0 : ∀ᶠ y in 𝓝 ((actualStereo s hs) p),
      Φ (0,(actualStereo s hs).symm y) = (actualStereo s hs).symm y)
    (hMotion : ∀ᶠ t : ℝ in 𝓝 0,
      Φ (t,p) ∈ (actualStereo s hs).source ∧
      MDifferentiableAt I₃ I₃ (fun q : S3 => Φ (t,q)) p)
    (hVelocity : ∀ᶠ y in 𝓝 ((actualStereo s hs) p),
      HasDerivAt (fun t : ℝ => actualS3NativeLocalChartMotion Φ s hs (t,y))
        (actualS3NativeVectorInTrueStereo V s hs y) 0) :
    HasDerivAt (actualS3NativeVolumePullbackObservedAt γ Φ s hs p hp)
      (actualNativeAltStereoPullback
        (actualS3NativeExteriorTwo (actualS3NativeSmoothVolumeContraction γ V hγ hV))
        s hs ((actualStereo s hs) p)) 0 := by
  let a := actualStereo s hs
  let x := a p
  let Γ := actualS3NativeLocalChartMotion Φ s hs
  let g := actualS3NativeVolumeCoefficient γ s hs
  let v := actualS3NativeVectorInTrueStereo V s hs
  have h0' : actualVolumeSlice3 Γ 0 =ᶠ[𝓝 x] id := by
    filter_upwards [h0] with y hy
    change a (Φ (0,a.symm y)) = y
    rw [hy]
    exact a.right_inv (by simp only [a,actual_stereo_target,mem_univ])
  have hline : ContinuousAt (fun y : X => ((0 : ℝ),y)) x :=
    (continuous_const.prodMk continuous_id).continuousAt
  have hΓnear : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ Γ (0,y) :=
    hline.eventually (actual_volume3_c2_germ_eventually_differentiable hΓ)
  have hv' : actualZeroTimeGenerator3 Γ =ᶠ[𝓝 x] v := by
    filter_upwards [hΓnear,hVelocity] with y hy hVy
    exact (actual_volume3_zero_time_velocity_of_differentiableAt hy).deriv.symm.trans hVy.deriv
  have hg : ContDiff ℝ ∞ g := actual_s3_native_volume_coefficient_smooth hγ s hs
  have hd := actual_volume3_pullback_derivative_from_true_local_germ g Γ v x
    (hg.differentiable (by simp) x) hΓ h0' hv'
  have hEq : actualS3NativeVolumePullbackObservedAt γ Φ s hs p hp =ᶠ[𝓝 (0:ℝ)]
      fun t => actualPullbackVolume3 g (actualVolumeSlice3 Γ) t x := by
    filter_upwards [hMotion] with t ht
    exact actual_s3_native_observed_pullback_eq_true_local_chart γ Φ s hs p hp ht.1 ht.2
  have hResult : actualContractedVolume3Exterior g v x =
      actualNativeAltStereoPullback
        (actualS3NativeExteriorTwo (actualS3NativeSmoothVolumeContraction γ V hγ hV)) s hs x := by
    rw [actual_s3_native_exterior_contraction_is_true_weighted_divergence hγ hV s hs x]
    exact actual_contract_exterior_is_true_top_form_divergence g v x
      ((hg.smul (hV s hs)).differentiable (by simp) x)
  exact (hd.congr_of_eventuallyEq hEq).congr_deriv hResult

#print axioms actual_s3_local_chart_motion_spatial_fderiv
#print axioms actual_s3_native_observed_pullback_eq_true_local_chart
#print axioms actual_s3_native_local_pullback_derivative_is_exterior_contraction
end CannasHarness.Smooth.Ch11ActualS3NativeTangent
