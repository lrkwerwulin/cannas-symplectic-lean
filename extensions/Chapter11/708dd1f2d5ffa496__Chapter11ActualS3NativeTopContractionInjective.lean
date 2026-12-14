import CannasHarness.Chapter11ActualS3NativeVolumeContraction

/-! On the true S³ tangent fibers a nonzero native top volume separates
vectors by left contraction. The proof recovers each signed coordinate
in either actual stereographic tangent frame, with the actual volume
coefficient, then transports back through the true tangent equivalence. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5200000

noncomputable section
namespace CannasHarness.Smooth.Ch11ActualS3NativeTangent
open Ch11ActualS3Stereo Ch11ActualS3PrimitiveCoordinates Ch11ActualS3RadialTwo
open Ch11OriginalVolumeContraction
open scoped Manifold ContDiff

local instance ch11NativeTopContractionInjective_chartedSpace : ChartedSpace X S3 := actualS3TwoChartedSpace
local instance ch11NativeTopContractionInjective_isManifold : IsManifold (𝓘(ℝ, X)) ∞ S3 :=
  actual_standard_s3_is_manifold_two_stereographic

def actualS3NativeTopContractionFrameValue
    (μ : ActualNativeAlternatingField 3) (s : ℝ) (hs : s^2 = 1)
    (p : S3) (hp : p ∈ (actualStereo s hs).source) (v : ActualS3Tangent p) (i : Fin 3) : ℝ :=
  let D := actualStereoNativeTangentChart s hs p hp
  μ p (Matrix.vecCons v (fun j => D.symm ((i.removeNth coordinateBasis3) j)))

theorem actual_s3_native_top_contraction_signed_frame_recovers_coordinate
    (μ : ActualNativeAlternatingField 3) (s : ℝ) (hs : s^2 = 1)
    (p : S3) (hp : p ∈ (actualStereo s hs).source) (v : ActualS3Tangent p) (i : Fin 3) :
    (-1 : ℝ)^i.val * actualS3NativeTopContractionFrameValue μ s hs p hp v i =
      actualNativeAltInStereoAtPoint μ s hs p hp coordinateBasis3 *
        (actualStereoNativeTangentChart s hs p hp v) i := by
  let D := actualStereoNativeTangentChart s hs p hp
  let Ω := actualNativeAltInStereoAtPoint μ s hs p hp
  let c := Ω coordinateBasis3
  let w := i.removeNth coordinateBasis3
  have hSlot : (fun j => D.symm (Matrix.vecCons (D v) w j)) =
      Matrix.vecCons v (fun j => D.symm (w j)) := by
    funext j
    cases j using Fin.cases with
    | zero => simp only [Matrix.cons_val_zero,ContinuousLinearEquiv.symm_apply_apply]
    | succ k => simp only [Matrix.cons_val_succ]
  have he : actualS3NativeTopContractionFrameValue μ s hs p hp v i = Ω (Matrix.vecCons (D v) w) := by
    change μ p (Matrix.vecCons v (fun j => D.symm (w j))) =
      μ p (fun j => D.symm (Matrix.vecCons (D v) w j))
    rw [hSlot]
  have hc : Ω = c • actualStandard3Volume :=
    actual_top3_form_eq_coefficient_times_standard_volume Ω
  have hω : Ω (Matrix.vecCons (D v) w) = c * actualStandard3Volume.curryLeft (D v) w :=
    congrArg (fun A : AltThree => A (Matrix.vecCons (D v) w)) hc
  rw [he,hω]
  change (-1 : ℝ)^i.val * (c * actualStandard3Volume.curryLeft (D v) w) = c * (D v) i
  calc
    _ = c * ((-1 : ℝ)^i.val * actualStandard3Volume.curryLeft (D v) w) := mul_left_comm _ _ _
    _ = _ := congrArg (fun r : ℝ => c * r) (actual_left_contraction3_signed_omitted_basis (D v) i)

theorem actual_s3_native_top_nonzero_has_nonzero_true_frame_coefficient
    (μ : ActualNativeAlternatingField 3) (s : ℝ) (hs : s^2 = 1)
    (p : S3) (hp : p ∈ (actualStereo s hs).source) (hμ : μ p ≠ 0) :
    actualNativeAltInStereoAtPoint μ s hs p hp coordinateBasis3 ≠ 0 := by
  let D := actualStereoNativeTangentChart s hs p hp
  let Ω := actualNativeAltInStereoAtPoint μ s hs p hp
  intro hz
  have hΩ : Ω = 0 := by
    calc
      Ω = Ω coordinateBasis3 • actualStandard3Volume :=
        actual_top3_form_eq_coefficient_times_standard_volume Ω
      _ = 0 := by
        change Ω coordinateBasis3 = 0 at hz
        rw [hz,zero_smul]
  apply hμ
  apply ContinuousAlternatingMap.ext
  intro u
  change μ p u = (0 : ℝ)
  have h := congrArg (fun A : AltThree => A (fun i => D (u i))) hΩ
  change μ p (fun i => D.symm (D (u i))) = (0 : ℝ) at h
  simpa only [ContinuousLinearEquiv.symm_apply_apply] using h

theorem actual_s3_native_top_left_slots_separate_tangent_vectors
    (μ : ActualNativeAlternatingField 3) (p : S3) (hμ : μ p ≠ 0)
    {u v : ActualS3Tangent p}
    (he : ∀ w : Fin 2 → ActualS3Tangent p,
      μ p (Matrix.vecCons u w) = μ p (Matrix.vecCons v w)) :
    u = v := by
  have solve (s : ℝ) (hs : s^2 = 1) (hp : p ∈ (actualStereo s hs).source) : u = v := by
    let D := actualStereoNativeTangentChart s hs p hp
    let c := actualNativeAltInStereoAtPoint μ s hs p hp coordinateBasis3
    have hc : c ≠ 0 :=
      actual_s3_native_top_nonzero_has_nonzero_true_frame_coefficient μ s hs p hp hμ
    apply D.injective
    funext i
    have hu := actual_s3_native_top_contraction_signed_frame_recovers_coordinate μ s hs p hp u i
    have hv := actual_s3_native_top_contraction_signed_frame_recovers_coordinate μ s hs p hp v i
    have hm : actualS3NativeTopContractionFrameValue μ s hs p hp u i =
        actualS3NativeTopContractionFrameValue μ s hs p hp v i :=
      he (fun j => D.symm ((i.removeNth coordinateBasis3) j))
    rw [hm] at hu
    exact mul_left_cancel₀ hc (hu.symm.trans hv)
  rcases actual_native_alt_chart_pair_covers_sphere p with h | h
  · exact solve 1 actualNorthSign h
  · exact solve (-1) actualSouthSign h

theorem actual_s3_native_nonzero_volume_contraction_injective
    (μ : ActualNativeAlternatingField 3) (hμ : ∀ p, μ p ≠ 0) :
    Function.Injective (actualS3NativeVolumeContraction μ) := by
  intro U V h
  funext p
  apply actual_s3_native_top_left_slots_separate_tangent_vectors μ p (hμ p)
  intro w
  have h' := congrArg (fun A : ActualNativeAlternatingField 2 => A p w) h
  exact h'

#print axioms actual_s3_native_top_contraction_signed_frame_recovers_coordinate
#print axioms actual_s3_native_top_nonzero_has_nonzero_true_frame_coefficient
#print axioms actual_s3_native_top_left_slots_separate_tangent_vectors
#print axioms actual_s3_native_nonzero_volume_contraction_injective
end CannasHarness.Smooth.Ch11ActualS3NativeTangent
