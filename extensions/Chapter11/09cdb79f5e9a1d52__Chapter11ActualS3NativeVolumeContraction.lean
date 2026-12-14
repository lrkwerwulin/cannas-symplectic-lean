import CannasHarness.Chapter11ActualS3NativeClosedTwoExactness
import CannasHarness.Chapter11OriginalVolume3PullbackJets

/-! Cannas p.65 b010 on the actual S³. A genuine tangent three-form
and tangent vector field are contracted before taking coordinates.
Their true stereographic pullbacks identify the exterior with the
already verified signed weighted divergence of those same fields.
The chart smoothness hypotheses refer to these literal pullbacks.
No global coordinate flow, or intrinsic Lie derivative, is assumed. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5100000

noncomputable section
namespace CannasHarness.Smooth.Ch11ActualS3NativeTangent
open Ch11ActualS3Stereo Ch11ActualS3PrimitiveCoordinates Ch11ActualS3RadialTwo
open Ch11OriginalVolumeContraction
open scoped Manifold ContDiff BigOperators

local instance ch11NativeVolumeContraction_chartedSpace : ChartedSpace X S3 := actualS3TwoChartedSpace
local instance ch11NativeVolumeContraction_isManifold : IsManifold (𝓘(ℝ, X)) ∞ S3 :=
  actual_standard_s3_is_manifold_two_stereographic
local notation "I₃" => 𝓘(ℝ, X)

abbrev ActualS3NativeTangentField := ∀ p : S3, ActualS3Tangent p

def actualS3NativeVectorInTrueStereo (V : ActualS3NativeTangentField)
    (s : ℝ) (hs : s^2 = 1) (x : X) : X :=
  let a := actualStereo s hs
  let hx : x ∈ a.target := by simp only [a, actual_stereo_target, Set.mem_univ]
  let p := a.symm x
  (actualStereoNativeTangentChart s hs p (a.symm.map_source hx)) (V p)

def actualS3NativeVolumeContraction (γ : ActualNativeAlternatingField 3)
    (V : ActualS3NativeTangentField) : ActualNativeAlternatingField 2 :=
  fun p =>
    { (γ p).toAlternatingMap.curryLeft (V p) with
      cont := by
        change Continuous (fun u : Fin 2 → ActualS3Tangent p => γ p (Matrix.vecCons (V p) u))
        apply (ContinuousAlternatingMap.coe_continuous (γ p)).comp
        apply continuous_pi
        intro i
        cases i using Fin.cases with
        | zero =>
            simpa only [Matrix.cons_val_zero] using
              (continuous_const : Continuous (fun _ : Fin 2 → ActualS3Tangent p => V p))
        | succ j =>
            simpa only [Matrix.cons_val_succ] using
              (continuous_apply j : Continuous (fun u : Fin 2 → ActualS3Tangent p => u j)) }

theorem actual_s3_native_contraction_is_true_left_slot (γ : ActualNativeAlternatingField 3)
    (V : ActualS3NativeTangentField) (p : S3) (u : Fin 2 → ActualS3Tangent p) :
    actualS3NativeVolumeContraction γ V p u = γ p (Matrix.vecCons (V p) u) :=
  rfl

theorem actual_s3_native_contraction_pulls_back_in_true_stereo
    (γ : ActualNativeAlternatingField 3) (V : ActualS3NativeTangentField)
    (s : ℝ) (hs : s^2 = 1) (x : X) :
    actualNativeAltStereoPullback (actualS3NativeVolumeContraction γ V) s hs x =
      (actualNativeAltStereoPullback γ s hs x).curryLeft (actualS3NativeVectorInTrueStereo V s hs x) := by
  let a := actualStereo s hs
  have hx : x ∈ a.target := by simp only [a, actual_stereo_target, Set.mem_univ]
  let p := a.symm x
  let D := actualStereoNativeTangentChart s hs p (a.symm.map_source hx)
  apply ContinuousAlternatingMap.ext
  intro u
  change γ p (Matrix.vecCons (V p) (fun i => D.symm (u i))) =
    γ p (fun i => D.symm (Matrix.vecCons (D (V p)) u i))
  apply congrArg (fun m : Fin 3 → ActualS3Tangent p => γ p m)
  funext i
  cases i using Fin.cases with
  | zero => simp only [Matrix.cons_val_zero, ContinuousLinearEquiv.symm_apply_apply]
  | succ j => simp only [Matrix.cons_val_succ]

def actualS3NativeVolumeCoefficient (γ : ActualNativeAlternatingField 3)
    (s : ℝ) (hs : s^2 = 1) (x : X) : ℝ :=
  actualNativeAltStereoPullback γ s hs x coordinateBasis3

theorem actual_s3_native_contraction_has_true_weighted_chart
    (γ : ActualNativeAlternatingField 3) (V : ActualS3NativeTangentField)
    (s : ℝ) (hs : s^2 = 1) :
    actualNativeAltStereoPullback (actualS3NativeVolumeContraction γ V) s hs =
      actualContractedVolume3 (actualS3NativeVolumeCoefficient γ s hs) (actualS3NativeVectorInTrueStereo V s hs) := by
  funext x
  rw [actual_s3_native_contraction_pulls_back_in_true_stereo,
    actual_contract_is_left_insertion_into_given_volume]
  change (actualNativeAltStereoPullback γ s hs x).curryLeft (actualS3NativeVectorInTrueStereo V s hs x) =
    (actualS3NativeVolumeCoefficient γ s hs x • actualStandard3Volume).curryLeft
      (actualS3NativeVectorInTrueStereo V s hs x)
  exact congrArg (fun A : AltThree => A.curryLeft (actualS3NativeVectorInTrueStereo V s hs x))
    (actual_top3_form_eq_coefficient_times_standard_volume (actualNativeAltStereoPullback γ s hs x))

abbrev ActualS3NativeVolumeSmoothInTrueCharts (γ : ActualNativeAlternatingField 3) :=
  ∀ (s : ℝ) (hs : s^2 = 1), ContDiff ℝ ∞ (actualNativeAltStereoPullback γ s hs)

abbrev ActualS3NativeVectorSmoothInTrueCharts (V : ActualS3NativeTangentField) :=
  ∀ (s : ℝ) (hs : s^2 = 1), ContDiff ℝ ∞ (actualS3NativeVectorInTrueStereo V s hs)

theorem actual_s3_native_volume_coefficient_smooth {γ : ActualNativeAlternatingField 3}
    (hγ : ActualS3NativeVolumeSmoothInTrueCharts γ) (s : ℝ) (hs : s^2 = 1) :
    ContDiff ℝ ∞ (actualS3NativeVolumeCoefficient γ s hs) := by
  let L : AltThree →ₗ[ℝ] ℝ :=
    { toFun := fun A => A coordinateBasis3
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let Lc : AltThree →L[ℝ] ℝ := L.mkContinuous (∏ i : Fin 3, ‖coordinateBasis3 i‖) (fun A => by
    change ‖A coordinateBasis3‖ ≤ (∏ i : Fin 3, ‖coordinateBasis3 i‖) * ‖A‖
    rw [mul_comm]
    exact A.le_opNorm coordinateBasis3)
  exact Lc.contDiff.comp (hγ s hs)

theorem actual_s3_native_contraction_true_chart_is_smooth
    {γ : ActualNativeAlternatingField 3} {V : ActualS3NativeTangentField}
    (hγ : ActualS3NativeVolumeSmoothInTrueCharts γ) (hV : ActualS3NativeVectorSmoothInTrueCharts V)
    (s : ℝ) (hs : s^2 = 1) :
    ContDiff ℝ ∞ (actualNativeAltStereoPullback (actualS3NativeVolumeContraction γ V) s hs) := by
  let L : AltThree →L[ℝ] (X →L[ℝ] AltTwo) :=
    (ContinuousAlternatingMap.curryLeftLI (𝕜 := ℝ) (E := X) (F := ℝ) (n := 2)).toContinuousLinearMap
  have hL : ContDiff ℝ ∞ (fun A : AltThree => L A) :=
    ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := AltThree) (F := X →L[ℝ] AltTwo) L
  have hA : ContDiff ℝ ∞ (fun x => L (actualNativeAltStereoPullback γ s hs x)) :=
    hL.comp (hγ s hs)
  have ht : ContDiff ℝ ∞ (fun x =>
      L (actualNativeAltStereoPullback γ s hs x) (actualS3NativeVectorInTrueStereo V s hs x)) :=
    hA.clm_apply (hV s hs)
  have he : actualNativeAltStereoPullback (actualS3NativeVolumeContraction γ V) s hs =
      (fun x => L (actualNativeAltStereoPullback γ s hs x) (actualS3NativeVectorInTrueStereo V s hs x)) :=
    funext fun x => actual_s3_native_contraction_pulls_back_in_true_stereo γ V s hs x
  rwa [he]

def actualS3NativeSmoothVolumeContraction
    (γ : ActualNativeAlternatingField 3) (V : ActualS3NativeTangentField)
    (hγ : ActualS3NativeVolumeSmoothInTrueCharts γ) (hV : ActualS3NativeVectorSmoothInTrueCharts V) :
    ActualS3SmoothNativeTwoForm :=
  ⟨actualS3NativeVolumeContraction γ V,
    (actual_s3_native_alt_two_smooth_iff_both_literal_atlas_pullbacks
      (actualS3NativeVolumeContraction γ V)).2
      ⟨actual_s3_native_contraction_true_chart_is_smooth hγ hV 1 actualNorthSign,
        actual_s3_native_contraction_true_chart_is_smooth hγ hV (-1) actualSouthSign⟩⟩

theorem actual_s3_native_exterior_contraction_is_true_weighted_divergence
    {γ : ActualNativeAlternatingField 3} {V : ActualS3NativeTangentField}
    (hγ : ActualS3NativeVolumeSmoothInTrueCharts γ) (hV : ActualS3NativeVectorSmoothInTrueCharts V)
    (s : ℝ) (hs : s^2 = 1) (x : X) :
    actualNativeAltStereoPullback
        (actualS3NativeExteriorTwo (actualS3NativeSmoothVolumeContraction γ V hγ hV)) s hs x =
      actualWeightedDivergence3 (actualS3NativeVolumeCoefficient γ s hs)
        (actualS3NativeVectorInTrueStereo V s hs) x • actualStandard3Volume := by
  let η := actualS3NativeSmoothVolumeContraction γ V hγ hV
  have h := congrFun (actual_s3_native_exterior_two_recovers_any_true_chart η s hs) x
  change actualNativeAltStereoPullback (actualS3NativeExteriorTwo η) s hs x = _
  rw [h]
  change actualCoordinateExteriorTwo
    (actualNativeAltStereoPullback (actualS3NativeVolumeContraction γ V) s hs) x = _
  rw [actual_s3_native_contraction_has_true_weighted_chart]
  exact actual_contract_exterior_is_true_top_form_divergence _ _ x
    (((actual_s3_native_volume_coefficient_smooth hγ s hs).smul (hV s hs)).differentiable (by simp) x)

theorem actual_s3_native_contraction_closed_iff_true_weighted_divergence_zero
    {γ : ActualNativeAlternatingField 3} {V : ActualS3NativeTangentField}
    (hγ : ActualS3NativeVolumeSmoothInTrueCharts γ) (hV : ActualS3NativeVectorSmoothInTrueCharts V) :
    actualS3NativeExteriorTwo (actualS3NativeSmoothVolumeContraction γ V hγ hV) = 0 ↔
      ∀ (s : ℝ) (hs : s^2 = 1) (x : X),
        actualWeightedDivergence3 (actualS3NativeVolumeCoefficient γ s hs)
          (actualS3NativeVectorInTrueStereo V s hs) x = 0 := by
  rw [actual_s3_native_exterior_two_vanishes_iff_actual_chart_closure]
  have hiff (s : ℝ) (hs : s^2 = 1) (x : X) :
      actualCoordinateExteriorTwo
          (actualNativeAltStereoPullback (actualS3NativeVolumeContraction γ V) s hs) x = 0 ↔
        actualWeightedDivergence3 (actualS3NativeVolumeCoefficient γ s hs)
          (actualS3NativeVectorInTrueStereo V s hs) x = 0 := by
    rw [actual_s3_native_contraction_has_true_weighted_chart]
    exact actual_contracted_volume_closed_at_iff_weighted_divergence_zero _ _ x
      (((actual_s3_native_volume_coefficient_smooth hγ s hs).smul (hV s hs)).differentiable (by simp) x)
  exact ⟨fun h s hs x => (hiff s hs x).1 (h s hs x),
    fun h s hs x => (hiff s hs x).2 (h s hs x)⟩

theorem actual_s3_native_divergence_free_contraction_has_true_covector_primitive
    {γ : ActualNativeAlternatingField 3} {V : ActualS3NativeTangentField}
    (hγ : ActualS3NativeVolumeSmoothInTrueCharts γ) (hV : ActualS3NativeVectorSmoothInTrueCharts V)
    (h : ∀ (s : ℝ) (hs : s^2 = 1) (x : X),
      actualWeightedDivergence3 (actualS3NativeVolumeCoefficient γ s hs)
        (actualS3NativeVectorInTrueStereo V s hs) x = 0) :
    ∃ α : NativeCotangentField,
      ContMDiff I₃ (ModelWithCorners.prod I₃ (𝓘(ℝ, Cov))) ∞ (actualS3NativeCovectorSection α) ∧
      actualS3NativeVolumeContraction γ V = actualNativeAltFieldFromCharts
        (actualCoordinateExterior (actualS3NativeCovectorPullback α 1 actualNorthSign))
        (actualCoordinateExterior (actualS3NativeCovectorPullback α (-1) actualSouthSign)) := by
  let η := actualS3NativeSmoothVolumeContraction γ V hγ hV
  have hz : actualS3NativeExteriorTwo η = 0 :=
    (actual_s3_native_contraction_closed_iff_true_weighted_divergence_zero hγ hV).2 h
  obtain ⟨α, hα, _, hsame⟩ := (actual_s3_native_closed_two_iff_true_native_primitive η).1 hz
  exact ⟨α, hα, hsame⟩

#print axioms actual_s3_native_contraction_is_true_left_slot
#print axioms actual_s3_native_contraction_pulls_back_in_true_stereo
#print axioms actual_s3_native_contraction_has_true_weighted_chart
#print axioms actual_s3_native_volume_coefficient_smooth
#print axioms actual_s3_native_contraction_true_chart_is_smooth
#print axioms actual_s3_native_exterior_contraction_is_true_weighted_divergence
#print axioms actual_s3_native_contraction_closed_iff_true_weighted_divergence_zero
#print axioms actual_s3_native_divergence_free_contraction_has_true_covector_primitive
end CannasHarness.Smooth.Ch11ActualS3NativeTangent
