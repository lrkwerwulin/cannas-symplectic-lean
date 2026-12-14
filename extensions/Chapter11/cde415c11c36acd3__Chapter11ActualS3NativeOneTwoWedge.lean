import CannasHarness.Chapter11ActualS3NativeVolumeContraction
import CannasHarness.Chapter11OriginalP66OneFormCoefficientAlgebra

/-! The actual native one-form / two-form wedge on the original S³.
The finite signed sum is algebraically alternating and continuously
defined on the true tangent fibers without putting a norm on them.
In every true chart it is the original coordinate wedge. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5300000

noncomputable section
namespace CannasHarness.Smooth.Ch11ActualS3NativeTangent
open Ch11ActualS3Stereo Ch11ActualS3PrimitiveCoordinates Ch11ActualS3RadialTwo
open Ch11OriginalVolumeContraction Ch11OriginalPositiveCoordinate
open scoped Manifold ContDiff BigOperators

local instance ch11NativeOneTwoWedge_chartedSpace : ChartedSpace X S3 := actualS3TwoChartedSpace
local instance ch11NativeOneTwoWedge_isManifold : IsManifold (𝓘(ℝ, X)) ∞ S3 :=
  actual_standard_s3_is_manifold_two_stereographic

def actualTopologicalWedgeOneTwo {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    (l : E →L[ℝ] ℝ) (B : E [⋀^Fin 2]→L[ℝ] ℝ) : E [⋀^Fin 3]→L[ℝ] ℝ := by
  let L : E →ₗ[ℝ] E [⋀^Fin 2]→ₗ[ℝ] ℝ := l.toLinearMap.smulRight B.toAlternatingMap
  refine { AlternatingMap.alternatizeUncurryFin L with cont := ?_ }
  change Continuous (fun u : Fin 3 → E => AlternatingMap.alternatizeUncurryFin L u)
  simp_rw [AlternatingMap.alternatizeUncurryFin_apply]
  refine continuous_finsetSum _ fun i _ => ?_
  have hl : Continuous (fun u : Fin 3 → E => l (u i)) :=
    l.continuous.comp (continuous_apply i)
  have hO : Continuous (fun u : Fin 3 → E => i.removeNth u) :=
    continuous_pi fun j => continuous_apply (i.succAbove j)
  have hB : Continuous (fun u : Fin 3 → E => B (i.removeNth u)) :=
    (ContinuousAlternatingMap.coe_continuous B).comp hO
  change Continuous (fun u : Fin 3 → E => (-1 : ℤ)^i.val • (l (u i) * B (i.removeNth u)))
  exact (hl.mul hB).const_smul _

theorem actual_topological_wedge_one_two_omitted_slots
    {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    (l : E →L[ℝ] ℝ) (B : E [⋀^Fin 2]→L[ℝ] ℝ) (u : Fin 3 → E) :
    actualTopologicalWedgeOneTwo l B u =
      ∑ i : Fin 3, (-1 : ℤ)^i.val • (l (u i) * B (i.removeNth u)) := by
  change AlternatingMap.alternatizeUncurryFin (l.toLinearMap.smulRight B.toAlternatingMap) u = _
  rw [AlternatingMap.alternatizeUncurryFin_apply]
  rfl

theorem actual_topological_wedge_one_two_matches_true_model
    {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    (l : E →L[ℝ] ℝ) (B : E [⋀^Fin 2]→L[ℝ] ℝ) (D : X →L[ℝ] E) (u : Fin 3 → X) :
    actualTopologicalWedgeOneTwo l B (fun i => D (u i)) =
      actualWedgeOneTwo3 (l.comp D) (B.compContinuousLinearMap D) u := by
  rw [actual_topological_wedge_one_two_omitted_slots,actualWedgeOneTwo3,
    ContinuousAlternatingMap.alternatizeUncurryFin_apply]
  rfl

def actualS3NativeWedgeOneTwo (α : NativeCotangentField)
    (B : ActualNativeAlternatingField 2) : ActualNativeAlternatingField 3 :=
  fun p => actualTopologicalWedgeOneTwo (α p) (B p)

theorem actual_s3_native_wedge_one_two_true_chart (α : NativeCotangentField)
    (B : ActualNativeAlternatingField 2) (s : ℝ) (hs : s^2 = 1) (x : X) :
    actualNativeAltStereoPullback (actualS3NativeWedgeOneTwo α B) s hs x =
      actualWedgeOneTwo3 (actualS3NativeCovectorPullback α s hs x) (actualNativeAltStereoPullback B s hs x) := by
  let a := actualStereo s hs
  have hx : x ∈ a.target := by simp only [a,actual_stereo_target,Set.mem_univ]
  let p := a.symm x
  let D := actualStereoNativeTangentChart s hs p (a.symm.map_source hx)
  apply ContinuousAlternatingMap.ext
  intro u
  exact actual_topological_wedge_one_two_matches_true_model (α p) (B p) D.symm.toContinuousLinearMap u

theorem actual_s3_native_speed_is_true_chart_evaluation
    (α : NativeCotangentField) (V : ActualS3NativeTangentField)
    (s : ℝ) (hs : s^2 = 1) (x : X) :
    actualS3NativeCovectorPullback α s hs x (actualS3NativeVectorInTrueStereo V s hs x) =
      α ((actualStereo s hs).symm x) (V ((actualStereo s hs).symm x)) := by
  let a := actualStereo s hs
  have hx : x ∈ a.target := by simp only [a,actual_stereo_target,Set.mem_univ]
  let p := a.symm x
  let D := actualStereoNativeTangentChart s hs p (a.symm.map_source hx)
  change α p (D.symm (D (V p))) = α p (V p)
  rw [ContinuousLinearEquiv.symm_apply_apply]

theorem actual_s3_native_wedge_true_contraction_weighted_chart
    (α : NativeCotangentField) (γ : ActualNativeAlternatingField 3) (V : ActualS3NativeTangentField)
    (s : ℝ) (hs : s^2 = 1) (x : X) :
    actualNativeAltStereoPullback (actualS3NativeWedgeOneTwo α (actualS3NativeVolumeContraction γ V)) s hs x =
      (actualS3NativeCovectorPullback α s hs x (actualS3NativeVectorInTrueStereo V s hs x)) •
        actualNativeAltStereoPullback γ s hs x := by
  let l := actualS3NativeCovectorPullback α s hs x
  let v := actualS3NativeVectorInTrueStereo V s hs
  let g := actualS3NativeVolumeCoefficient γ s hs
  rw [actual_s3_native_wedge_one_two_true_chart,actual_s3_native_contraction_has_true_weighted_chart]
  change actualWedgeOneTwo3 l (actualStandard3Volume.curryLeft (g x • v x)) =
    l (v x) • actualNativeAltStereoPullback γ s hs x
  have hγ : actualNativeAltStereoPullback γ s hs x = g x • actualStandard3Volume :=
    actual_top3_form_eq_coefficient_times_standard_volume _
  rw [actual_wedge_with_true_left_contraction_volume3,hγ]
  simp only [map_smul,smul_eq_mul,smul_smul,mul_comm (g x) (l (v x))]

theorem actual_s3_native_wedge_true_contraction_is_speed_times_volume
    (α : NativeCotangentField) (γ : ActualNativeAlternatingField 3) (V : ActualS3NativeTangentField) :
    actualS3NativeWedgeOneTwo α (actualS3NativeVolumeContraction γ V) =
      fun p => (α p (V p)) • γ p := by
  let A := actualS3NativeWedgeOneTwo α (actualS3NativeVolumeContraction γ V)
  let C : ActualNativeAlternatingField 3 := fun p => (α p (V p)) • γ p
  have h (s : ℝ) (hs : s^2 = 1) :
      actualNativeAltStereoPullback A s hs = actualNativeAltStereoPullback C s hs := by
    funext x
    change actualNativeAltStereoPullback (actualS3NativeWedgeOneTwo α
      (actualS3NativeVolumeContraction γ V)) s hs x = _
    rw [actual_s3_native_wedge_true_contraction_weighted_chart,
      actual_s3_native_speed_is_true_chart_evaluation]
    apply ContinuousAlternatingMap.ext
    intro u
    rfl
  obtain ⟨_,_,hU⟩ := actual_native_alt_field_unique_from_agreeing_stereo_data
    (actual_native_alt_pullbacks_always_agree_across_true_sphere A)
  exact (hU A ⟨rfl,rfl⟩).trans (hU C ⟨(h 1 actualNorthSign).symm,(h (-1) actualSouthSign).symm⟩).symm

#print axioms actual_topological_wedge_one_two_omitted_slots
#print axioms actual_topological_wedge_one_two_matches_true_model
#print axioms actual_s3_native_wedge_one_two_true_chart
#print axioms actual_s3_native_speed_is_true_chart_evaluation
#print axioms actual_s3_native_wedge_true_contraction_weighted_chart
#print axioms actual_s3_native_wedge_true_contraction_is_speed_times_volume
end CannasHarness.Smooth.Ch11ActualS3NativeTangent
