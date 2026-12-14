import CannasHarness.Chapter11ActualLocalCovectorPullbackLieJet3
import CannasHarness.Chapter11ActualS3NativeContactPlaneSplit
import CannasHarness.Chapter11ActualS3ContactReebPivotVolume

/-! The two chartwise Reeb invariances for the original native α, dα
and contact volume. The sign in the one-form identity and the weighted
divergence of the genuinely smooth native top form are proved, not
borrowed from an unrelated flow or a supplied auxiliary volume. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 950000

noncomputable section
namespace CannasHarness.Smooth.Ch11ActualS3NativeTangent
open Ch11ActualS3Stereo Ch11ActualS3PrimitiveCoordinates Ch11ActualS3RadialTwo
open Ch11OriginalVolumeContraction Ch11OriginalPositiveCoordinate
open Set
open scoped Manifold ContDiff

theorem actual_s3_native_reeb_kernel_has_literal_chart_slots
    (α : NativeCotangentField) (B : ActualNativeAlternatingField 2)
    (R : ActualS3NativeTangentField) (hR : ActualS3NativeReebEquations α B R)
    (s : ℝ) (hs : s^2 = 1) (x u : X) :
    actualNativeAltStereoPullback B s hs x
      ![actualS3NativeVectorInTrueStereo R s hs x,u] = 0 := by
  let a := actualStereo s hs
  let p := a.symm x
  have hx : x ∈ a.target := by simp only [a,actual_stereo_target,mem_univ]
  let D := actualStereoNativeTangentChart s hs p (a.symm.map_source hx)
  change B p (fun i => D.symm ((![D (R p),u] : Fin 2 → X) i)) = 0
  have hU : (fun i => D.symm ((![D (R p),u] : Fin 2 → X) i)) = ![R p,D.symm u] := by
    funext i
    fin_cases i
    · exact D.symm_apply_apply (R p)
    · rfl
  rw [hU]
  exact hR.2 p (D.symm u)

theorem actual_s3_native_reeb_covector_lie_jet_zero
    (α : NativeCotangentField) (B : ActualNativeAlternatingField 2)
    (hα : ActualS3NativeCovectorSmoothInTrueCharts α)
    (hB : ActualS3NativeCovectorHasTrueExterior α B)
    (R : ActualS3NativeTangentField) (hR : ActualS3NativeReebEquations α B R)
    (hRs : ActualS3NativeVectorSmoothInTrueCharts R)
    (s : ℝ) (hs : s^2 = 1) (x : X) :
    actualCoordinateCovectorLieJet3 (actualS3NativeCovectorPullback α s hs)
      (actualS3NativeVectorInTrueStereo R s hs) x = 0 := by
  let A := actualS3NativeCovectorPullback α s hs
  let r := actualS3NativeVectorInTrueStereo R s hs
  have hUnit : (fun y => A y (r y)) = (fun _ : X => (1 : ℝ)) := by
    funext y
    exact (actual_s3_native_speed_is_true_chart_evaluation α R s hs y).trans
      (hR.1 ((actualStereo s hs).symm y))
  apply ContinuousLinearMap.ext
  intro u
  rw [actual_coordinate_covector_lie_jet_cartan_signed_slots
    ((hα s hs).differentiable (by simp) x) ((hRs s hs).differentiable (by simp) x) u]
  change actualCoordinateExterior A x ![r x,u] + fderiv ℝ (fun y => A y (r y)) x u = 0
  rw [show actualCoordinateExterior A = actualNativeAltStereoPullback B s hs from hB s hs,
    actual_s3_native_reeb_kernel_has_literal_chart_slots α B R hR s hs x u,hUnit,fderiv_const_apply]
  simp only [zero_apply,zero_add]

theorem actual_s3_native_true_contact_wedge_smooth_without_auxiliary_volume
    (α : NativeCotangentField) (B : ActualNativeAlternatingField 2)
    (hα : ActualS3NativeCovectorSmoothInTrueCharts α)
    (hB : ActualS3NativeCovectorHasTrueExterior α B) :
    ActualS3NativeVolumeSmoothInTrueCharts (actualS3NativeWedgeOneTwo α B) := by
  intro s hs
  let A := actualS3NativeCovectorPullback α s hs
  let C := actualNativeAltStereoPullback B s hs
  let μ := actualS3NativeWedgeOneTwo α B
  let g := actualS3NativeVolumeCoefficient μ s hs
  have hC : ContDiff ℝ ∞ C := by
    rw [show C = actualCoordinateExterior A from (hB s hs).symm]
    exact actual_coordinate_exterior_one_is_smooth (hα s hs)
  have ha (i : Fin 3) : ContDiff ℝ ∞ (fun x => A x (coordinateBasis3 i)) :=
    (hα s hs).clm_apply (contDiff_const : ContDiff ℝ ∞ (fun _ : X => coordinateBasis3 i))
  have hb (i j : Fin 3) : ContDiff ℝ ∞ (fun x => C x ![coordinateBasis3 i,coordinateBasis3 j]) := by
    let L : AltTwo →L[ℝ] ℝ := ContinuousAlternatingMap.apply ℝ X ℝ ![coordinateBasis3 i,coordinateBasis3 j]
    exact L.contDiff.comp hC
  have hgval : g = fun x =>
      A x (coordinateBasis3 0) * C x ![coordinateBasis3 1,coordinateBasis3 2] -
      A x (coordinateBasis3 1) * C x ![coordinateBasis3 0,coordinateBasis3 2] +
      A x (coordinateBasis3 2) * C x ![coordinateBasis3 0,coordinateBasis3 1] := by
    funext x
    change actualNativeAltStereoPullback μ s hs x coordinateBasis3 = _
    rw [show μ = actualS3NativeWedgeOneTwo α B from rfl,actual_s3_native_wedge_one_two_true_chart,
      actual_contact_reeb_model_wedge_is_same_topological_wedge,
      actual_topological_one_two_three_literal_slots]
  have hg : ContDiff ℝ ∞ g := by
    rw [hgval]
    exact (((ha 0).mul (hb 1 2)).sub ((ha 1).mul (hb 0 2))).add ((ha 2).mul (hb 0 1))
  have he : actualNativeAltStereoPullback μ s hs = fun x => g x • actualStandard3Volume :=
    funext fun x => actual_top3_form_eq_coefficient_times_standard_volume _
  rw [show actualS3NativeWedgeOneTwo α B = μ from rfl,he]
  exact hg.smul contDiff_const

theorem actual_s3_native_reeb_contact_volume_contracted_exterior_zero
    (α : NativeCotangentField) (B : ActualNativeAlternatingField 2)
    (hα : ActualS3NativeCovectorSmoothInTrueCharts α)
    (hB : ActualS3NativeCovectorHasTrueExterior α B)
    (R : ActualS3NativeTangentField) (hRs : ActualS3NativeVectorSmoothInTrueCharts R)
    (hIns : actualS3NativeVolumeContraction (actualS3NativeWedgeOneTwo α B) R = B) :
    actualS3NativeExteriorTwo (actualS3NativeSmoothVolumeContraction
      (actualS3NativeWedgeOneTwo α B) R
      (actual_s3_native_true_contact_wedge_smooth_without_auxiliary_volume α B hα hB) hRs) = 0 := by
  have hE : ActualS3NativeCovectorHasTrueExterior α
      (actualS3NativeVolumeContraction (actualS3NativeWedgeOneTwo α B) R) := by
    rw [hIns]
    exact hB
  exact actual_s3_native_exterior_contraction_zero_of_true_primitive hα
    (actual_s3_native_true_contact_wedge_smooth_without_auxiliary_volume α B hα hB) hRs hE

theorem actual_s3_native_reeb_contact_volume_signed_divergence_zero
    (α : NativeCotangentField) (B : ActualNativeAlternatingField 2)
    (hα : ActualS3NativeCovectorSmoothInTrueCharts α)
    (hB : ActualS3NativeCovectorHasTrueExterior α B)
    (R : ActualS3NativeTangentField) (hRs : ActualS3NativeVectorSmoothInTrueCharts R)
    (hIns : actualS3NativeVolumeContraction (actualS3NativeWedgeOneTwo α B) R = B)
    (s : ℝ) (hs : s^2 = 1) (x : X) :
    actualWeightedDivergence3 (actualS3NativeVolumeCoefficient (actualS3NativeWedgeOneTwo α B) s hs)
      (actualS3NativeVectorInTrueStereo R s hs) x = 0 :=
  (actual_s3_native_contraction_closed_iff_true_weighted_divergence_zero
    (actual_s3_native_true_contact_wedge_smooth_without_auxiliary_volume α B hα hB) hRs).1
    (actual_s3_native_reeb_contact_volume_contracted_exterior_zero α B hα hB R hRs hIns) s hs x

#print axioms actual_s3_native_reeb_kernel_has_literal_chart_slots
#print axioms actual_s3_native_reeb_covector_lie_jet_zero
#print axioms actual_s3_native_true_contact_wedge_smooth_without_auxiliary_volume
#print axioms actual_s3_native_reeb_contact_volume_contracted_exterior_zero
#print axioms actual_s3_native_reeb_contact_volume_signed_divergence_zero

end CannasHarness.Smooth.Ch11ActualS3NativeTangent
