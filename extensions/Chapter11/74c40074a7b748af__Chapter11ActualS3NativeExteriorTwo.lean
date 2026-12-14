import CannasHarness.Chapter11ActualS3NativeSmoothAltTwoRecovery
import Mathlib.Analysis.Calculus.FDeriv.ContinuousAlternatingMap

/-! Literal degree-two exterior on the original S³. The input is the
genuine pointwise native alternating field with smooth actual nested-Hom
section. The real signed derivative glues by the actual switch derivative
and gives a genuine dependent Alt³ field. The pullback formula is proved
from the native derivative of alternating-map composition and cancellation
of the symmetric actual Hessian term. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5300000

noncomputable section
namespace CannasHarness.Smooth.Ch11ActualS3NativeTangent
open Ch11ActualS3Stereo Ch11ActualS3PrimitiveCoordinates Ch11ActualS3RadialTwo
open Set Filter Function ContinuousAlternatingMap
open scoped Manifold ContDiff Topology

local instance ch11NativeExteriorTwo_chartedSpace : ChartedSpace X S3 := actualS3TwoChartedSpace
local instance ch11NativeExteriorTwo_isManifold : IsManifold (𝓘(ℝ, X)) ∞ S3 :=
  actual_standard_s3_is_manifold_two_stereographic

/-- The derivative of the genuine pullback's tangent arguments contributes no
exterior term, by symmetry of the actual second derivative. -/
theorem actual_coordinate_two_pullback_hessian_cancels
    {F : X → X} {x : X} (A : AltTwo) (hF : ContDiffAt ℝ 2 F x) :
    alternatizeUncurryFin
      (A.fderivCompContinuousLinearMap (fderiv ℝ F x) ∘L
        fderiv ℝ (fderiv ℝ F) x) = 0 := by
  exact alternatizeUncurryFin_fderivCompContinuousLinearMap_eq_zero A _
    (hF.isSymmSndFDerivAt (by simp))

theorem actual_coordinate_two_pullback_signed_exterior
    {F : X → X} {Ω : X → AltTwo} {x : X}
    (hF : ContDiffAt ℝ 2 F x) (hΩ : DifferentiableAt ℝ Ω (F x)) :
    actualCoordinateExteriorTwo (actualCoordinatePullTwo F Ω) x =
      (actualCoordinateExteriorTwo Ω (F x)).compContinuousLinearMap (fderiv ℝ F x) := by
  have hdF := hF.differentiableAt (by norm_num)
  have hdD : DifferentiableAt ℝ (fderiv ℝ F) x :=
    (hF.fderiv_right (show (1 : ℕ∞ω) + 1 ≤ 2 by norm_num)).differentiableAt one_ne_zero
  have hdΩ : DifferentiableAt ℝ (fun y => Ω (F y)) x := hΩ.comp x hdF
  unfold actualCoordinateExteriorTwo actualCoordinatePullTwo
  rw [fderiv_continuousAlternatingMapCompContinuousLinearMap hdΩ hdD,
    alternatizeUncurryFin_add, actual_coordinate_two_pullback_hessian_cancels (Ω (F x)) hF,
    add_zero, fderiv_fun_comp x hΩ hdF]
  ext v
  simp +unfoldPartialApp [alternatizeUncurryFin_apply, Fin.removeNth, Function.comp_def]

theorem actual_coordinate_exterior_two_smooth {Ω : X → AltTwo} (hΩ : ContDiff ℝ ∞ Ω) :
    ContDiff ℝ ∞ (actualCoordinateExteriorTwo Ω) := by
  let L : (X →L[ℝ] AltTwo) →L[ℝ] AltThree :=
    ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ X ℝ
  have hL : ContDiff ℝ ∞ (fun D : X →L[ℝ] AltTwo => L D) :=
    ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := X →L[ℝ] AltTwo) (F := AltThree) L
  exact hL.comp (hΩ.fderiv_right (by simp))

theorem actual_two_chart_exterior_pulls_back_on_stereo_puncture
    {ΩN ΩS : X → AltTwo} (hS : ContDiff ℝ ∞ ΩS)
    (hΩ : actualTwoFormsAgreeAcrossTrueSphere 1 actualNorthSign actualSouthSign ΩN ΩS)
    {x : X} (hx : x ≠ 0) :
    let F := (actualStereoSwitch 1 actualNorthSign actualSouthSign : X → X)
    actualCoordinateExteriorTwo ΩN x =
      (actualCoordinateExteriorTwo ΩS (F x)).compContinuousLinearMap (fderiv ℝ F x) := by
  let F := (actualStereoSwitch 1 actualNorthSign actualSouthSign : X → X)
  have he : ΩN =ᶠ[𝓝 x] actualCoordinatePullTwo F ΩS := by
    filter_upwards [isClosed_singleton.isOpen_compl.mem_nhds
      (show x ∈ ({0}ᶜ : Set X) from hx)] with y hy
    exact actual_two_forms_agree_as_pullback_on_true_puncture 1 actualNorthSign actualSouthSign hΩ hy
  have hF : ContDiffAt ℝ 2 F x :=
    contDiffAt_infty.1 (actual_stereo_switch_contDiffAt 1 actualNorthSign actualSouthSign hx) 2
  have hS' : DifferentiableAt ℝ ΩS (F x) := hS.differentiable (by simp) (F x)
  calc
    _ = actualCoordinateExteriorTwo (actualCoordinatePullTwo F ΩS) x := by
      unfold actualCoordinateExteriorTwo
      rw [he.fderiv_eq]
    _ = _ := actual_coordinate_two_pullback_signed_exterior hF hS'

theorem actual_two_chart_exterior_signed_formula_on_stereo_puncture
    {ΩN ΩS : X → AltTwo} (hS : ContDiff ℝ ∞ ΩS)
    (hΩ : actualTwoFormsAgreeAcrossTrueSphere 1 actualNorthSign actualSouthSign ΩN ΩS)
    {x : X} (hx : x ≠ 0) (u v w : X) :
    let F := (actualStereoSwitch 1 actualNorthSign actualSouthSign : X → X)
    let D := fderiv ℝ F x
    actualCoordinateExteriorTwo ΩN x ![u,v,w] =
      fderiv ℝ ΩS (F x) (D u) ![D v,D w] -
      fderiv ℝ ΩS (F x) (D v) ![D u,D w] +
      fderiv ℝ ΩS (F x) (D w) ![D u,D v] := by
  let F := (actualStereoSwitch 1 actualNorthSign actualSouthSign : X → X)
  let D := fderiv ℝ F x
  have hh := congrArg (fun A : AltThree => A ![u,v,w])
    (actual_two_chart_exterior_pulls_back_on_stereo_puncture hS hΩ hx)
  change actualCoordinateExteriorTwo ΩN x ![u,v,w] =
    actualCoordinateExteriorTwo ΩS (F x) (fun i : Fin 3 => D ((![u,v,w] : Fin 3 → X) i)) at hh
  have hp : (fun i : Fin 3 => D ((![u,v,w] : Fin 3 → X) i)) = ![D u,D v,D w] := by
    funext i
    fin_cases i <;> rfl
  rw [hp, actual_exterior_two_on_true_slots ΩS (F x) (D u) (D v) (D w)] at hh
  exact hh

theorem actual_two_chart_exterior_three_has_actual_stereo_agreement
    {ΩN ΩS : X → AltTwo} (hS : ContDiff ℝ ∞ ΩS)
    (hΩ : actualTwoFormsAgreeAcrossTrueSphere 1 actualNorthSign actualSouthSign ΩN ΩS) :
    ActualStereoAlternatingAgreement (k := 3) (actualCoordinateExteriorTwo ΩN) (actualCoordinateExteriorTwo ΩS) := by
  intro p hp hq u
  let a := actualNorth
  let b := actualSouth
  let e := actualStereoSwitch 1 actualNorthSign actualSouthSign
  have hinv : a.symm (a p) = p := a.left_inv hp
  have hxE : a p ∈ e.source := by
    change a p ∈ (a.symm.trans b).source
    rw [OpenPartialHomeomorph.trans_source]
    refine ⟨a.map_source hp,?_⟩
    change a.symm (a p) ∈ b.source
    rw [hinv]
    exact hq
  have hx : a p ≠ 0 := by
    change a p ∈ ({0}ᶜ : Set X)
    rw [← actual_stereo_transition_source 1 actualNorthSign actualSouthSign]
    exact hxE
  have he : e (a p) = b p := congrArg b hinv
  have h := congrArg (fun A : AltThree => A u)
    (actual_two_chart_exterior_pulls_back_on_stereo_puncture hS hΩ hx)
  change actualCoordinateExteriorTwo ΩN (a p) u =
    actualCoordinateExteriorTwo ΩS (e (a p))
      (fun i => fderiv ℝ (e : X → X) (a p) (u i)) at h
  rw [he] at h
  exact h

abbrev ActualS3SmoothNativeTwoForm := {η : ActualNativeAlternatingField 2 // ActualS3NativeAltTwoSmooth η}

def actualS3NativeTwoExteriorChart (η : ActualS3SmoothNativeTwoForm) (s : ℝ) (hs : s^2 = 1) :
    X → AltThree :=
  actualCoordinateExteriorTwo (actualNativeAltStereoPullback η.1 s hs)

def actualS3NativeExteriorTwo (η : ActualS3SmoothNativeTwoForm) : ActualNativeAlternatingField 3 :=
  actualNativeAltFieldFromCharts (actualS3NativeTwoExteriorChart η 1 actualNorthSign)
    (actualS3NativeTwoExteriorChart η (-1) actualSouthSign)

theorem actual_s3_native_exterior_two_true_charts_agree (η : ActualS3SmoothNativeTwoForm) :
    ActualStereoAlternatingAgreement (k := 3) (actualS3NativeTwoExteriorChart η 1 actualNorthSign)
      (actualS3NativeTwoExteriorChart η (-1) actualSouthSign) :=
  actual_two_chart_exterior_three_has_actual_stereo_agreement
    (actual_s3_native_smooth_alt_two_has_smooth_literal_atlas_pullback η.2 (-1) actualSouthSign)
    (actual_native_alt_pullbacks_always_agree_across_true_sphere η.1)

theorem actual_s3_native_exterior_two_recovers_both_true_charts (η : ActualS3SmoothNativeTwoForm) :
    actualNativeAltStereoPullback (actualS3NativeExteriorTwo η) 1 actualNorthSign =
      actualS3NativeTwoExteriorChart η 1 actualNorthSign ∧
    actualNativeAltStereoPullback (actualS3NativeExteriorTwo η) (-1) actualSouthSign =
      actualS3NativeTwoExteriorChart η (-1) actualSouthSign := by
  refine ⟨actual_native_alt_pullback_recovers_matched_chart (actualS3NativeExteriorTwo η) 1 actualNorthSign _ ?_,
    actual_native_alt_pullback_recovers_matched_chart (actualS3NativeExteriorTwo η) (-1) actualSouthSign _ ?_⟩
  · exact actual_native_alt_field_matches_north _ _
  · exact actual_native_alt_field_matches_south (actual_s3_native_exterior_two_true_charts_agree η)

theorem actual_s3_native_exterior_two_recovers_any_true_chart (η : ActualS3SmoothNativeTwoForm)
    (s : ℝ) (hs : s^2 = 1) :
    actualNativeAltStereoPullback (actualS3NativeExteriorTwo η) s hs =
      actualS3NativeTwoExteriorChart η s hs := by
  rcases sq_eq_one_iff.mp hs with h | h
  · subst s
    exact (actual_s3_native_exterior_two_recovers_both_true_charts η).1
  · subst s
    exact (actual_s3_native_exterior_two_recovers_both_true_charts η).2

theorem actual_s3_native_exterior_two_pointwise_at_any_true_chart (η : ActualS3SmoothNativeTwoForm)
    (s : ℝ) (hs : s^2 = 1) (p : S3) (hp : p ∈ (actualStereo s hs).source) :
    actualS3NativeExteriorTwo η p =
      actualNativeAltFromStereo s hs (actualS3NativeTwoExteriorChart η s hs) p hp := by
  have h := actual_native_alt_value_is_recovered_from_its_chart_pullback (actualS3NativeExteriorTwo η) s hs p hp
  rwa [actual_s3_native_exterior_two_recovers_any_true_chart η s hs] at h

theorem actual_s3_native_exterior_two_has_smooth_alt_three_chart_data
    (η : ActualS3SmoothNativeTwoForm) (s : ℝ) (hs : s^2 = 1) :
    ContDiff ℝ ∞ (actualNativeAltStereoPullback (actualS3NativeExteriorTwo η) s hs) := by
  rw [actual_s3_native_exterior_two_recovers_any_true_chart η s hs]
  exact actual_coordinate_exterior_two_smooth
    (actual_s3_native_smooth_alt_two_has_smooth_literal_atlas_pullback η.2 s hs)

theorem actual_s3_native_exterior_two_uniquely_characterized
    (η : ActualS3SmoothNativeTwoForm) (B : ActualNativeAlternatingField 3)
    (hN : actualNativeAltStereoPullback B 1 actualNorthSign = actualS3NativeTwoExteriorChart η 1 actualNorthSign)
    (hS : actualNativeAltStereoPullback B (-1) actualSouthSign =
      actualS3NativeTwoExteriorChart η (-1) actualSouthSign) :
    B = actualS3NativeExteriorTwo η := by
  obtain ⟨_,_,h⟩ := actual_native_alt_field_unique_from_agreeing_stereo_data
    (actual_s3_native_exterior_two_true_charts_agree η)
  exact (h B ⟨hN,hS⟩).trans (h _ (actual_s3_native_exterior_two_recovers_both_true_charts η)).symm

#print axioms actual_coordinate_two_pullback_hessian_cancels
#print axioms actual_coordinate_two_pullback_signed_exterior
#print axioms actual_coordinate_exterior_two_smooth
#print axioms actual_two_chart_exterior_pulls_back_on_stereo_puncture
#print axioms actual_two_chart_exterior_signed_formula_on_stereo_puncture
#print axioms actual_two_chart_exterior_three_has_actual_stereo_agreement
#print axioms actual_s3_native_exterior_two_true_charts_agree
#print axioms actual_s3_native_exterior_two_recovers_both_true_charts
#print axioms actual_s3_native_exterior_two_recovers_any_true_chart
#print axioms actual_s3_native_exterior_two_pointwise_at_any_true_chart
#print axioms actual_s3_native_exterior_two_has_smooth_alt_three_chart_data
#print axioms actual_s3_native_exterior_two_uniquely_characterized
end CannasHarness.Smooth.Ch11ActualS3NativeTangent
