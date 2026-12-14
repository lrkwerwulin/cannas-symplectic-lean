import CannasHarness.Chapter11ActualS3NativeAlternatingRecovery
import CannasHarness.Chapter11ActualS3SmoothNativeCovector

/-! The literal exterior derivative of an arbitrary smooth native
cotangent section of the original unit S³. The genuine chart
pullbacks are derived from the native section's smoothness, not
provided as auxiliary input. Their literal alternating derivatives
descend by the signed chart Hessian cancellation to a unique
dependent alternating field on the same tangent bundle. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5100000

noncomputable section
namespace CannasHarness.Smooth.Ch11ActualS3NativeTangent
open Ch11ActualS3Stereo Ch11ActualS3PrimitiveCoordinates Ch11ActualS3RadialTwo
open Set Filter Function Bundle
open scoped Manifold ContDiff Topology

local instance : ChartedSpace X S3 := actualS3TwoChartedSpace
local instance : IsManifold (𝓘(ℝ, X)) ∞ S3 :=
  actual_standard_s3_is_manifold_two_stereographic
local notation "I₃" => 𝓘(ℝ, X)

abbrev ActualS3NativeCovectorSmooth (α : NativeCotangentField) : Prop :=
  ContMDiff I₃ (ModelWithCorners.prod I₃ (𝓘(ℝ, Cov))) ∞ (actualS3NativeCovectorSection α)

abbrev ActualS3SmoothNativeOneForm := { α : NativeCotangentField // ActualS3NativeCovectorSmooth α }

theorem actual_s3_true_stereo_inverse_contMDiffAt (s : ℝ) (hs : s^2 = 1) (x : X) :
    ContMDiffAt I₃ I₃ ∞ ((actualStereo s hs).symm : X → S3) x := by
  have ha : actualStereo s hs ∈ atlas X S3 := ⟨s,hs,rfl⟩
  have hm := IsManifold.subset_maximalAtlas (I := I₃) (n := ∞) ha
  exact contMDiffAt_symm_of_mem_maximalAtlas hm (by simp only [actual_stereo_target,mem_univ])

theorem actual_s3_preferred_stereo_is_one_of_opposite_signs
    (s : ℝ) (hs : s^2 = 1) (ht : (-s)^2 = 1) (p : S3) :
    chartAt X p = actualStereo s hs ∨ chartAt X p = actualStereo (-s) ht := by
  classical
  have h :
      chartAt X p = actualStereo 1 actualNorthSign ∨ chartAt X p = actualStereo (-1) actualSouthSign := by
    by_cases hp : p = actualPole 1 actualNorthSign
    · right
      change (if p = actualPole 1 actualNorthSign then actualSouth else actualNorth) = _
      rw [if_pos hp]
      rfl
    · left
      change (if p = actualPole 1 actualNorthSign then actualSouth else actualNorth) = _
      rw [if_neg hp]
      rfl
  rcases sq_eq_one_iff.mp hs with he | he
  · subst s
    exact h
  · subst s
    rcases h with hn | hs'
    · right
      simpa only [neg_neg] using hn
    · exact Or.inl hs'

theorem actual_s3_native_covector_pullbacks_agree_at_same_sphere_point
    (α : NativeCotangentField) (s : ℝ) (hs : s^2 = 1) (ht : (-s)^2 = 1)
    (p : S3) (hp : p ∈ (actualStereo s hs).source) (hq : p ∈ (actualStereo (-s) ht).source) :
    actualS3NativeCovectorPullback α s hs (actualStereo s hs p) =
      (actualS3NativeCovectorPullback α (-s) ht (actualStereo (-s) ht p)).comp
        (fderiv ℝ (actualStereoSwitch s hs ht : X → X) (actualStereo s hs p)) := by
  rw [actual_s3_native_covector_pullback_at_covered_point α s hs p hp,
    actual_s3_native_covector_pullback_at_covered_point α (-s) ht p hq]
  apply ContinuousLinearMap.ext
  intro v
  let D₁ := actualStereoNativeTangentChart s hs p hp
  let D₂ := actualStereoNativeTangentChart (-s) ht p hq
  change α p (D₁.symm v) =
    α p (D₂.symm (fderiv ℝ (actualStereoSwitch s hs ht : X → X) (actualStereo s hs p) v))
  have hd : fderiv ℝ (actualStereoSwitch s hs ht : X → X) (actualStereo s hs p) v = D₂ (D₁.symm v) :=
    congrArg (fun L : X →L[ℝ] X => L v) (actual_stereo_overlap_native_tangent_equiv_chain s hs ht p hp hq)
  rw [hd,ContinuousLinearEquiv.symm_apply_apply]

theorem actual_s3_native_covector_pullbacks_agree_on_true_puncture
    (α : NativeCotangentField) (s : ℝ) (hs : s^2 = 1) (ht : (-s)^2 = 1) :
    EqOn (actualS3NativeCovectorPullback α s hs)
      (actualCoordinatePullOne (actualStereoSwitch s hs ht : X → X)
        (actualS3NativeCovectorPullback α (-s) ht)) ({0}ᶜ : Set X) := by
  intro x hx
  let a := actualStereo s hs
  let b := actualStereo (-s) ht
  let p := a.symm x
  have hxa : x ∈ a.target := by simp only [a,actual_stereo_target,mem_univ]
  have hpa : p ∈ a.source := a.symm.map_source hxa
  have hxt : x ∈ (a.symm.trans b).source := by
    rw [show (a.symm.trans b).source = ({0}ᶜ : Set X) from actual_stereo_transition_source s hs ht]
    exact hx
  have hpb : p ∈ b.source := by
    rw [OpenPartialHomeomorph.trans_source] at hxt
    exact hxt.2
  have hax : a p = x := a.right_inv hxa
  have h := actual_s3_native_covector_pullbacks_agree_at_same_sphere_point α s hs ht p hpa hpb
  change actualS3NativeCovectorPullback α s hs (a p) =
    (actualS3NativeCovectorPullback α (-s) ht (b p)).comp
      (fderiv ℝ (actualStereoSwitch s hs ht : X → X) (a p)) at h
  rw [hax] at h
  exact h

theorem actual_s3_native_covector_pullback_smooth_at_preferred_stereo
    {α : NativeCotangentField} (hα : ActualS3NativeCovectorSmooth α)
    (s : ℝ) (hs : s^2 = 1) (p : S3) (hc : chartAt X p = actualStereo s hs) :
    ContDiffAt ℝ ∞ (actualS3NativeCovectorPullback α s hs) (actualStereo s hs p) := by
  let a := actualStereo s hs
  let G : S3 → Cov := fun q => ContinuousLinearMap.inCoordinates X ActualS3Tangent ℝ
    (Bundle.Trivial S3 ℝ) p q p q (α q)
  have hG : ContMDiffAt I₃ (𝓘(ℝ, Cov)) ∞ G p :=
    ((contMDiffAt_hom_bundle (F₁ := X) (E₁ := ActualS3Tangent)
      (F₂ := ℝ) (E₂ := Bundle.Trivial S3 ℝ) (IB := I₃) (IM := I₃) (n := ∞)
      (actualS3NativeCovectorSection α)).1 (hα p)).2
  have hp : p ∈ a.source := by
    change p ∈ (actualStereo s hs).source
    exact hc ▸ mem_chart_source X p
  have hG' : ContMDiffAt I₃ (𝓘(ℝ, Cov)) ∞ G (a.symm (a p)) := by
    rwa [a.left_inv hp]
  have hi : ContMDiffAt I₃ I₃ ∞ (a.symm : X → S3) (a p) :=
    actual_s3_true_stereo_inverse_contMDiffAt s hs (a p)
  have hC : ContDiffAt ℝ ∞ (G ∘ (a.symm : X → S3)) (a p) :=
    (hG'.comp (a p) hi).contDiffAt
  have hh : G ∘ (a.symm : X → S3) = actualS3NativeCovectorPullback α s hs := by
    funext x
    have hx : x ∈ a.target := by simp only [a,actual_stereo_target,mem_univ]
    exact actual_s3_native_hom_coordinates_match_chart α s hs p (a.symm x) hc (a.symm.map_source hx)
  rwa [hh] at hC

theorem actual_s3_native_covector_pullback_smooth_at_opposite_chart
    {α : NativeCotangentField} (hα : ActualS3NativeCovectorSmooth α)
    (s : ℝ) (hs : s^2 = 1) (ht : (-s)^2 = 1) (x : X)
    (hc : chartAt X ((actualStereo s hs).symm x) = actualStereo (-s) ht) :
    ContDiffAt ℝ ∞ (actualS3NativeCovectorPullback α s hs) x := by
  let a := actualStereo s hs
  let b := actualStereo (-s) ht
  let e : X → X := actualStereoSwitch s hs ht
  let p := a.symm x
  have hxT : x ∈ a.target := by simp only [a,actual_stereo_target,mem_univ]
  have hc' : chartAt X p = actualStereo (-s) ht := hc
  have hpB : p ∈ b.source := by
    change p ∈ (actualStereo (-s) ht).source
    exact hc' ▸ mem_chart_source X p
  have hxS : x ∈ (a.symm.trans b).source := by
    rw [OpenPartialHomeomorph.trans_source]
    exact ⟨hxT,hpB⟩
  have hx : x ≠ 0 := by
    change x ∈ ({0}ᶜ : Set X)
    rw [← actual_stereo_transition_source s hs ht]
    exact hxS
  let A := actualS3NativeCovectorPullback α s hs
  let B := actualS3NativeCovectorPullback α (-s) ht
  have hB : ContDiffAt ℝ ∞ B (e x) :=
    actual_s3_native_covector_pullback_smooth_at_preferred_stereo hα (-s) ht p hc
  have hQ : ContDiffAt ℝ ∞ (actualCoordinatePullOne e B) x :=
    actual_coordinate_pull_one_smooth (actual_stereo_switch_contDiffAt s hs ht hx) hB
  have hEq : A =ᶠ[𝓝 x] actualCoordinatePullOne e B := by
    filter_upwards [isClosed_singleton.isOpen_compl.mem_nhds
      (show x ∈ ({0}ᶜ : Set X) from hx)] with y hy
    exact actual_s3_native_covector_pullbacks_agree_on_true_puncture α s hs ht hy
  exact hQ.congr_of_eventuallyEq hEq

theorem actual_s3_native_covector_has_smooth_actual_chart_pullback
    {α : NativeCotangentField} (hα : ActualS3NativeCovectorSmooth α) (s : ℝ) (hs : s^2 = 1) :
    ContDiff ℝ ∞ (actualS3NativeCovectorPullback α s hs) := by
  refine contDiff_iff_contDiffAt.mpr ?_
  intro x
  let a := actualStereo s hs
  let p := a.symm x
  have hx : x ∈ a.target := by simp only [a,actual_stereo_target,mem_univ]
  have hh : a p = x := a.right_inv hx
  have ht : (-s)^2 = 1 := by simpa only [neg_sq] using hs
  rcases actual_s3_preferred_stereo_is_one_of_opposite_signs s hs ht p with hc | hc
  · change ContDiffAt ℝ ∞ (actualS3NativeCovectorPullback α s hs) x
    rw [← hh]
    exact actual_s3_native_covector_pullback_smooth_at_preferred_stereo hα s hs p hc
  · exact actual_s3_native_covector_pullback_smooth_at_opposite_chart hα s hs ht x hc

def actualS3NativeOneExteriorChart (α : ActualS3SmoothNativeOneForm) (s : ℝ) (hs : s^2 = 1) :
    X → AltTwo :=
  actualCoordinateExterior (actualS3NativeCovectorPullback α.1 s hs)

def actualS3NativeExteriorChartPair (α : ActualS3SmoothNativeOneForm) :
    ActualSmoothPrimitiveChartPair 1 actualNorthSign actualSouthSign
      (actualS3NativeOneExteriorChart α 1 actualNorthSign)
      (actualS3NativeOneExteriorChart α (-1) actualSouthSign) where
  first := actualS3NativeCovectorPullback α.1 1 actualNorthSign
  second := actualS3NativeCovectorPullback α.1 (-1) actualSouthSign
  first_smooth := actual_s3_native_covector_has_smooth_actual_chart_pullback α.2 1 actualNorthSign
  second_smooth := actual_s3_native_covector_has_smooth_actual_chart_pullback α.2 (-1) actualSouthSign
  first_exterior := fun _ => rfl
  second_exterior := fun _ => rfl
  same_sphere_overlap := actual_s3_native_covector_pullbacks_agree_at_same_sphere_point
    α.1 1 actualNorthSign actualSouthSign

theorem actual_s3_native_exterior_two_charts_agree
    (α : ActualS3SmoothNativeOneForm) :
    actualTwoFormsAgreeAcrossTrueSphere 1 actualNorthSign actualSouthSign
      (actualS3NativeOneExteriorChart α 1 actualNorthSign)
      (actualS3NativeOneExteriorChart α (-1) actualSouthSign) :=
  actual_primitive_chart_pair_forces_true_two_form_agreement (actualS3NativeExteriorChartPair α)

theorem actual_s3_native_exterior_two_charts_are_smooth_closed
    (α : ActualS3SmoothNativeOneForm) :
    ActualSmoothClosedTwoChartData 1 actualNorthSign actualSouthSign
      (actualS3NativeOneExteriorChart α 1 actualNorthSign)
      (actualS3NativeOneExteriorChart α (-1) actualSouthSign) :=
  actual_primitive_chart_pair_has_smooth_closed_two_chart_data (actualS3NativeExteriorChartPair α)

def actualS3NativeExteriorOne (α : ActualS3SmoothNativeOneForm) : ActualNativeAlternatingField 2 :=
  actualNativeAltFieldFromCharts (actualS3NativeOneExteriorChart α 1 actualNorthSign)
    (actualS3NativeOneExteriorChart α (-1) actualSouthSign)

theorem actual_s3_native_exterior_one_recovers_true_two_charts (α : ActualS3SmoothNativeOneForm) :
    actualNativeAltStereoPullback (actualS3NativeExteriorOne α) 1 actualNorthSign =
        actualS3NativeOneExteriorChart α 1 actualNorthSign ∧
      actualNativeAltStereoPullback (actualS3NativeExteriorOne α) (-1) actualSouthSign =
        actualS3NativeOneExteriorChart α (-1) actualSouthSign := by
  refine ⟨actual_native_alt_pullback_recovers_matched_chart (actualS3NativeExteriorOne α) 1 actualNorthSign _ ?_,
    actual_native_alt_pullback_recovers_matched_chart (actualS3NativeExteriorOne α) (-1) actualSouthSign _ ?_⟩
  · exact actual_native_alt_field_matches_north _ _
  · exact actual_native_alt_field_matches_south (actual_s3_native_exterior_two_charts_agree α)

theorem actual_s3_native_exterior_one_in_any_true_stereo_chart
    (α : ActualS3SmoothNativeOneForm) (s : ℝ) (hs : s^2 = 1) :
    actualNativeAltStereoPullback (actualS3NativeExteriorOne α) s hs =
      actualS3NativeOneExteriorChart α s hs := by
  rcases sq_eq_one_iff.mp hs with h | h
  · subst s
    exact (actual_s3_native_exterior_one_recovers_true_two_charts α).1
  · subst s
    exact (actual_s3_native_exterior_one_recovers_true_two_charts α).2

theorem actual_s3_native_exterior_one_at_point_from_any_true_stereo_chart
    (α : ActualS3SmoothNativeOneForm) (s : ℝ) (hs : s^2 = 1)
    (p : S3) (hp : p ∈ (actualStereo s hs).source) :
    actualS3NativeExteriorOne α p =
      actualNativeAltFromStereo s hs (actualS3NativeOneExteriorChart α s hs) p hp := by
  have h := actual_native_alt_value_is_recovered_from_its_chart_pullback (actualS3NativeExteriorOne α) s hs p hp
  rwa [actual_s3_native_exterior_one_in_any_true_stereo_chart α s hs] at h

theorem actual_s3_native_exterior_one_uniquely_characterized
    (α : ActualS3SmoothNativeOneForm) (B : ActualNativeAlternatingField 2)
    (hN : actualNativeAltStereoPullback B 1 actualNorthSign = actualS3NativeOneExteriorChart α 1 actualNorthSign)
    (hS : actualNativeAltStereoPullback B (-1) actualSouthSign =
      actualS3NativeOneExteriorChart α (-1) actualSouthSign) :
    B = actualS3NativeExteriorOne α := by
  obtain ⟨_,_,h⟩ := actual_native_alt_field_unique_from_agreeing_stereo_data
    (k := 2) (actual_s3_native_exterior_two_charts_agree α)
  exact (h B ⟨hN,hS⟩).trans (h _ (actual_s3_native_exterior_one_recovers_true_two_charts α)).symm

#print axioms actual_s3_true_stereo_inverse_contMDiffAt
#print axioms actual_s3_native_covector_pullbacks_agree_at_same_sphere_point
#print axioms actual_s3_native_covector_pullbacks_agree_on_true_puncture
#print axioms actual_s3_native_covector_pullback_smooth_at_preferred_stereo
#print axioms actual_s3_native_covector_pullback_smooth_at_opposite_chart
#print axioms actual_s3_native_covector_has_smooth_actual_chart_pullback
#print axioms actual_s3_native_exterior_two_charts_agree
#print axioms actual_s3_native_exterior_two_charts_are_smooth_closed
#print axioms actual_s3_native_exterior_one_recovers_true_two_charts
#print axioms actual_s3_native_exterior_one_in_any_true_stereo_chart
#print axioms actual_s3_native_exterior_one_at_point_from_any_true_stereo_chart
#print axioms actual_s3_native_exterior_one_uniquely_characterized
end CannasHarness.Smooth.Ch11ActualS3NativeTangent
