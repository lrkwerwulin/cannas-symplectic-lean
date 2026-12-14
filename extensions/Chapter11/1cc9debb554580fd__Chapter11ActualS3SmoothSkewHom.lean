import CannasHarness.Chapter11ActualS3NativeAlternatingRecovery
import CannasHarness.Chapter11ActualS3SmoothNativeCovector
import CannasHarness.Chapter11ActualS3RadialTwoSignedIdentity

/-! The actual continuous alternating two-form of the original S³ can be
curried into its native bilinear Hom bundle. On the resident smooth Hom
total space, both tangent slots of the same actual chart occur.
The model skew locus is a closed complemented kernel respected by the
two-slot coordinate action. No stock smooth Alt² total space is used. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5100000

noncomputable section
namespace CannasHarness.Smooth.Ch11ActualS3NativeTangent
open Ch11ActualS3Stereo Ch11ActualS3PrimitiveCoordinates Ch11ActualS3RadialTwo
open Set Filter Bundle
open scoped Manifold ContDiff Topology

local instance : ChartedSpace X S3 := actualS3TwoChartedSpace
local instance : IsManifold (𝓘(ℝ, X)) ∞ S3 :=
  actual_standard_s3_is_manifold_two_stereographic
local notation "I₃" => 𝓘(ℝ, X)

abbrev StereoBilinear := X →L[ℝ] Cov
abbrev NativeBilinearFiber (p : S3) := ActualS3Tangent p →L[ℝ] NativeCotangentFiber p
abbrev NativeBilinearField := ∀ p : S3, NativeBilinearFiber p
abbrev NativeBilinearTotal := Bundle.TotalSpace StereoBilinear NativeBilinearFiber

def actualStereoBilinearFlip : StereoBilinear →L[ℝ] StereoBilinear :=
  (ContinuousLinearMap.flipₗᵢ ℝ X X ℝ).toContinuousLinearEquiv.toContinuousLinearMap

private abbrev actualStereoBilinearTopAdd : IsTopologicalAddGroup StereoBilinear :=
  inferInstanceAs (IsTopologicalAddGroup (X →L[ℝ] X →L[ℝ] ℝ))

def actualStereoSkewConstraint : StereoBilinear →L[ℝ] StereoBilinear where
  toLinearMap := LinearMap.id + actualStereoBilinearFlip.toLinearMap
  cont := by
    letI : ContinuousAdd StereoBilinear := actualStereoBilinearTopAdd.toContinuousAdd
    change Continuous (fun B : StereoBilinear => B + actualStereoBilinearFlip B)
    exact continuous_id.add actualStereoBilinearFlip.continuous

def actualStereoSkewProjection : StereoBilinear →L[ℝ] StereoBilinear where
  toLinearMap := (1 / 2 : ℝ) •
    ((LinearMap.id : StereoBilinear →ₗ[ℝ] StereoBilinear) +
      (-1 : ℝ) • actualStereoBilinearFlip.toLinearMap)
  cont := by
    letI : ContinuousAdd StereoBilinear := actualStereoBilinearTopAdd.toContinuousAdd
    have hn : Continuous (fun B : StereoBilinear => (-1 : ℝ) • actualStereoBilinearFlip B) :=
      actualStereoBilinearFlip.continuous.const_smul _
    have h : Continuous (fun B : StereoBilinear => B + (-1 : ℝ) • actualStereoBilinearFlip B) :=
      continuous_id.add hn
    exact h.const_smul (1 / 2 : ℝ)

theorem actual_stereo_skew_constraint_iff_slots (B : StereoBilinear) :
    actualStereoSkewConstraint B = 0 ↔ ∀ u v : X, B u v = -B v u := by
  constructor
  · intro h u v
    have hz := congrArg (fun C : StereoBilinear => C u v) h
    change B u v + B v u = 0 at hz
    exact eq_neg_of_add_eq_zero_left hz
  · intro h
    apply ContinuousLinearMap.ext
    intro u
    apply ContinuousLinearMap.ext
    intro v
    change B u v + B v u = 0
    rw [h u v, neg_add_cancel]

theorem actual_stereo_skew_subspace_closed :
    IsClosed (LinearMap.ker actualStereoSkewConstraint.toLinearMap : Set StereoBilinear) :=
  actualStereoSkewConstraint.isClosed_ker

theorem actual_stereo_skew_projection_slots (B : StereoBilinear) (u v : X) :
    actualStereoSkewProjection B u v = (B u v - B v u) / 2 := by
  change (1 / 2 : ℝ) * (B u v + (-1 : ℝ) * B v u) = _
  ring

theorem actual_stereo_skew_projection_has_image_in_kernel (B : StereoBilinear) :
    actualStereoSkewConstraint (actualStereoSkewProjection B) = 0 := by
  apply (actual_stereo_skew_constraint_iff_slots _).mpr
  intro u v
  rw [actual_stereo_skew_projection_slots,actual_stereo_skew_projection_slots]
  ring

theorem actual_stereo_skew_projection_fixes_kernel (B : StereoBilinear)
    (hB : actualStereoSkewConstraint B = 0) : actualStereoSkewProjection B = B := by
  apply ContinuousLinearMap.ext
  intro u
  apply ContinuousLinearMap.ext
  intro v
  rw [actual_stereo_skew_projection_slots,(actual_stereo_skew_constraint_iff_slots B).mp hB v u]
  ring

theorem actual_stereo_skew_projection_range_eq_kernel :
    LinearMap.range actualStereoSkewProjection.toLinearMap =
      LinearMap.ker actualStereoSkewConstraint.toLinearMap := by
  ext B
  constructor
  · rintro ⟨C,rfl⟩
    exact actual_stereo_skew_projection_has_image_in_kernel C
  · intro hB
    exact ⟨B,actual_stereo_skew_projection_fixes_kernel B hB⟩

def actualStereoBilinearPullBoth (L : X →L[ℝ] X) (B : StereoBilinear) : StereoBilinear :=
  (ContinuousLinearMap.precomp ℝ L).comp (B.comp L)

theorem actual_stereo_two_slot_pull_preserves_skew (L : X →L[ℝ] X) (B : StereoBilinear)
    (hB : actualStereoSkewConstraint B = 0) :
    actualStereoSkewConstraint (actualStereoBilinearPullBoth L B) = 0 :=
  (actual_stereo_skew_constraint_iff_slots _).mpr (fun u v =>
    (actual_stereo_skew_constraint_iff_slots B).mp hB (L u) (L v))

theorem actual_stereo_two_slot_pull_commutes_with_skew_projection
    (L : X →L[ℝ] X) (B : StereoBilinear) :
    actualStereoSkewProjection (actualStereoBilinearPullBoth L B) =
      actualStereoBilinearPullBoth L (actualStereoSkewProjection B) := by
  apply ContinuousLinearMap.ext
  intro u
  apply ContinuousLinearMap.ext
  intro v
  rw [actual_stereo_skew_projection_slots]
  change (B (L u) (L v) - B (L v) (L u)) / 2 = actualStereoSkewProjection B (L u) (L v)
  rw [actual_stereo_skew_projection_slots]

def actualNativeBilinearFromStereo (s : ℝ) (hs : s^2 = 1)
    (Ω : X → AltTwo) (p : S3) (hp : p ∈ (actualStereo s hs).source) : NativeBilinearFiber p :=
  let D := actualStereoNativeTangentChart s hs p hp
  let R : ℝ ≃L[ℝ] Bundle.Trivial S3 ℝ p := ContinuousLinearEquiv.refl ℝ ℝ
  D.symm.arrowCongr (D.symm.arrowCongr R) (actualTwoContract (Ω (actualStereo s hs p)))

theorem actual_native_bilinear_from_stereo_slots (s : ℝ) (hs : s^2 = 1)
    (Ω : X → AltTwo) (p : S3) (hp : p ∈ (actualStereo s hs).source) (u v : ActualS3Tangent p) :
    actualNativeBilinearFromStereo s hs Ω p hp u v =
      Ω (actualStereo s hs p) ![actualStereoNativeTangentChart s hs p hp u,
        actualStereoNativeTangentChart s hs p hp v] :=
  actual_two_contract_apply _ _ _

theorem actual_native_bilinear_from_chart_recovers_native_alternating_slots
    (η : ActualNativeAlternatingField 2) (s : ℝ) (hs : s^2 = 1)
    (p : S3) (hp : p ∈ (actualStereo s hs).source) (u v : ActualS3Tangent p) :
    actualNativeBilinearFromStereo s hs (actualNativeAltStereoPullback η s hs) p hp u v =
      η p ![u,v] := by
  rw [actual_native_bilinear_from_stereo_slots]
  let D := actualStereoNativeTangentChart s hs p hp
  have h := congrArg (fun a : ActualNativeAlternating 2 p => a ![u,v])
    (actual_native_alt_value_is_recovered_from_its_chart_pullback η s hs p hp)
  change η p ![u,v] = actualNativeAltStereoPullback η s hs (actualStereo s hs p)
      (fun i : Fin 2 => D ((![u,v] : Fin 2 → ActualS3Tangent p) i)) at h
  have he : (fun i : Fin 2 => D ((![u,v] : Fin 2 → ActualS3Tangent p) i)) = ![D u,D v] := by
    funext i
    fin_cases i <;> rfl
  rw [he] at h
  exact h.symm

def actualNativeCurriedAlternatingTwo (η : ActualNativeAlternatingField 2) : NativeBilinearField := by
  classical
  intro p
  exact if hN : p ∈ actualNorth.source then
    actualNativeBilinearFromStereo 1 actualNorthSign (actualNativeAltStereoPullback η 1 actualNorthSign) p hN
  else actualNativeBilinearFromStereo (-1) actualSouthSign (actualNativeAltStereoPullback η (-1) actualSouthSign) p
    ((actual_native_alt_chart_pair_covers_sphere p).resolve_left hN)

theorem actual_native_curried_alternating_two_evaluates_true_field
    (η : ActualNativeAlternatingField 2) (p : S3) (u v : ActualS3Tangent p) :
    actualNativeCurriedAlternatingTwo η p u v = η p ![u,v] := by
  classical
  unfold actualNativeCurriedAlternatingTwo
  split
  · rename_i hN
    exact actual_native_bilinear_from_chart_recovers_native_alternating_slots η 1 actualNorthSign p hN u v
  · rename_i hN
    exact actual_native_bilinear_from_chart_recovers_native_alternating_slots η (-1) actualSouthSign p
      ((actual_native_alt_chart_pair_covers_sphere p).resolve_left hN) u v

theorem actual_native_curried_alternating_two_is_fiberwise_skew
    (η : ActualNativeAlternatingField 2) (p : S3) (u v : ActualS3Tangent p) :
    actualNativeCurriedAlternatingTwo η p u v = -actualNativeCurriedAlternatingTwo η p v u := by
  rw [actual_native_curried_alternating_two_evaluates_true_field,
    actual_native_curried_alternating_two_evaluates_true_field]
  have he : (![v,u] : Fin 2 → ActualS3Tangent p) ∘ Equiv.swap 0 1 = ![u,v] := by
    funext i
    fin_cases i <;> rfl
  have h := (η p).toAlternatingMap.map_swap ![v,u] (show (0 : Fin 2) ≠ 1 by decide)
  rw [he] at h
  exact h

def actualNativeCurriedSection (η : ActualNativeAlternatingField 2) (p : S3) : NativeBilinearTotal :=
  ⟨p,actualNativeCurriedAlternatingTwo η p⟩

theorem actual_s3_native_bilinear_coordinate_slots
    (s : ℝ) (hs : s^2 = 1) (p y : S3)
    (hc : chartAt X p = actualStereo s hs)
    (hy : y ∈ (actualStereo s hs).source) (B : NativeBilinearFiber y) (u v : X) :
    ContinuousLinearMap.inCoordinates X ActualS3Tangent Cov NativeCotangentFiber p y p y B u v =
      B ((actualStereoNativeTangentChart s hs y hy).symm u)
        ((actualStereoNativeTangentChart s hs y hy).symm v) := by
  let D := actualStereoNativeTangentChart s hs y hy
  have hy' : y ∈ (chartAt X p).source := by rwa [hc]
  have hT' : y ∈ (trivializationAt X ActualS3Tangent p).baseSet := by
    rw [TangentBundle.trivializationAt_baseSet]
    exact hy'
  have hR : y ∈ (trivializationAt ℝ (Bundle.Trivial S3 ℝ) p).baseSet := Set.mem_univ _
  have hT : (trivializationAt X ActualS3Tangent p).symmL ℝ y = D.symm.toContinuousLinearMap := by
    rw [TangentBundle.symmL_trivializationAt (I := I₃) hy']
    have hu : Set.range I₃ = (univ : Set X) := by simp only [modelWithCornersSelf_coe,range_id]
    rw [hu,mfderivWithin_univ,actual_s3_ext_chart_is_preferred_chart_map,
      actual_s3_ext_chart_inverse_is_preferred_chart_inverse,hc]
    apply ContinuousLinearMap.ext
    intro u
    exact (actual_stereo_native_chart_reverse s hs y hy u).symm
  have hD (u : X) : (trivializationAt X ActualS3Tangent p).symm y u = D.symm u := by
    rw [← (trivializationAt X ActualS3Tangent p).symmL_apply ℝ,hT]
    rfl
  have h' := inCoordinates_apply_eq₂
    (ϕ := B) (v := u) (w := v) (E₃ := Bundle.Trivial S3 ℝ) hT' hT' hR
  simpa only [Bundle.Trivial.fiberBundle_trivializationAt',Bundle.Trivial.linearMapAt_trivialization,
    LinearMap.id_apply,hD] using h' 

theorem actual_s3_native_skew_iff_true_chart_in_closed_kernel
    (s : ℝ) (hs : s^2 = 1) (p y : S3)
    (hc : chartAt X p = actualStereo s hs)
    (hy : y ∈ (actualStereo s hs).source) (B : NativeBilinearFiber y) :
    actualStereoSkewConstraint
      (ContinuousLinearMap.inCoordinates X ActualS3Tangent Cov NativeCotangentFiber p y p y B) = 0 ↔
      ∀ u v : ActualS3Tangent y, B u v = -B v u := by
  rw [actual_stereo_skew_constraint_iff_slots]
  let D := actualStereoNativeTangentChart s hs y hy
  have he (u v : X) :
      ContinuousLinearMap.inCoordinates X ActualS3Tangent Cov NativeCotangentFiber p y p y B u v =
        B (D.symm u) (D.symm v) :=
    actual_s3_native_bilinear_coordinate_slots s hs p y hc hy B u v
  constructor
  · intro h u v
    have h' := h (D u) (D v)
    simpa only [he,ContinuousLinearEquiv.symm_apply_apply] using h'
  · intro h u v
    rw [he,he]
    exact h _ _

theorem actual_s3_native_bilinear_inCoordinates_is_true_chart
    (η : ActualNativeAlternatingField 2) (s : ℝ) (hs : s^2 = 1) (p y : S3)
    (hc : chartAt X p = actualStereo s hs)
    (hy : y ∈ (actualStereo s hs).source) :
    ContinuousLinearMap.inCoordinates X ActualS3Tangent Cov NativeCotangentFiber
        p y p y (actualNativeCurriedAlternatingTwo η y) =
      actualTwoContract (actualNativeAltInStereoAtPoint η s hs y hy) := by
  let D := actualStereoNativeTangentChart s hs y hy
  apply ContinuousLinearMap.ext
  intro u
  apply ContinuousLinearMap.ext
  intro v
  rw [actual_s3_native_bilinear_coordinate_slots s hs p y hc hy,
    actual_native_curried_alternating_two_evaluates_true_field,actual_two_contract_apply]
  change η y ![D.symm u,D.symm v] =
    η y (fun i : Fin 2 => D.symm ((![u,v] : Fin 2 → X) i))
  apply congrArg (fun a : Fin 2 → ActualS3Tangent y => η y a)
  funext i
  fin_cases i <;> rfl

theorem actual_s3_two_slot_hom_data_switch_with_true_derivative
    (η : ActualNativeAlternatingField 2) (p : S3)
    (hN : p ∈ actualNorth.source) (hS : p ∈ actualSouth.source) :
    actualTwoContract (actualNativeAltStereoPullback η 1 actualNorthSign (actualNorth p)) =
      actualStereoBilinearPullBoth
        (fderiv ℝ (actualStereoSwitch 1 actualNorthSign actualSouthSign : X → X) (actualNorth p))
        (actualTwoContract (actualNativeAltStereoPullback η (-1) actualSouthSign (actualSouth p))) := by
  let L := fderiv ℝ (actualStereoSwitch 1 actualNorthSign actualSouthSign : X → X) (actualNorth p)
  apply ContinuousLinearMap.ext
  intro u
  apply ContinuousLinearMap.ext
  intro v
  change actualTwoContract (actualNativeAltStereoPullback η 1 actualNorthSign (actualNorth p)) u v =
    actualTwoContract (actualNativeAltStereoPullback η (-1) actualSouthSign (actualSouth p)) (L u) (L v)
  rw [actual_two_contract_apply,actual_two_contract_apply]
  have h := actual_native_alt_pullbacks_always_agree_across_true_sphere η p hN hS ![u,v]
  change actualNativeAltStereoPullback η 1 actualNorthSign (actualNorth p) ![u,v] =
    actualNativeAltStereoPullback η (-1) actualSouthSign (actualSouth p)
      (fun i : Fin 2 => L ((![u,v] : Fin 2 → X) i)) at h
  have he : (fun i : Fin 2 => L ((![u,v] : Fin 2 → X) i)) = ![L u,L v] := by
    funext i
    fin_cases i <;> rfl
  rwa [he] at h

theorem actual_s3_curried_section_smooth_at_true_chart
    (η : ActualNativeAlternatingField 2) (s : ℝ) (hs : s^2 = 1) (p : S3)
    (hc : chartAt X p = actualStereo s hs)
    (hΩ : ContDiff ℝ ∞ (actualNativeAltStereoPullback η s hs)) :
    ContMDiffAt I₃ (ModelWithCorners.prod I₃ (𝓘(ℝ, StereoBilinear))) ∞ (actualNativeCurriedSection η) p := by
  refine (contMDiffAt_hom_bundle (F₁ := X) (E₁ := ActualS3Tangent)
    (F₂ := Cov) (E₂ := NativeCotangentFiber) (IB := I₃) (IM := I₃) (n := ∞)
    (actualNativeCurriedSection η)).2 ⟨contMDiffAt_id,?_⟩
  have hChart : ContMDiffAt I₃ (𝓘(ℝ, X)) ∞ (actualStereo s hs : S3 → X) p := by
    have hExt : ContMDiffAt I₃ (𝓘(ℝ, X)) ∞ (extChartAt I₃ p) p := contMDiffAt_extChartAt
    rwa [actual_s3_ext_chart_is_preferred_chart_map,hc] at hExt
  have hC : ContDiff ℝ ∞ (fun B : AltTwo => actualTwoContract B) :=
    ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := AltTwo) (F := X →L[ℝ] Cov) actualTwoContract
  have hA : ContDiff ℝ ∞ (fun x => actualTwoContract (actualNativeAltStereoPullback η s hs x)) :=
    hC.comp hΩ
  have hLocal : ContMDiffAt I₃ (𝓘(ℝ, StereoBilinear)) ∞ (fun y =>
      actualTwoContract (actualNativeAltStereoPullback η s hs (actualStereo s hs y))) p :=
    hA.contDiffAt.contMDiffAt.comp p hChart
  change ContMDiffAt I₃ (𝓘(ℝ, StereoBilinear)) ∞
    (fun y => ContinuousLinearMap.inCoordinates X ActualS3Tangent Cov NativeCotangentFiber
      p y p y (actualNativeCurriedAlternatingTwo η y)) p
  apply hLocal.congr_of_eventuallyEq
  have hp : p ∈ (actualStereo s hs).source := hc ▸ mem_chart_source X p
  filter_upwards [(actualStereo s hs).open_source.mem_nhds hp] with y hy
  rw [actual_s3_native_bilinear_inCoordinates_is_true_chart η s hs p y hc hy,
    actual_native_alt_stereo_pullback_at_covered_point]

theorem actual_s3_curried_two_form_smooth_from_two_true_chart_fields
    (η : ActualNativeAlternatingField 2)
    (hN : ContDiff ℝ ∞ (actualNativeAltStereoPullback η 1 actualNorthSign))
    (hS : ContDiff ℝ ∞ (actualNativeAltStereoPullback η (-1) actualSouthSign)) :
    ContMDiff I₃ (ModelWithCorners.prod I₃ (𝓘(ℝ, StereoBilinear))) ∞ (actualNativeCurriedSection η) := by
  classical
  intro p
  by_cases hp : p = actualPole 1 actualNorthSign
  · have hc : chartAt X p = actualStereo (-1) actualSouthSign := by
      change (if p = actualPole 1 actualNorthSign then actualSouth else actualNorth) = _
      rw [if_pos hp]
      rfl
    exact actual_s3_curried_section_smooth_at_true_chart η (-1) actualSouthSign p hc hS
  · have hc : chartAt X p = actualStereo 1 actualNorthSign := by
      change (if p = actualPole 1 actualNorthSign then actualSouth else actualNorth) = _
      rw [if_neg hp]
      rfl
    exact actual_s3_curried_section_smooth_at_true_chart η 1 actualNorthSign p hc hN

theorem actual_s3_smooth_compatible_two_forms_give_unique_native_skew_hom
    {ΩN ΩS : X → AltTwo}
    (hN : ContDiff ℝ ∞ ΩN) (hS : ContDiff ℝ ∞ ΩS)
    (h : actualTwoFormsAgreeAcrossTrueSphere 1 actualNorthSign actualSouthSign ΩN ΩS) :
    ∃! η : ActualNativeAlternatingField 2,
      actualNativeAltStereoPullback η 1 actualNorthSign = ΩN ∧
      actualNativeAltStereoPullback η (-1) actualSouthSign = ΩS ∧
      ContMDiff I₃ (ModelWithCorners.prod I₃ (𝓘(ℝ, StereoBilinear))) ∞ (actualNativeCurriedSection η) := by
  obtain ⟨η,⟨hηN,hηS⟩,hUnique⟩ := actual_native_alt_field_unique_from_agreeing_stereo_data
    (k := 2) (ΩN := ΩN) (ΩS := ΩS) h
  have hsN : ContDiff ℝ ∞ (actualNativeAltStereoPullback η 1 actualNorthSign) := by rwa [hηN]
  have hsS : ContDiff ℝ ∞ (actualNativeAltStereoPullback η (-1) actualSouthSign) := by rwa [hηS]
  refine ⟨η,⟨hηN,hηS,actual_s3_curried_two_form_smooth_from_two_true_chart_fields η hsN hsS⟩,?_⟩
  intro η' h'
  exact hUnique η' ⟨h'.1,h'.2.1⟩

#print axioms actual_stereo_skew_constraint_iff_slots
#print axioms actual_stereo_skew_subspace_closed
#print axioms actual_stereo_skew_projection_has_image_in_kernel
#print axioms actual_stereo_skew_projection_fixes_kernel
#print axioms actual_stereo_skew_projection_range_eq_kernel
#print axioms actual_stereo_two_slot_pull_preserves_skew
#print axioms actual_stereo_two_slot_pull_commutes_with_skew_projection
#print axioms actual_native_bilinear_from_stereo_slots
#print axioms actual_native_bilinear_from_chart_recovers_native_alternating_slots
#print axioms actual_native_curried_alternating_two_evaluates_true_field
#print axioms actual_native_curried_alternating_two_is_fiberwise_skew
#print axioms actual_s3_native_bilinear_coordinate_slots
#print axioms actual_s3_native_skew_iff_true_chart_in_closed_kernel
#print axioms actual_s3_native_bilinear_inCoordinates_is_true_chart
#print axioms actual_s3_two_slot_hom_data_switch_with_true_derivative
#print axioms actual_s3_curried_section_smooth_at_true_chart
#print axioms actual_s3_curried_two_form_smooth_from_two_true_chart_fields
#print axioms actual_s3_smooth_compatible_two_forms_give_unique_native_skew_hom
end CannasHarness.Smooth.Ch11ActualS3NativeTangent
