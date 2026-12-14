import CannasHarness.Chapter11ActualS3StereoBilinearAltTwoModel

/-! A genuine native alternating two-form whose actual curried nested
Hom section is smooth has smooth literal coordinates in both genuine
stereographic charts. Use the real half-antisymmetrization of preferred
bundle coordinates and the true inverse tangent derivative transition
in the other chart, without installing a smooth Alt² stock bundle. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1500000

noncomputable section
namespace CannasHarness.Smooth.Ch11ActualS3NativeTangent
open Ch11ActualS3Stereo Ch11ActualS3PrimitiveCoordinates Ch11ActualS3RadialTwo
open Set Filter Function Bundle
open scoped Manifold ContDiff Topology

local instance ch11SmoothAltTwoRecovery_chartedSpace : ChartedSpace X S3 := actualS3TwoChartedSpace
local instance ch11SmoothAltTwoRecovery_isManifold : IsManifold (𝓘(ℝ, X)) ∞ S3 :=
  actual_standard_s3_is_manifold_two_stereographic
local notation "I₃" => 𝓘(ℝ, X)

abbrev ActualS3NativeAltTwoSmooth (η : ActualNativeAlternatingField 2) : Prop :=
  ContMDiff I₃ (ModelWithCorners.prod I₃ (𝓘(ℝ, StereoBilinear))) ∞ (actualNativeCurriedSection η)

private theorem preferred_is_original_stereo_or_opposite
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
    · exact Or.inr (by simpa only [neg_neg] using hn)
    · exact Or.inl hs'

theorem actual_s3_native_alt_two_pullback_smooth_at_preferred
    {η : ActualNativeAlternatingField 2} (hη : ActualS3NativeAltTwoSmooth η)
    (s : ℝ) (hs : s^2 = 1) (p : S3) (hc : chartAt X p = actualStereo s hs) :
    ContDiffAt ℝ ∞ (actualNativeAltStereoPullback η s hs) (actualStereo s hs p) := by
  let a := actualStereo s hs
  let G : S3 → StereoBilinear := fun y => ContinuousLinearMap.inCoordinates X ActualS3Tangent
    Cov NativeCotangentFiber p y p y (actualNativeCurriedAlternatingTwo η y)
  have hG : ContMDiffAt I₃ (𝓘(ℝ, StereoBilinear)) ∞ G p :=
    ((contMDiffAt_hom_bundle (F₁ := X) (E₁ := ActualS3Tangent)
      (F₂ := Cov) (E₂ := NativeCotangentFiber) (IB := I₃) (IM := I₃) (n := ∞)
      (actualNativeCurriedSection η)).1 (hη p)).2
  have hp : p ∈ a.source := by
    change p ∈ (actualStereo s hs).source
    exact hc ▸ mem_chart_source X p
  have hgq : ContMDiffAt I₃ (𝓘(ℝ, StereoBilinear)) ∞ G (a.symm (a p)) := by rwa [a.left_inv hp]
  have ha : a ∈ atlas X S3 := ⟨s,hs,rfl⟩
  have hm := IsManifold.subset_maximalAtlas (I := I₃) (n := ∞) ha
  have hi : ContMDiffAt I₃ I₃ ∞ (a.symm : X → S3) (a p) :=
    contMDiffAt_symm_of_mem_maximalAtlas hm (a.map_source hp)
  have hC : ContDiffAt ℝ ∞ (G ∘ (a.symm : X → S3)) (a p) := (hgq.comp (a p) hi).contDiffAt
  have hK : ContDiff ℝ ∞ (fun b : StereoBilinear => actualStereoBilinearToAltTwo b) :=
    ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := X →L[ℝ] Cov) (F := AltTwo) actualStereoBilinearToAltTwo
  have hL : ContDiffAt ℝ ∞ (fun x => actualStereoBilinearToAltTwo (G (a.symm x))) (a p) :=
    hK.contDiffAt.comp (a p) hC
  have he : (fun x => actualStereoBilinearToAltTwo (G (a.symm x))) =
      actualNativeAltStereoPullback η s hs := by
    funext x
    let q := a.symm x
    have hx : x ∈ a.target := by simp only [a,actual_stereo_target,mem_univ]
    have hq : q ∈ a.source := a.symm.map_source hx
    have hGq : G q = actualTwoContract (actualNativeAltInStereoAtPoint η s hs q hq) :=
      actual_s3_native_bilinear_inCoordinates_is_true_chart η s hs p q hc hq
    have hPB : actualNativeAltStereoPullback η s hs x = actualNativeAltInStereoAtPoint η s hs q hq := by
      calc
        _ = actualNativeAltStereoPullback η s hs (a q) :=
          congrArg (actualNativeAltStereoPullback η s hs) (a.right_inv hx).symm
        _ = _ := actual_native_alt_stereo_pullback_at_covered_point η s hs q hq
    change actualStereoBilinearToAltTwo (G q) = _
    rw [hGq,actual_stereo_alt_two_model_left_inverse,hPB]
  rwa [he] at hL

private theorem actual_alt_two_native_overlap_at_same_point
    (η : ActualNativeAlternatingField 2) (s : ℝ) (hs : s^2 = 1) (ht : (-s)^2 = 1)
    (p : S3) (hp : p ∈ (actualStereo s hs).source) (hq : p ∈ (actualStereo (-s) ht).source) :
    actualNativeAltStereoPullback η s hs (actualStereo s hs p) =
      (actualNativeAltStereoPullback η (-s) ht (actualStereo (-s) ht p)).compContinuousLinearMap
        (fderiv ℝ (actualStereoSwitch s hs ht : X → X) (actualStereo s hs p)) := by
  rw [actual_native_alt_stereo_pullback_at_covered_point η s hs p hp,
    actual_native_alt_stereo_pullback_at_covered_point η (-s) ht p hq]
  let D₁ := actualStereoNativeTangentChart s hs p hp
  let D₂ := actualStereoNativeTangentChart (-s) ht p hq
  let J := fderiv ℝ (actualStereoSwitch s hs ht : X → X) (actualStereo s hs p)
  apply ContinuousAlternatingMap.ext
  intro u
  change η p (fun i => D₁.symm (u i)) = η p (fun i => D₂.symm (J (u i)))
  have hJ (z : X) : J z = D₂ (D₁.symm z) :=
    congrArg (fun L : X →L[ℝ] X => L z) (actual_stereo_overlap_native_tangent_equiv_chain s hs ht p hp hq)
  apply congrArg (fun v : Fin 2 → ActualS3Tangent p => η p v)
  funext i
  rw [hJ,ContinuousLinearEquiv.symm_apply_apply]

private theorem actual_alt_two_native_overlap_on_puncture
    (η : ActualNativeAlternatingField 2) (s : ℝ) (hs : s^2 = 1) (ht : (-s)^2 = 1) :
    EqOn (actualNativeAltStereoPullback η s hs)
      (actualCoordinatePullTwo (actualStereoSwitch s hs ht : X → X)
        (actualNativeAltStereoPullback η (-s) ht)) ({0}ᶜ : Set X) := by
  intro x hx
  let a := actualStereo s hs
  let b := actualStereo (-s) ht
  let p := a.symm x
  have hxa : x ∈ a.target := by simp only [a,actual_stereo_target,mem_univ]
  have hp : p ∈ a.source := a.symm.map_source hxa
  have hxt : x ∈ (a.symm.trans b).source := by
    rw [show (a.symm.trans b).source = ({0}ᶜ : Set X) from actual_stereo_transition_source s hs ht]
    exact hx
  have hq : p ∈ b.source := by
    rw [OpenPartialHomeomorph.trans_source] at hxt
    exact hxt.2
  have hax : a p = x := a.right_inv hxa
  have h := actual_alt_two_native_overlap_at_same_point η s hs ht p hp hq
  change actualNativeAltStereoPullback η s hs (a p) =
    (actualNativeAltStereoPullback η (-s) ht (b p)).compContinuousLinearMap
      (fderiv ℝ (actualStereoSwitch s hs ht : X → X) (a p)) at h
  rw [hax] at h
  exact h

private def actualStereoBilinearRightSlot : (X →L[ℝ] X) →L[ℝ] Cov →L[ℝ] Cov :=
  (ContinuousLinearMap.compL ℝ X X ℝ).flip

private theorem actual_curried_two_pullback_slots (J : X →L[ℝ] X) (Ω : AltTwo) :
    (actualStereoBilinearRightSlot J).comp ((actualTwoContract Ω).comp J) =
      actualTwoContract (Ω.compContinuousLinearMap J) := by
  apply ContinuousLinearMap.ext
  intro u
  apply ContinuousLinearMap.ext
  intro v
  change actualTwoContract Ω (J u) (J v) = actualTwoContract (Ω.compContinuousLinearMap J) u v
  rw [actual_two_contract_apply,actual_two_contract_apply]
  change Ω ![J u,J v] = Ω (fun i : Fin 2 => J ((![u,v] : Fin 2 → X) i))
  apply congrArg (fun w : Fin 2 → X => Ω w)
  funext i
  fin_cases i <;> rfl

private theorem actual_alt_two_local_smooth_double_pullback
    {F : X → X} {Ω : X → AltTwo} {x : X}
    (hF : ContDiffAt ℝ ∞ F x) (hΩ : ContDiffAt ℝ ∞ Ω (F x)) :
    ContDiffAt ℝ ∞ (actualCoordinatePullTwo F Ω) x := by
  let J := fderiv ℝ F
  let R : (X →L[ℝ] X) →L[ℝ] Cov →L[ℝ] Cov := actualStereoBilinearRightSlot
  have hJ : ContDiffAt ℝ ∞ J x := hF.fderiv_right (by simp)
  have hR : ContDiff ℝ ∞ (fun T : X →L[ℝ] X => R T) :=
    ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := X →L[ℝ] X) (F := Cov →L[ℝ] Cov) R
  have hK : ContDiff ℝ ∞ (fun A : AltTwo => actualTwoContract A) :=
    ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := AltTwo) (F := X →L[ℝ] Cov) actualTwoContract
  have hL : ContDiff ℝ ∞ (fun b : StereoBilinear => actualStereoBilinearToAltTwo b) :=
    ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := X →L[ℝ] Cov) (F := AltTwo) actualStereoBilinearToAltTwo
  have hP : ContDiffAt ℝ ∞ (fun y => R (J y)) x := hR.contDiffAt.comp x hJ
  have hA : ContDiffAt ℝ ∞ (fun y => actualTwoContract (Ω (F y))) x :=
    hK.contDiffAt.comp x (hΩ.comp x hF)
  have hT : ContDiffAt ℝ ∞ (fun y => (R (J y)).comp ((actualTwoContract (Ω (F y))).comp (J y))) x :=
    hP.clm_comp (hA.clm_comp hJ)
  have hh : ContDiffAt ℝ ∞ (fun y => actualStereoBilinearToAltTwo
      ((R (J y)).comp ((actualTwoContract (Ω (F y))).comp (J y)))) x :=
    hL.contDiffAt.comp x hT
  have he : (fun y => actualStereoBilinearToAltTwo
      ((R (J y)).comp ((actualTwoContract (Ω (F y))).comp (J y)))) = actualCoordinatePullTwo F Ω := by
    funext y
    change actualStereoBilinearToAltTwo ((actualStereoBilinearRightSlot (J y)).comp
      ((actualTwoContract (Ω (F y))).comp (J y))) = _
    rw [actual_curried_two_pullback_slots,actual_stereo_alt_two_model_left_inverse]
    rfl
  rwa [he] at hh

theorem actual_s3_native_alt_two_pullback_smooth_at_opposite
    {η : ActualNativeAlternatingField 2} (hη : ActualS3NativeAltTwoSmooth η)
    (s : ℝ) (hs : s^2 = 1) (ht : (-s)^2 = 1) (x : X)
    (hc : chartAt X ((actualStereo s hs).symm x) = actualStereo (-s) ht) :
    ContDiffAt ℝ ∞ (actualNativeAltStereoPullback η s hs) x := by
  let a := actualStereo s hs
  let b := actualStereo (-s) ht
  let p := a.symm x
  let F := (actualStereoSwitch s hs ht : X → X)
  have hc' : chartAt X p = actualStereo (-s) ht := hc
  have hxT : x ∈ a.target := by simp only [a,actual_stereo_target,mem_univ]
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
  let G := actualNativeAltStereoPullback η (-s) ht
  have hF : ContDiffAt ℝ ∞ F x := actual_stereo_switch_contDiffAt s hs ht hx
  have hG : ContDiffAt ℝ ∞ G (F x) :=
    actual_s3_native_alt_two_pullback_smooth_at_preferred hη (-s) ht p hc'
  have hQ : ContDiffAt ℝ ∞ (actualCoordinatePullTwo F G) x :=
    actual_alt_two_local_smooth_double_pullback hF hG
  have he : actualNativeAltStereoPullback η s hs =ᶠ[𝓝 x] actualCoordinatePullTwo F G := by
    filter_upwards [isClosed_singleton.isOpen_compl.mem_nhds
      (show x ∈ ({0}ᶜ : Set X) from hx)] with y hy
    exact actual_alt_two_native_overlap_on_puncture η s hs ht hy
  exact hQ.congr_of_eventuallyEq he

theorem actual_s3_native_smooth_alt_two_has_smooth_literal_atlas_pullback
    {η : ActualNativeAlternatingField 2} (hη : ActualS3NativeAltTwoSmooth η)
    (s : ℝ) (hs : s^2 = 1) :
    ContDiff ℝ ∞ (actualNativeAltStereoPullback η s hs) := by
  refine contDiff_iff_contDiffAt.mpr ?_
  intro x
  let a := actualStereo s hs
  let p := a.symm x
  have hx : x ∈ a.target := by simp only [a,actual_stereo_target,mem_univ]
  have hax : a p = x := a.right_inv hx
  have ht : (-s)^2 = 1 := by simpa only [neg_sq] using hs
  rcases preferred_is_original_stereo_or_opposite s hs ht p with hc | hc
  · rw [← hax]
    exact actual_s3_native_alt_two_pullback_smooth_at_preferred hη s hs p hc
  · exact actual_s3_native_alt_two_pullback_smooth_at_opposite hη s hs ht x hc

theorem actual_s3_native_alt_two_smooth_iff_both_literal_atlas_pullbacks
    (η : ActualNativeAlternatingField 2) :
    ActualS3NativeAltTwoSmooth η ↔
      ContDiff ℝ ∞ (actualNativeAltStereoPullback η 1 actualNorthSign) ∧
        ContDiff ℝ ∞ (actualNativeAltStereoPullback η (-1) actualSouthSign) :=
  ⟨fun h => ⟨actual_s3_native_smooth_alt_two_has_smooth_literal_atlas_pullback h 1 actualNorthSign,
    actual_s3_native_smooth_alt_two_has_smooth_literal_atlas_pullback h (-1) actualSouthSign⟩,
    fun h => actual_s3_curried_two_form_smooth_from_two_true_chart_fields η h.1 h.2⟩

#print axioms actual_s3_native_alt_two_pullback_smooth_at_preferred
#print axioms actual_s3_native_alt_two_pullback_smooth_at_opposite
#print axioms actual_s3_native_smooth_alt_two_has_smooth_literal_atlas_pullback
#print axioms actual_s3_native_alt_two_smooth_iff_both_literal_atlas_pullbacks
end CannasHarness.Smooth.Ch11ActualS3NativeTangent
