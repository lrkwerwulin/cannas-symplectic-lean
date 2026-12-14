import CannasHarness.Chapter17ActualHopfMixedPeriodStereoCovariance
import CannasHarness.Chapter11ActualS3NativeClosedTwoExactness

/-! The pure spatial time-zero term on the genuine S³ slice of the
actual Hopf product. The literal two-slot restriction is skew, smooth,
and covariant on the true stereo overlap. Closedness is the all-vertical
specialization of the given signed cyclic derivative. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 90000

noncomputable section
open Function Set
open scoped ContDiff Manifold

namespace CannasHarness.Ch17ActualHopf
open Smooth.Ch11ActualS3Stereo
open Smooth.Ch11ActualS3PrimitiveCoordinates
open Smooth.Ch11ActualS3RadialTwo
open Smooth.Ch11ActualS3NativeTangent
attribute [local instance] hopfProductCircleCharts hopfProductSphereCharts

local notation "Iₚ" => hopfRealProductModel

def HopfNativeFiberSkew (Ω : HopfProductNativeBilinearField) : Prop :=
  ∀ p (u v : TangentSpace Iₚ p), Ω p u v = -Ω p v u

def hopfClockSpatialBilinearReadout : HopfClockBilinear →L[ℝ] StereoBilinear :=
  let first := (ContinuousLinearMap.compL ℝ X3 HopfClockPlane
    (HopfClockPlane →L[ℝ] ℝ)).flip hopfClockVertical
  let flip₁ := (ContinuousLinearMap.flipₗᵢ ℝ X3 HopfClockPlane ℝ).toContinuousLinearEquiv.toContinuousLinearMap
  let second := (ContinuousLinearMap.compL ℝ X3 HopfClockPlane (X3 →L[ℝ] ℝ)).flip hopfClockVertical
  (actualStereoBilinearFlip.comp second).comp (flip₁.comp first)

theorem hopfClockSpatialBilinearReadout_slots (B : HopfClockBilinear) (u v : X3) :
    hopfClockSpatialBilinearReadout B u v = B (0,u) (0,v) := rfl

def hopfClockSpatialAltReadout : HopfClockBilinear →L[ℝ] AltTwo :=
  actualStereoBilinearToAltTwo.comp hopfClockSpatialBilinearReadout

def hopfClockZeroSpatialAlt (F : HopfClockPlane → HopfClockBilinear) (x : X3) : AltTwo :=
  hopfClockSpatialAltReadout (F (0,x))

theorem hopfClockZeroSpatialAlt_slots {F : HopfClockPlane → HopfClockBilinear}
    (hskew : ∀ p u v, F p u v = -F p v u) (x u v : X3) :
    hopfClockZeroSpatialAlt F x ![u,v] = F (0,x) (0,u) (0,v) := by
  rw [hopfClockZeroSpatialAlt,hopfClockSpatialAltReadout,ContinuousLinearMap.comp_apply,
    actual_stereo_bilinear_to_alt_two_on_slots,hopfClockSpatialBilinearReadout_slots,
    hopfClockSpatialBilinearReadout_slots]
  linarith only [hskew (0,x) (0,v) (0,u)]

theorem hopfClockZeroSpatialAlt_contDiff {F : HopfClockPlane → HopfClockBilinear}
    (hF : ContDiff ℝ ∞ F) : ContDiff ℝ ∞ (hopfClockZeroSpatialAlt F) := by
  have hE := ContinuousLinearMap.contDiff (𝕜:=ℝ) (E:=HopfClockBilinear)
    (F:=AltTwo) (n:=∞) hopfClockSpatialAltReadout
  exact hE.comp (hF.comp (contDiff_const.prodMk contDiff_id))

private def zeroAltEval (u v : X3) : AltTwo →L[ℝ] ℝ :=
  ((ContinuousLinearMap.apply ℝ ℝ v).comp
    (ContinuousLinearMap.apply ℝ Cov u)).comp actualTwoContract

private theorem zeroAltEval_apply (u v : X3) (B : AltTwo) : zeroAltEval u v B = B ![u,v] :=
  actual_two_contract_apply B u v

private def zeroBilinearEval (u v : X3) : HopfClockBilinear →L[ℝ] ℝ :=
  (ContinuousLinearMap.apply ℝ ℝ (hopfClockVertical v)).comp
    (ContinuousLinearMap.apply ℝ (HopfClockPlane →L[ℝ] ℝ) (hopfClockVertical u))

private theorem zeroBilinearEval_apply (u v : X3) (B : HopfClockBilinear) :
    zeroBilinearEval u v B = B (0,u) (0,v) := rfl

theorem hopfClockZeroSpatialAlt_fderiv_slots {F : HopfClockPlane → HopfClockBilinear}
    (hF : ContDiff ℝ ∞ F) (hskew : ∀ p u v, F p u v = -F p v u) (x a u v : X3) :
    fderiv ℝ (hopfClockZeroSpatialAlt F) x a ![u,v] = fderiv ℝ F (0,x) (0,a) (0,u) (0,v) := by
  let L := hopfClockZeroSpatialAlt F
  let E := zeroAltEval u v
  let Q := zeroBilinearEval u v
  let J := hopfClockVertical
  have hX : HasFDerivAt (fun y : X3 => (0,y)) J x := J.hasFDerivAt
  have hf := (hF.differentiable (by simp) (0,x)).hasFDerivAt
  have hFR : HasFDerivAt (fun y : X3 => F (0,y)) ((fderiv ℝ F (0,x)).comp J) x :=
    HasFDerivAt.comp (𝕜:=ℝ) (E:=X3) (F:=HopfClockPlane) (G:=HopfClockBilinear)
      (f:=fun y => (0,y)) (f':=J) (g:=F) (g':=fderiv ℝ F (0,x)) x hf hX
  have hL := ((hopfClockZeroSpatialAlt_contDiff hF).differentiable (by simp) x).hasFDerivAt
  have hE := ContinuousLinearMap.hasFDerivAt (𝕜:=ℝ) (E:=AltTwo) (F:=ℝ) (x:=L x) E
  have hQ := ContinuousLinearMap.hasFDerivAt (𝕜:=ℝ) (E:=HopfClockBilinear) (F:=ℝ) (x:=F (0,x)) Q
  have h1 := HasFDerivAt.comp (𝕜:=ℝ) (E:=X3) (F:=AltTwo) (G:=ℝ)
    (f:=L) (f':=fderiv ℝ L x) (g:=E) (g':=E) x hE hL
  have h2 := HasFDerivAt.comp (𝕜:=ℝ) (E:=X3) (F:=HopfClockBilinear) (G:=ℝ)
    (f:=fun y : X3 => F (0,y)) (f':=(fderiv ℝ F (0,x)).comp J) (g:=Q) (g':=Q) x hQ hFR
  have he : (E : AltTwo → ℝ) ∘ L = (Q : HopfClockBilinear → ℝ) ∘ (fun y : X3 => F (0,y)) := by
    funext y
    change zeroAltEval u v (hopfClockZeroSpatialAlt F y) = zeroBilinearEval u v (F (0,y))
    rw [zeroAltEval_apply,zeroBilinearEval_apply,hopfClockZeroSpatialAlt_slots hskew]
  rw [he] at h1
  have h := congrArg (fun D : X3 →L[ℝ] ℝ => D a) (h1.unique h2)
  simpa only [E,Q,L,J,ContinuousLinearMap.comp_apply,zeroAltEval_apply,zeroBilinearEval_apply,
    hopfClockVertical,ContinuousLinearMap.inr_apply] using h

theorem hopfClockZeroSpatialAlt_closed {F : HopfClockPlane → HopfClockBilinear}
    (hF : ContDiff ℝ ∞ F) (hskew : ∀ p u v, F p u v = -F p v u)
    (hC : HopfClockSignedClosed F) (x : X3) :
    actualCoordinateExteriorTwo (hopfClockZeroSpatialAlt F) x = 0 := by
  apply ContinuousAlternatingMap.ext
  intro w
  have he : (![w 0,w 1,w 2] : Fin 3 → X3) = w := by
    funext j
    fin_cases j <;> rfl
  rw [← he,actual_exterior_two_on_true_slots]
  rw [hopfClockZeroSpatialAlt_fderiv_slots hF hskew,hopfClockZeroSpatialAlt_fderiv_slots hF hskew,
    hopfClockZeroSpatialAlt_fderiv_slots hF hskew]
  exact hC (0,x) (0,w 0) (0,w 1) (0,w 2)

theorem hopfActualClockZeroSpatialAlt_overlap_slots
    (Ω : HopfProductNativeBilinearField) (hskew : HopfNativeFiberSkew Ω)
    (s : ℝ) (hs : s^2=1) (ht : (-s)^2=1) {x : X3} (hx : x ≠ 0) (u v : X3) :
    hopfClockZeroSpatialAlt (hopfClockPullback Ω s hs) x ![u,v] =
      hopfClockZeroSpatialAlt (hopfClockPullback Ω (-s) ht) (actualStereoSwitch s hs ht x)
        ![fderiv ℝ (actualStereoSwitch s hs ht : X3 → X3) x u,
          fderiv ℝ (actualStereoSwitch s hs ht : X3 → X3) x v] := by
  rw [hopfClockZeroSpatialAlt_slots (hopfClockPullback_skew Ω hskew s hs),
    hopfClockZeroSpatialAlt_slots (hopfClockPullback_skew Ω hskew (-s) ht),
    (actual_stereo_switch_true_fderiv s hs ht hx).fderiv,
    hopfClockPullback_stereo_covariance Ω s hs ht (p:=(0,x)) hx,
    ContinuousLinearMap.bilinearComp_apply,hopfClockStereoBlockJet_apply,
    hopfClockStereoBlockJet_apply]
  rfl

theorem hopfActualClockZeroSpatialAlt_true_agreement
    (Ω : HopfProductNativeBilinearField) (hskew : HopfNativeFiberSkew Ω) :
    ActualStereoAlternatingAgreement
      (hopfClockZeroSpatialAlt (hopfClockPullback Ω 1 actualNorthSign))
      (hopfClockZeroSpatialAlt (hopfClockPullback Ω (-1) actualSouthSign)) := by
  intro p hN hS u
  let x := actualNorth p
  have hxsrc : x ∈ (actualStereoSwitch 1 actualNorthSign actualSouthSign).source := by
    change x ∈ (actualNorth.symm.trans actualSouth).source
    rw [OpenPartialHomeomorph.trans_source]
    exact ⟨actualNorth.map_source hN,by
      change actualNorth.symm x ∈ actualSouth.source
      rwa [show actualNorth.symm x = p from actualNorth.left_inv hN]⟩
  have hx : x ≠ 0 := by
    change x ∈ ((actualStereo 1 actualNorthSign).symm.trans
      (actualStereo (-1) actualSouthSign)).source at hxsrc
    rwa [actual_stereo_transition_source 1 actualNorthSign actualSouthSign] at hxsrc
  have hy : actualStereoSwitch 1 actualNorthSign actualSouthSign x = actualSouth p := by
    change actualSouth (actualNorth.symm x) = actualSouth p
    rw [show actualNorth.symm x = p from actualNorth.left_inv hN]
  have h := hopfActualClockZeroSpatialAlt_overlap_slots Ω hskew
    1 actualNorthSign actualSouthSign hx (u 0) (u 1)
  rw [hy] at h
  let j := fderiv ℝ (actualStereoSwitch 1 actualNorthSign actualSouthSign : X3 → X3) x
  have heN : (![u 0,u 1] : Fin 2 → X3) = u := by
    funext i
    fin_cases i <;> rfl
  have heS : (![j (u 0),j (u 1)] : Fin 2 → X3) = fun i => j (u i) := by
    funext i
    fin_cases i <;> rfl
  change hopfClockZeroSpatialAlt (hopfClockPullback Ω 1 actualNorthSign) x ![u 0,u 1] =
    hopfClockZeroSpatialAlt (hopfClockPullback Ω (-1) actualSouthSign) (actualSouth p)
      ![j (u 0),j (u 1)] at h
  change hopfClockZeroSpatialAlt (hopfClockPullback Ω 1 actualNorthSign) x u =
    hopfClockZeroSpatialAlt (hopfClockPullback Ω (-1) actualSouthSign) (actualSouth p)
      (fun i => j (u i))
  rwa [heN,heS] at h

/-- The actual closed, smooth degree-two datum on the unchanged standard
sphere at clock 0, arising from the same original Hopf tensor. -/
def hopfActualClockZeroNativeTwoForm (Ω : HopfProductNativeBilinearField)
    (hNorth : ContDiff ℝ ∞ (hopfClockPullback Ω 1 actualNorthSign))
    (hSouth : ContDiff ℝ ∞ (hopfClockPullback Ω (-1) actualSouthSign)) (hskew : HopfNativeFiberSkew Ω) :
    ActualS3SmoothNativeTwoForm := by
  let N := hopfClockZeroSpatialAlt (hopfClockPullback Ω 1 actualNorthSign)
  let S := hopfClockZeroSpatialAlt (hopfClockPullback Ω (-1) actualSouthSign)
  let η := actualNativeAltFieldFromCharts N S
  have hN : actualNativeAltStereoPullback η 1 actualNorthSign = N :=
    actual_native_alt_pullback_recovers_matched_chart η 1 actualNorthSign N
      (actual_native_alt_field_matches_north N S)
  have hS : actualNativeAltStereoPullback η (-1) actualSouthSign = S :=
    actual_native_alt_pullback_recovers_matched_chart η (-1) actualSouthSign S
      (actual_native_alt_field_matches_south (hopfActualClockZeroSpatialAlt_true_agreement Ω hskew))
  apply Subtype.mk η
  exact (actual_s3_native_alt_two_smooth_iff_both_literal_atlas_pullbacks η).2
    ⟨hN.symm ▸ hopfClockZeroSpatialAlt_contDiff hNorth,
     hS.symm ▸ hopfClockZeroSpatialAlt_contDiff hSouth⟩

theorem hopfActualClockZeroNativeTwoForm_chart (Ω : HopfProductNativeBilinearField)
    (hNorth : ContDiff ℝ ∞ (hopfClockPullback Ω 1 actualNorthSign))
    (hSouth : ContDiff ℝ ∞ (hopfClockPullback Ω (-1) actualSouthSign)) (hskew : HopfNativeFiberSkew Ω) (s : ℝ) (hs : s^2=1) :
    actualNativeAltStereoPullback (hopfActualClockZeroNativeTwoForm Ω hNorth hSouth hskew).1 s hs =
      hopfClockZeroSpatialAlt (hopfClockPullback Ω s hs) := by
  let N := hopfClockZeroSpatialAlt (hopfClockPullback Ω 1 actualNorthSign)
  let S := hopfClockZeroSpatialAlt (hopfClockPullback Ω (-1) actualSouthSign)
  let η := actualNativeAltFieldFromCharts N S
  rcases sq_eq_one_iff.mp hs with hk | hk
  · subst s
    exact actual_native_alt_pullback_recovers_matched_chart η 1 actualNorthSign N
      (actual_native_alt_field_matches_north N S)
  · subst s
    exact actual_native_alt_pullback_recovers_matched_chart η (-1) actualSouthSign S
      (actual_native_alt_field_matches_south (hopfActualClockZeroSpatialAlt_true_agreement Ω hskew))

theorem hopfActualClockZeroNativeTwoForm_closed (Ω : HopfProductNativeBilinearField)
    (hNorth : ContDiff ℝ ∞ (hopfClockPullback Ω 1 actualNorthSign))
    (hSouth : ContDiff ℝ ∞ (hopfClockPullback Ω (-1) actualSouthSign)) (hskew : HopfNativeFiberSkew Ω)
    (hcNorth : HopfClockSignedClosed (hopfClockPullback Ω 1 actualNorthSign))
    (hcSouth : HopfClockSignedClosed (hopfClockPullback Ω (-1) actualSouthSign)) :
    actualS3NativeExteriorTwo (hopfActualClockZeroNativeTwoForm Ω hNorth hSouth hskew) = 0 := by
  apply (actual_s3_native_exterior_two_vanishes_iff_actual_chart_closure _).2
  intro s hs x
  rw [hopfActualClockZeroNativeTwoForm_chart Ω hNorth hSouth hskew s hs]
  rcases sq_eq_one_iff.mp hs with hk | hk
  · subst s
    exact hopfClockZeroSpatialAlt_closed hNorth
      (hopfClockPullback_skew Ω hskew 1 actualNorthSign) hcNorth x
  · subst s
    exact hopfClockZeroSpatialAlt_closed hSouth
      (hopfClockPullback_skew Ω hskew (-1) actualSouthSign) hcSouth x

local notation "I₃" => 𝓘(ℝ,X3)
local notation "I𝚌" => 𝓘(ℝ,HopfClockPlane)

def hopfClockZeroInclusion (p : S3) : HopfRealProduct :=
  (((0 : ℝ) : HopfUnitCircle),p)

theorem hopfClockZeroInclusion_contMDiff : ContMDiff I₃ Iₚ ∞ hopfClockZeroInclusion := by
  have hc : ContMDiff I₃ (𝓘(ℝ,ℝ)) ∞
      (fun _ : S3 => ((0 : ℝ) : HopfUnitCircle)) := contMDiff_const
  have hi : ContMDiff I₃ I₃ ∞ (id : S3 → S3) := contMDiff_id
  exact hc.prodMk hi

private theorem hopfClockZeroInclusion_sheet_slots (s : ℝ) (hs : s^2=1)
    (p : S3) (hp : p ∈ (actualStereo s hs).source) (v : ActualS3Tangent p) :
    mfderiv I𝚌 Iₚ (hopfClockSheet s hs) (0,actualStereo s hs p)
      (0,actualStereoNativeTangentChart s hs p hp v) =
    mfderiv I₃ Iₚ hopfClockZeroInclusion p v := by
  let a := actualStereo s hs
  let x := a p
  let J := hopfClockVertical
  let f := hopfClockSheet s hs
  have hJ : MDifferentiableAt I₃ I𝚌 J x := J.hasFDerivAt.differentiableAt.mdifferentiableAt
  have hJ' : mfderiv I₃ I𝚌 J x = J := by
    rw [mfderiv_eq_fderiv]
    exact J.hasFDerivAt.fderiv
  have hf : MDifferentiableAt I𝚌 Iₚ f (J x) :=
    (hopfClockSheet_contMDiff s hs).contMDiffAt.mdifferentiableAt (by simp)
  have hi : MDifferentiableAt I₃ Iₚ hopfClockZeroInclusion p :=
    hopfClockZeroInclusion_contMDiff.contMDiffAt.mdifferentiableAt (by simp)
  have ha : MDifferentiableAt I₃ I₃ (a.symm : X3 → S3) x :=
    (actual_stereo_is_genuine_manifold_chart s hs).mdifferentiableAt_symm (a.map_source hp)
  have hV := mfderiv_comp x hf hJ
  rw [hJ'] at hV
  have hA₀ := mfderiv_comp_of_eq (I:=I₃) (I':=I₃) (I'':=Iₚ)
    (x:=x) (y:=p) hi ha (a.left_inv hp)
  let D₀ (q : S3) : X3 →L[ℝ] HopfClockPlane := by
    change TangentSpace I₃ q →L[ℝ] TangentSpace Iₚ (hopfClockZeroInclusion q)
    exact mfderiv I₃ Iₚ hopfClockZeroInclusion q
  let Dchart : X3 →L[ℝ] X3 := by
    change TangentSpace I₃ x →L[ℝ] TangentSpace I₃ (a.symm x)
    exact mfderiv I₃ I₃ (a.symm : X3 → S3) x
  have hPoint := congrArg D₀ (a.left_inv hp)
  have hRebase := congrArg (fun D : X3 →L[ℝ] HopfClockPlane => D.comp Dchart) hPoint
  have hA := hA₀.trans hRebase
  have hC := hA.symm.trans hV
  let E := actualStereoNativeTangentChart s hs p hp
  have h := congrArg (fun D : X3 →L[ℝ] HopfClockPlane => D (E v)) hC
  change mfderiv I₃ Iₚ hopfClockZeroInclusion p
      (mfderiv I₃ I₃ (a.symm : X3 → S3) x (E v)) =
    mfderiv I𝚌 Iₚ f (0,x) (0,E v) at h
  have hE := actual_stereo_native_chart_reverse s hs p hp (E v)
  change E.symm (E v) = mfderiv I₃ I₃ (a.symm : X3 → S3) x (E v) at hE
  have hv : mfderiv I₃ I₃ (a.symm : X3 → S3) x (E v) = v :=
    hE.symm.trans (E.symm_apply_apply v)
  exact h.symm.trans (congrArg (fun y : X3 => D₀ p y) hv)

theorem hopfActualClockZeroNativeTwoForm_literal_pullback
    (Ω : HopfProductNativeBilinearField) (hNorth : ContDiff ℝ ∞ (hopfClockPullback Ω 1 actualNorthSign))
    (hSouth : ContDiff ℝ ∞ (hopfClockPullback Ω (-1) actualSouthSign))
    (hskew : HopfNativeFiberSkew Ω) (p : S3) (w : Fin 2 → ActualS3Tangent p) :
    (hopfActualClockZeroNativeTwoForm Ω hNorth hSouth hskew).1 p w =
      Ω (hopfClockZeroInclusion p)
        (mfderiv I₃ Iₚ hopfClockZeroInclusion p (w 0))
        (mfderiv I₃ Iₚ hopfClockZeroInclusion p (w 1)) := by
  obtain ⟨s,hs,hp⟩ : ∃ (s : ℝ) (hs : s^2=1), p ∈ (actualStereo s hs).source := by
    rcases actual_native_alt_chart_pair_covers_sphere p with hN | hS
    · exact ⟨1,actualNorthSign,hN⟩
    · exact ⟨-1,actualSouthSign,hS⟩
  let a := actualStereo s hs
  let E := actualStereoNativeTangentChart s hs p hp
  have hpoint : hopfClockSheet s hs (0,a p) = hopfClockZeroInclusion p := by
    apply Prod.ext
    · rfl
    · exact a.left_inv hp
  rw [actual_native_alt_value_is_recovered_from_its_chart_pullback
      (hopfActualClockZeroNativeTwoForm Ω hNorth hSouth hskew).1 s hs p hp,
      hopfActualClockZeroNativeTwoForm_chart Ω hNorth hSouth hskew s hs]
  change hopfClockZeroSpatialAlt (hopfClockPullback Ω s hs) (a p) (fun i => E (w i)) = _
  have hw : (fun i => E (w i)) = (![E (w 0),E (w 1)] : Fin 2 → X3) := by
    funext i
    fin_cases i <;> rfl
  rw [hw,hopfClockZeroSpatialAlt_slots (hopfClockPullback_skew Ω hskew s hs),hopfClockPullback_slots,
    hopfClockZeroInclusion_sheet_slots s hs p hp (w 0),
    hopfClockZeroInclusion_sheet_slots s hs p hp (w 1),hpoint]

#print axioms hopfClockZeroInclusion_contMDiff
#print axioms hopfActualClockZeroNativeTwoForm_literal_pullback

#print axioms hopfClockSpatialBilinearReadout_slots
#print axioms hopfClockZeroSpatialAlt_slots
#print axioms hopfClockZeroSpatialAlt_contDiff
#print axioms hopfClockZeroSpatialAlt_fderiv_slots
#print axioms hopfClockZeroSpatialAlt_closed
#print axioms hopfActualClockZeroSpatialAlt_overlap_slots
#print axioms hopfActualClockZeroSpatialAlt_true_agreement
#print axioms hopfActualClockZeroNativeTwoForm_chart
#print axioms hopfActualClockZeroNativeTwoForm_closed

end CannasHarness.Ch17ActualHopf
