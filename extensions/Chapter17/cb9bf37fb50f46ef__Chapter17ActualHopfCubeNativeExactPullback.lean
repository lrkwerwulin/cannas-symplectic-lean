import CannasHarness.Chapter17ActualHopfNativeChartCovectorSmoothness
import CannasHarness.Chapter17ActualHopfRealSignedExteriorNaturality
import CannasHarness.Chapter17ActualHopfSphereCubeCoordinates

/-! Pull back the very same global native Hopf primitive and original
bilinear tensor along the actual compactified cube. Every comparison
uses the true manifold derivative of that cube in both charts. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000

noncomputable section
open Set Filter Function
open scoped ContDiff Manifold Topology

namespace CannasHarness.Ch17ActualHopf
open Smooth.Ch11ActualS3Stereo
attribute [local instance] hopfProductCircleCharts hopfProductSphereCharts
local instance : IsManifold hopfRealProductModel ∞ HopfRealProduct := hopfRealProduct_isManifold
local notation "I₀" => 𝓘(ℝ,HopfClockPlane)
local notation "Iₚ" => hopfRealProductModel

def hopfNativeCovectorAlong (A : HopfNativeCotangentField)
    (P : HopfClockPlane → HopfRealProduct) (z : HopfClockPlane) : HopfClockCovector :=
  let C : HopfClockCovector := A (P z)
  let D : HopfClockPlane →L[ℝ] HopfClockPlane := mfderiv I₀ Iₚ P z
  C.comp D

def hopfNativeBilinearAlong (Ω : HopfProductNativeBilinearField)
    (P : HopfClockPlane → HopfRealProduct) (z : HopfClockPlane) : HopfClockBilinear :=
  let C : HopfClockBilinear := Ω (P z)
  let D : HopfClockPlane →L[ℝ] HopfClockPlane := mfderiv I₀ Iₚ P z
  C.bilinearComp D D

theorem hopfNativeCovectorAlong_slots (A : HopfNativeCotangentField)
    (P : HopfClockPlane → HopfRealProduct) (z u : HopfClockPlane) :
    hopfNativeCovectorAlong A P z u = A (P z) (mfderiv I₀ Iₚ P z u) := rfl

theorem hopfNativeBilinearAlong_slots (Ω : HopfProductNativeBilinearField)
    (P : HopfClockPlane → HopfRealProduct) (z u v : HopfClockPlane) :
    hopfNativeBilinearAlong Ω P z u v = Ω (P z) (mfderiv I₀ Iₚ P z u) (mfderiv I₀ Iₚ P z v) := rfl

private theorem hopfNativeMap_jet_via_sheet
    (P : HopfClockPlane → HopfRealProduct) (T : HopfClockPlane → HopfClockPlane)
    (s : ℝ) (hs : s^2=1) (z : HopfClockPlane)
    (hP : P =ᶠ[𝓝 z] hopfClockSheet s hs ∘ T) (hT : DifferentiableAt ℝ T z) :
    (mfderiv I₀ Iₚ P z : HopfClockPlane →L[ℝ] HopfClockPlane) =
      (hopfClockTangent s hs (T z)).comp (fderiv ℝ T z) := by
  have hS : MDifferentiableAt I₀ Iₚ (hopfClockSheet s hs) (T z) :=
    (hopfClockSheet_contMDiff s hs).contMDiffAt.mdifferentiableAt (by simp)
  have h := mfderiv_comp z hS hT.mdifferentiableAt
  rw [← hP.mfderiv_eq (I:=I₀) (I':=Iₚ),mfderiv_eq_fderiv] at h
  exact h

theorem hopfNativeCovectorAlong_via_actual_sheet (A : HopfNativeCotangentField)
    (P : HopfClockPlane → HopfRealProduct) (T : HopfClockPlane → HopfClockPlane)
    (s : ℝ) (hs : s^2=1) (z : HopfClockPlane)
    (hP : P =ᶠ[𝓝 z] hopfClockSheet s hs ∘ T) (hT : DifferentiableAt ℝ T z) :
    hopfNativeCovectorAlong A P z =
      hopfPlainPullCovector (hopfClockNativeCovectorPullback A s hs) T z := by
  let B (q : HopfRealProduct) : HopfClockCovector := A q
  let D : HopfClockPlane →L[ℝ] HopfClockPlane := mfderiv I₀ Iₚ P z
  let L := hopfClockTangent s hs (T z)
  have hb : B (P z) = B (hopfClockSheet s hs (T z)) := congrArg B hP.eq_of_nhds
  have hd : D = L.comp (fderiv ℝ T z) := hopfNativeMap_jet_via_sheet P T s hs z hP hT
  change (B (P z)).comp D = ((B (hopfClockSheet s hs (T z))).comp L).comp (fderiv ℝ T z)
  rw [hb,hd,ContinuousLinearMap.comp_assoc]

theorem hopfNativeBilinearAlong_via_actual_sheet (Ω : HopfProductNativeBilinearField)
    (P : HopfClockPlane → HopfRealProduct) (T : HopfClockPlane → HopfClockPlane)
    (s : ℝ) (hs : s^2=1) (z : HopfClockPlane)
    (hP : P =ᶠ[𝓝 z] hopfClockSheet s hs ∘ T) (hT : DifferentiableAt ℝ T z) :
    hopfNativeBilinearAlong Ω P z =
      hopfPlainPullBilinear (hopfClockPullback Ω s hs) T z := by
  let B (q : HopfRealProduct) : HopfClockBilinear := Ω q
  let D : HopfClockPlane →L[ℝ] HopfClockPlane := mfderiv I₀ Iₚ P z
  let L := hopfClockTangent s hs (T z)
  have hb : B (P z) = B (hopfClockSheet s hs (T z)) := congrArg B hP.eq_of_nhds
  have hd : D = L.comp (fderiv ℝ T z) := hopfNativeMap_jet_via_sheet P T s hs z hP hT
  change (B (P z)).bilinearComp D D =
    ((B (hopfClockSheet s hs (T z))).bilinearComp L L).bilinearComp (fderiv ℝ T z) (fderiv ℝ T z)
  rw [hb,hd]
  apply ContinuousLinearMap.ext
  intro u
  apply ContinuousLinearMap.ext
  intro v
  rfl

theorem hopfNativeAlong_exact_via_actual_sheet (A : HopfNativeCotangentField)
    (Ω : HopfProductNativeBilinearField)
    (P : HopfClockPlane → HopfRealProduct) (T : HopfClockPlane → HopfClockPlane)
    (s : ℝ) (hs : s^2=1) (z : HopfClockPlane)
    (hP : P =ᶠ[𝓝 z] hopfClockSheet s hs ∘ T)
    (hT : ∀ᶠ y in 𝓝 z, ContDiffAt ℝ ∞ T y)
    (hA : ContDiff ℝ ∞ (hopfClockNativeCovectorPullback A s hs))
    (hExt : hopfClockSignedExteriorOne (hopfClockNativeCovectorPullback A s hs) =
      hopfClockPullback Ω s hs) :
    ContDiffAt ℝ ∞ (hopfNativeCovectorAlong A P) z ∧
      hopfClockSignedExteriorOne (hopfNativeCovectorAlong A P) z = hopfNativeBilinearAlong Ω P z := by
  let B := hopfClockNativeCovectorPullback A s hs
  have hTz : ContDiffAt ℝ ∞ T z := hT.self_of_nhds
  have hHz : ContDiffAt ℝ ∞ B (T z) := hA.contDiffAt
  have hLocal : hopfNativeCovectorAlong A P =ᶠ[𝓝 z] hopfPlainPullCovector B T := by
    filter_upwards [hP.eventuallyEq_nhds,hT] with y hy hTy
    exact hopfNativeCovectorAlong_via_actual_sheet A P T s hs y hy
      (hTy.differentiableAt (by simp))
  refine ⟨(hopfPlainPullCovector_contDiffAt B T z hTz hHz).congr_of_eventuallyEq hLocal,?_⟩
  have hD := hLocal.fderiv_eq (𝕜:=ℝ)
  have hEq : hopfClockSignedExteriorOne (hopfNativeCovectorAlong A P) z =
      hopfClockSignedExteriorOne (hopfPlainPullCovector B T) z := by
    unfold hopfClockSignedExteriorOne
    rw [hD]
  have hTwo : ContDiffAt ℝ 2 T z := contDiffAt_infty.1 hTz 2
  have hNat := hopfSignedExteriorOne_plain_pull_naturality B T z hTwo (hHz.differentiableAt (by simp))
  have hPull := hopfNativeBilinearAlong_via_actual_sheet Ω P T s hs z hP
    (hTz.differentiableAt (by simp))
  change hopfClockSignedExteriorOne B = hopfClockPullback Ω s hs at hExt
  rw [hEq,hNat,hExt,←hPull]

private theorem hopfCubeNorthRemap_smooth_near {z : HopfClockPlane} (h : hopfCubePhi z.2 ≠ 0) :
    ∀ᶠ y in 𝓝 z, ContDiffAt ℝ ∞
      (Prod.map id hopfCubeNorthCoordinate : HopfClockPlane → HopfClockPlane) y := by
  let D := (hopfCubePhi ∘ Prod.snd : HopfClockPlane → ℝ) ⁻¹' ({0}ᶜ : Set ℝ)
  have ho : IsOpen D :=
    isOpen_compl_singleton.preimage (hopfCubePhi_contDiff.continuous.comp continuous_snd)
  filter_upwards [ho.mem_nhds (show z ∈ D from h)] with y hy
  exact contDiffAt_fst.prodMk ((hopfCubeNorthCoordinate_contDiffAt hy).comp y contDiffAt_snd)

private theorem hopfCubeSouthRemap_smooth_near {z : HopfClockPlane} (h : z.2 ≠ 0) :
    ∀ᶠ y in 𝓝 z, ContDiffAt ℝ ∞
      (Prod.map id hopfCubeSouthCoordinate : HopfClockPlane → HopfClockPlane) y := by
  let D := (Prod.snd : HopfClockPlane → X3) ⁻¹' ({0}ᶜ : Set X3)
  have ho : IsOpen D := isOpen_compl_singleton.preimage continuous_snd
  filter_upwards [ho.mem_nhds (show z ∈ D from h)] with y hy
  exact contDiffAt_fst.prodMk ((hopfCubeSouthCoordinate_contDiffAt hy).comp y contDiffAt_snd)

theorem hopfActualCube_same_native_primitive_pullback (A : HopfNativeCotangentField)
    (Ω : HopfProductNativeBilinearField)
    (hA : ContMDiff Iₚ hopfNativeCotangentModel ∞ (hopfNativeCotangentSection A))
    (hExt : ∀ (s : ℝ) (hs : s^2=1),
      hopfClockSignedExteriorOne (hopfClockNativeCovectorPullback A s hs) =
        hopfClockPullback Ω s hs) :
    let B := hopfNativeCovectorAlong A hopfCompactifiedCubeMap
    let C := hopfNativeBilinearAlong Ω hopfCompactifiedCubeMap
    ContDiff ℝ ∞ B ∧ hopfClockSignedExteriorOne B = C ∧
      ContDiff ℝ ∞ C ∧ HopfClockSignedClosed C := by
  let B := hopfNativeCovectorAlong A hopfCompactifiedCubeMap
  let C := hopfNativeBilinearAlong Ω hopfCompactifiedCubeMap
  have hh (z : HopfClockPlane) : ContDiffAt ℝ ∞ B z ∧ hopfClockSignedExteriorOne B z = C z := by
    by_cases hφ : hopfCubePhi z.2 = 0
    · have hx : z.2 ≠ 0 := by
        intro hz
        rw [hz,hopfCubePhi_zero] at hφ
        norm_num at hφ
      exact hopfNativeAlong_exact_via_actual_sheet A Ω hopfCompactifiedCubeMap
        (Prod.map id hopfCubeSouthCoordinate) (-1) actualSouthSign z
        (hopfCompactifiedCubeMap_south_eventually hx) (hopfCubeSouthRemap_smooth_near hx)
        (hopfActual_clock_pullbacks_smooth_of_native_covector A hA (-1) actualSouthSign)
        (hExt (-1) actualSouthSign)
    · exact hopfNativeAlong_exact_via_actual_sheet A Ω hopfCompactifiedCubeMap
        (Prod.map id hopfCubeNorthCoordinate) 1 actualNorthSign z
        (hopfCompactifiedCubeMap_north_eventually hφ) (hopfCubeNorthRemap_smooth_near hφ)
        (hopfActual_clock_pullbacks_smooth_of_native_covector A hA 1 actualNorthSign)
        (hExt 1 actualNorthSign)
  have hB : ContDiff ℝ ∞ B := contDiff_iff_contDiffAt.2 fun z => (hh z).1
  have hC : hopfClockSignedExteriorOne B = C := funext fun z => (hh z).2
  refine ⟨hB,hC,?_⟩
  change ContDiff ℝ ∞ C ∧ HopfClockSignedClosed C
  rw [←hC]
  exact ⟨hopfClockSignedExteriorOne_real_smooth B hB,hopfClockSignedExteriorOne_real_square_zero B hB⟩

theorem hopfActualCube_literal_closed_twoTensor_pullback_is_exact (Ω : HopfProductNativeBilinearField)
    (hN : ContDiff ℝ ∞ (hopfClockPullback Ω 1 actualNorthSign))
    (hS : ContDiff ℝ ∞ (hopfClockPullback Ω (-1) actualSouthSign))
    (hk : HopfNativeFiberSkew Ω)
    (hcN : HopfClockSignedClosed (hopfClockPullback Ω 1 actualNorthSign))
    (hcS : HopfClockSignedClosed (hopfClockPullback Ω (-1) actualSouthSign)) :
    ∃ A : HopfNativeCotangentField,
      ContMDiff Iₚ hopfNativeCotangentModel ∞ (hopfNativeCotangentSection A) ∧
      let B := hopfNativeCovectorAlong A hopfCompactifiedCubeMap
      let C := hopfNativeBilinearAlong Ω hopfCompactifiedCubeMap
      ContDiff ℝ ∞ B ∧ hopfClockSignedExteriorOne B = C ∧
        ContDiff ℝ ∞ C ∧ HopfClockSignedClosed C := by
  obtain ⟨A,hA,hd⟩ := hopfActual_closed_twoTensor_has_native_smooth_primitive Ω hN hS hk hcN hcS
  exact ⟨A,hA,hopfActualCube_same_native_primitive_pullback A Ω hA hd⟩

#print axioms hopfNativeCovectorAlong_slots
#print axioms hopfNativeBilinearAlong_slots
#print axioms hopfNativeCovectorAlong_via_actual_sheet
#print axioms hopfNativeBilinearAlong_via_actual_sheet
#print axioms hopfNativeAlong_exact_via_actual_sheet
#print axioms hopfActualCube_same_native_primitive_pullback
#print axioms hopfActualCube_literal_closed_twoTensor_pullback_is_exact

end CannasHarness.Ch17ActualHopf
