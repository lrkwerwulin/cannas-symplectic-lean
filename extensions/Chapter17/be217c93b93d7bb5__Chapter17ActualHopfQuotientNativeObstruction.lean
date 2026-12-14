import CannasHarness.Chapter17ActualHopfQuotientClockComparison
import CannasHarness.Chapter17ActualHopfClockGridStokesObstruction

/-! The original Hopf complex dilation quotient, with the real smooth
structure of its literal complex annular charts, has no native smooth
closed skew nondegenerate real two-tensor. This transports the previous
verified grid obstruction; it does not rebuild the grid or use a stock
de Rham or Betti-number assertion. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1900000

noncomputable section
open Set Filter Function
open scoped ContDiff Manifold Topology

namespace CannasHarness.Ch17ActualHopf
open Smooth.Ch11ActualS3Stereo
attribute [local instance] hopfProductCircleCharts hopfProductSphereCharts
local instance : IsManifold hopfRealProductModel ∞ HopfRealProduct := hopfRealProduct_isManifold
local notation "I𝒞" => 𝓘(ℝ,HopfComplexTwo)
local notation "Iₚ" => hopfRealProductModel

theorem hopfProductNativeInverseDeriv_bijective (p : HopfRealProduct) :
    Bijective (mfderiv Iₚ I𝒞 hopfRealProductDiffeomorph.symm p) := by
  let F : HopfRealProduct → ActualHopfSurface := hopfRealProductDiffeomorph.symm
  let G : ActualHopfSurface → HopfRealProduct := hopfRealProductDiffeomorph
  let q := F p
  let D (x : HopfRealProduct) : HopfClockPlane →L[ℝ] HopfComplexTwo := mfderiv Iₚ I𝒞 F x
  let K : HopfComplexTwo →L[ℝ] HopfClockPlane := mfderiv I𝒞 Iₚ G q
  have hF (x : HopfRealProduct) : MDifferentiableAt Iₚ I𝒞 F x :=
    hopfRealProductDiffeomorph.symm.contMDiff.contMDiffAt.mdifferentiableAt (by simp)
  have hG : MDifferentiableAt I𝒞 Iₚ G q :=
    hopfRealProductDiffeomorph.contMDiff.contMDiffAt.mdifferentiableAt (by simp)
  have hg : G q=p := hopfRealProductDiffeomorph.apply_symm_apply p
  have hFG : G ∘ F = id := funext fun x => hopfRealProductDiffeomorph.apply_symm_apply x
  have hGF : F ∘ G = id := funext fun x => hopfRealProductDiffeomorph.symm_apply_apply x
  have h1 := mfderiv_comp p hG (hF p)
  have h2 := mfderiv_comp q (hF (G q)) hG
  rw [hFG,mfderiv_id] at h1
  rw [hGF,mfderiv_id] at h2
  change ContinuousLinearMap.id ℝ HopfClockPlane = K.comp (D p) at h1
  change ContinuousLinearMap.id ℝ HopfComplexTwo = (D (G q)).comp K at h2
  rw [hg] at h2
  have hL : LeftInverse K (D p) := fun x =>
    congrArg (fun L : HopfClockPlane →L[ℝ] HopfClockPlane => L x) h1.symm
  have hR : RightInverse K (D p) := fun x =>
    congrArg (fun L : HopfComplexTwo →L[ℝ] HopfComplexTwo => L x) h2.symm
  exact ⟨hL.injective,hR.surjective⟩

theorem hopfOriginalToProduct_preserves_native_skew (Ω : HopfOriginalNativeBilinearField)
    (hΩ : HopfOriginalNativeSkew Ω) :
    HopfNativeFiberSkew (hopfOriginalToProductPullTwo Ω) := fun p u v =>
  let D := mfderiv Iₚ I𝒞 hopfRealProductDiffeomorph.symm p
  hΩ (hopfRealProductDiffeomorph.symm p) (D u) (D v)

theorem hopfOriginalToProduct_preserves_native_nondegenerate (Ω : HopfOriginalNativeBilinearField)
    (hΩ : HopfOriginalNativeNondegenerate Ω) :
    HopfNativeFiberNondegenerate (hopfOriginalToProductPullTwo Ω) := by
  intro p u hu
  let q := hopfRealProductDiffeomorph.symm p
  let D := mfderiv Iₚ I𝒞 hopfRealProductDiffeomorph.symm p
  have hD : Bijective D := hopfProductNativeInverseDeriv_bijective p
  have h : D u=0 := hΩ q (D u) fun v => by
    obtain ⟨w,rfl⟩ := hD.2 v
    exact hu w
  exact hD.1 (h.trans D.map_zero.symm)

theorem hopfOriginalToProduct_preserves_original_smooth_charts (Ω : HopfOriginalNativeBilinearField)
    (hΩ : HopfOriginalNativeSmooth Ω) (s : ℝ) (hs : s^2=1) :
    ContDiff ℝ ∞ (hopfClockPullback (hopfOriginalToProductPullTwo Ω) s hs) := by
  apply contDiff_iff_contDiffAt.2
  intro z
  let T := hopfProductInverseExpr s
  let B := hopfOriginalChartPulledTwo Ω z.1
  have hz := hopfClockSheet_mem_matching_target s hs z
  have hw : T z ∈ (hopfComplexChart z.1).target :=
    (hopfOriginalInverseClockChart_matching z.1 s hs z hz).2.1
  have hB : ContDiffAt ℝ ∞ B (T z) :=
    (hΩ z.1).contDiffAt ((hopfComplexChart z.1).open_target.mem_nhds hw)
  have hT : ContDiffAt ℝ ∞ T z := (hopfOriginalInverseExpr_native_smooth s).contDiffAt
  exact (hopfRealPlainPullTwo_contDiffAt B T z hT hB).congr_of_eventuallyEq
    (hopfOriginalToProduct_clock_pullback_eventual Ω s hs z)

theorem hopfOriginalToProduct_preserves_original_signed_closed_charts
    (Ω : HopfOriginalNativeBilinearField)
    (hS : HopfOriginalNativeSmooth Ω) (hSkew : HopfOriginalNativeSkew Ω)
    (hC : HopfOriginalNativeSignedClosed Ω) (s : ℝ) (hs : s^2=1) :
    HopfClockSignedClosed (hopfClockPullback (hopfOriginalToProductPullTwo Ω) s hs) := by
  intro z u v w
  let T := hopfProductInverseExpr s
  let B := hopfOriginalChartPulledTwo Ω z.1
  have hz := hopfClockSheet_mem_matching_target s hs z
  have hw : T z ∈ (hopfComplexChart z.1).target :=
    (hopfOriginalInverseClockChart_matching z.1 s hs z hz).2.1
  have hB : ContDiffAt ℝ ∞ B (T z) :=
    (hS z.1).contDiffAt ((hopfComplexChart z.1).open_target.mem_nhds hw)
  have hT : ContDiffAt ℝ 2 T z := contDiffAt_infty.1 (hopfOriginalInverseExpr_native_smooth s).contDiffAt 2
  have hSk : ∀ a b, B (T z) a b = -B (T z) b a :=
    hopfOriginal_signed_chart_pullback_skew Ω hSkew z.1 (T z)
  have hP := hopfReal_signed_two_closed_pullback_at B T z hT (hB.differentiableAt (by simp))
    hSk (hC z.1 (T z) hw)
  have hd := (hopfOriginalToProduct_clock_pullback_eventual Ω s hs z).fderiv_eq (𝕜:=ℝ)
  change hopfRealSignedTwoExterior (hopfClockPullback (hopfOriginalToProductPullTwo Ω) s hs) z u v w = 0
  unfold hopfRealSignedTwoExterior
  rw [hd]
  exact hP u v w

theorem hopfOriginalActualDilationQuotient_no_native_nondegenerate_closed_twoTensor
    (Ω : HopfOriginalNativeBilinearField) (hS : HopfOriginalNativeSmooth Ω)
    (hK : HopfOriginalNativeSkew Ω) (hC : HopfOriginalNativeSignedClosed Ω) :
    ¬ HopfOriginalNativeNondegenerate Ω := by
  intro hD
  have hSm := hopfOriginalToProduct_preserves_original_smooth_charts Ω hS
  have hCl := hopfOriginalToProduct_preserves_original_signed_closed_charts Ω hS hK hC
  exact hopfActualRealProduct_no_native_closed_nondegenerate_twoTensor
    (hopfOriginalToProductPullTwo Ω) (hSm 1 actualNorthSign) (hSm (-1) actualSouthSign)
    (hopfOriginalToProduct_preserves_native_skew Ω hK) (hCl 1 actualNorthSign) (hCl (-1) actualSouthSign)
    (hopfOriginalToProduct_preserves_native_nondegenerate Ω hD)

theorem hopfOriginalActualDilationQuotient_no_native_symplectic_tensor :
    ¬ ∃ Ω : HopfOriginalNativeBilinearField,
      HopfOriginalNativeSmooth Ω ∧ HopfOriginalNativeSkew Ω ∧
      HopfOriginalNativeSignedClosed Ω ∧ HopfOriginalNativeNondegenerate Ω := by
  rintro ⟨Ω,hS,hK,hC,hD⟩
  exact hopfOriginalActualDilationQuotient_no_native_nondegenerate_closed_twoTensor Ω hS hK hC hD

#print axioms hopfProductNativeInverseDeriv_bijective
#print axioms hopfOriginalToProduct_preserves_native_skew
#print axioms hopfOriginalToProduct_preserves_native_nondegenerate
#print axioms hopfOriginalToProduct_preserves_original_smooth_charts
#print axioms hopfOriginalToProduct_preserves_original_signed_closed_charts
#print axioms hopfOriginalActualDilationQuotient_no_native_nondegenerate_closed_twoTensor
#print axioms hopfOriginalActualDilationQuotient_no_native_symplectic_tensor

end CannasHarness.Ch17ActualHopf
