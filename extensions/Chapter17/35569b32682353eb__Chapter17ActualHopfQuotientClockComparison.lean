import CannasHarness.Chapter17ActualHopfOriginalAnnularBranch

/-! The literal Hopf dilation quotient carries its already verified
original complex annular charts viewed over the reals. The native
real tangent pullback along the exact inverse product diffeomorphism
has the described clock coordinates by the actual local chart maps
and manifold derivative chain rule. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 660000

noncomputable section
open Set Filter Function
open scoped ContDiff Manifold Topology

namespace CannasHarness.Ch17ActualHopf
open Smooth.Ch11ActualS3Stereo
open Smooth.Chapter23NativeAddCircleAtlas
attribute [local instance] hopfProductCircleCharts hopfProductSphereCharts
local instance : IsManifold hopfRealProductModel ∞ HopfRealProduct := hopfRealProduct_isManifold
local notation "I₀" => 𝓘(ℝ,HopfClockPlane)
local notation "I𝒞" => 𝓘(ℝ,HopfComplexTwo)
local notation "Iₚ" => hopfRealProductModel

theorem hopfOriginalToProduct_clock_pullback_eq_on_window (Ω : HopfOriginalNativeBilinearField)
    (a s : ℝ) (hs : s^2=1) (z : HopfClockPlane)
    (hz : z ∈ (hopfRealProductChart a s hs).target) :
    hopfClockPullback (hopfOriginalToProductPullTwo Ω) s hs z =
      hopfRealPlainPullTwo (hopfOriginalChartPulledTwo Ω a) (hopfProductInverseExpr s) z := by
  let F : HopfRealProduct → ActualHopfSurface := hopfRealProductDiffeomorph.symm
  let G := hopfClockSheet s hs
  let C : HopfComplexTwo → ActualHopfSurface := (hopfComplexChart a).symm
  let T := hopfProductInverseExpr s
  have hG : MDifferentiableAt I₀ Iₚ G z :=
    (hopfClockSheet_contMDiff s hs).contMDiffAt.mdifferentiableAt (by simp)
  have hF : MDifferentiableAt Iₚ I𝒞 F (G z) :=
    hopfRealProductDiffeomorph.symm.contMDiff.contMDiffAt.mdifferentiableAt (by simp)
  have hT : DifferentiableAt ℝ T z :=
    (hopfOriginalInverseExpr_native_smooth s).differentiable (by simp) z
  have hw : T z ∈ (hopfComplexChart a).target :=
    (hopfOriginalInverseClockChart_matching a s hs z hz).2.1
  have hC : MDifferentiableAt I𝒞 I𝒞 C (T z) :=
    hopfOriginalChartInverse_native_mdifferentiableAt a (T z) hw
  have hEq : F ∘ G =ᶠ[𝓝 z] C ∘ T := by
    filter_upwards [(hopfRealProductChart a s hs).open_target.mem_nhds hz] with y hy
    exact (hopfOriginalInverseClockChart_matching a s hs y hy).2.2
  have hP : F (G z) = C (T z) := hEq.eq_of_nhds
  let U : ActualHopfSurface → HopfRealBilinear HopfComplexTwo := fun q => Ω q
  let L₁ : HopfClockPlane →L[ℝ] HopfComplexTwo :=
    (mfderiv Iₚ I𝒞 F (G z)).comp (mfderiv I₀ Iₚ G z)
  let L₂ : HopfComplexTwo →L[ℝ] HopfComplexTwo := mfderiv I𝒞 I𝒞 C (T z)
  let L₃ : HopfClockPlane →L[ℝ] HopfComplexTwo := fderiv ℝ T z
  have h1 : mfderiv I₀ I𝒞 (F ∘ G) z = L₁ := mfderiv_comp z hF hG
  have h0T : (mfderiv I₀ I𝒞 T z : HopfClockPlane →L[ℝ] HopfComplexTwo) = L₃ :=
    mfderiv_eq_fderiv
  have h2 : mfderiv I₀ I𝒞 (C ∘ T) z = L₂.comp L₃ := by
    have hh := mfderiv_comp z hC hT.mdifferentiableAt
    change mfderiv I₀ I𝒞 (C ∘ T) z = L₂.comp (mfderiv I₀ I𝒞 T z) at hh
    rwa [h0T] at hh
  have hD : L₁ = L₂.comp L₃ :=
    h1.symm.trans ((hEq.mfderiv_eq (I:=I₀) (I':=I𝒞)).trans h2)
  apply ContinuousLinearMap.ext
  intro u
  apply ContinuousLinearMap.ext
  intro v
  rw [hopfClockPullback_slots,hopfOriginalToProductPullTwo_true_slots]
  change (U (F (G z))) (L₁ u) (L₁ v) = (U (C (T z))) ((L₂.comp L₃) u) ((L₂.comp L₃) v)
  rw [hP,hD]

theorem hopfOriginalToProduct_clock_pullback_eventual (Ω : HopfOriginalNativeBilinearField)
    (s : ℝ) (hs : s^2=1) (z : HopfClockPlane) :
    hopfClockPullback (hopfOriginalToProductPullTwo Ω) s hs =ᶠ[𝓝 z]
      hopfRealPlainPullTwo (hopfOriginalChartPulledTwo Ω z.1) (hopfProductInverseExpr s) := by
  filter_upwards [(hopfRealProductChart z.1 s hs).open_target.mem_nhds
    (hopfClockSheet_mem_matching_target s hs z)] with y hy
  exact hopfOriginalToProduct_clock_pullback_eq_on_window Ω z.1 s hs y hy

#print axioms hopfOriginalToProduct_clock_pullback_eq_on_window
#print axioms hopfOriginalToProduct_clock_pullback_eventual

end CannasHarness.Ch17ActualHopf
