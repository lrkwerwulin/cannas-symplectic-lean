import CannasHarness.Chapter17ActualHopfRealSignedTwoNaturality

/-! The already verified original complex annular Hopf atlas
is used over the reals. These are its genuine native tangent fields,
literal chartwise conditions and inverse-diffeomorphism pullback. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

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

abbrev HopfOriginalNativeBilinearField :=
  (q : ActualHopfSurface) → TangentSpace I𝒞 q →L[ℝ] TangentSpace I𝒞 q →L[ℝ] ℝ

def hopfOriginalChartPulledTwo (Ω : HopfOriginalNativeBilinearField)
    (a : ℝ) (w : HopfComplexTwo) : HopfRealBilinear HopfComplexTwo :=
  let C := (hopfComplexChart a).symm
  let D : HopfComplexTwo →L[ℝ] HopfComplexTwo := mfderiv I𝒞 I𝒞 C w
  let B : HopfRealBilinear HopfComplexTwo := Ω (C w)
  B.bilinearComp D D

def HopfOriginalNativeSmooth (Ω : HopfOriginalNativeBilinearField) : Prop :=
  ∀ a : ℝ, ContDiffOn ℝ ∞ (hopfOriginalChartPulledTwo Ω a) (hopfComplexChart a).target

def HopfOriginalNativeSignedClosed (Ω : HopfOriginalNativeBilinearField) : Prop :=
  ∀ (a : ℝ) (w : HopfComplexTwo), w ∈ (hopfComplexChart a).target →
    HopfRealSignedTwoClosedAt (hopfOriginalChartPulledTwo Ω a) w

def HopfOriginalNativeSkew (Ω : HopfOriginalNativeBilinearField) : Prop :=
  ∀ (q : ActualHopfSurface) (u v : TangentSpace I𝒞 q), Ω q u v = -Ω q v u

def HopfOriginalNativeNondegenerate (Ω : HopfOriginalNativeBilinearField) : Prop :=
  ∀ (q : ActualHopfSurface) (u : TangentSpace I𝒞 q),
    (∀ v : TangentSpace I𝒞 q, Ω q u v=0) → u=0

def hopfOriginalToProductPullTwo (Ω : HopfOriginalNativeBilinearField) :
    HopfProductNativeBilinearField := fun p =>
  let q := hopfRealProductDiffeomorph.symm p
  let D : HopfClockPlane →L[ℝ] HopfComplexTwo := mfderiv Iₚ I𝒞 hopfRealProductDiffeomorph.symm p
  let B : HopfRealBilinear HopfComplexTwo := Ω q
  (show HopfClockBilinear from B.bilinearComp D D)

theorem hopfOriginalToProductPullTwo_true_slots (Ω : HopfOriginalNativeBilinearField)
    (p : HopfRealProduct) (u v : TangentSpace Iₚ p) :
    let F := hopfRealProductDiffeomorph.symm
    let D := mfderiv Iₚ I𝒞 F p
    hopfOriginalToProductPullTwo Ω p u v = Ω (F p) (D u) (D v) := rfl

theorem hopfOriginal_signed_chart_pullback_skew (Ω : HopfOriginalNativeBilinearField)
    (hΩ : HopfOriginalNativeSkew Ω) (a : ℝ) (w u v : HopfComplexTwo) :
    hopfOriginalChartPulledTwo Ω a w u v = -hopfOriginalChartPulledTwo Ω a w v u :=
  hΩ ((hopfComplexChart a).symm w) _ _

theorem hopfOriginalInverseExpr_native_smooth (s : ℝ) :
    ContDiff ℝ ∞ (hopfProductInverseExpr s) := by
  have he : ContDiff ℝ ∞ (fun z : HopfClockPlane => Real.exp (z.1 * Real.log 2)) :=
    (contDiff_fst.mul contDiff_const).exp
  exact (Complex.ofRealCLM.contDiff.comp he).smul
    (hopfCombineComplex.contDiff.comp ((actual_stereo_from_ambient_smooth s).comp contDiff_snd))

#print axioms hopfOriginalToProductPullTwo_true_slots
#print axioms hopfOriginal_signed_chart_pullback_skew
#print axioms hopfOriginalInverseExpr_native_smooth

end CannasHarness.Ch17ActualHopf
