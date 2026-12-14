import CannasHarness.Chapter25ActualHopfNativeCurvatureOutwardArea

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace CannasHarness.Chapter25ActualHopfNativeCurvatureOutwardAreaRaw
open scoped ContDiff Manifold
open CannasHarness.Chapter25ActualHopfRoundProjection
open CannasHarness.Chapter25ActualHopfNativeBaseCurvature
open CannasHarness.Chapter25ActualHopfNativeCurvatureOutwardArea
open CannasHarness.Chapter29LiteralBookSphereOutwardArea
open CannasHarness.Chapter29LiteralBookRoundSphereNativeAtlas
open CannasHarness.Chapter29LiteralBookRoundSphereNorthChart (bookRoundSphereDenominator)
attribute [local instance] bookRoundSphereChartedSpace bookRoundSphere_real_isManifold
local notation "IB" => 𝓘(ℝ,ℂ)
local notation "IC" => 𝓘(ℝ,BookCartesian3)

theorem rawOriginalHopfCurvatureIsNegativeHalfOutward (b : HopfS2) (u v : TangentSpace IB b) :
    actualHopfBaseCurvature b u v = (-1/2 : ℝ) *
      bookOutwardCartesianArea (bookSphereCartesian b)
        (mfderiv IB IC bookSphereCartesian b u) (mfderiv IB IC bookSphereCartesian b v) :=
  actualHopfBaseCurvature_negative_half_outward b u v

theorem rawOriginalOutwardAreaBothCaps (i : Fin 2) (w u v : ℂ) :
    actualHopfRoundOutwardArea (actualHopfBaseCapParam i w)
      (mfderiv IB IB (actualHopfBaseCapParam i) w u)
      (mfderiv IB IB (actualHopfBaseCapParam i) w v) =
      4 * (star u * v).im / (bookRoundSphereDenominator w)^2 :=
  actualHopfRoundOutwardArea_stereo i w u v

#print axioms rawOriginalHopfCurvatureIsNegativeHalfOutward
#print axioms rawOriginalOutwardAreaBothCaps
end CannasHarness.Chapter25ActualHopfNativeCurvatureOutwardAreaRaw
