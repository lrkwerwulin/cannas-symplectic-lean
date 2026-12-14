import CannasHarness.Chapter25ActualHopfNativeBaseCurvature

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace CannasHarness.Chapter25ActualHopfNativeBaseCurvatureRaw
open scoped ContDiff Manifold
open CannasHarness.Smooth.Ch11ActualS3Stereo
open CannasHarness.Chapter25ActualHopfRoundProjection
open CannasHarness.Chapter25ActualHopfCapTrivializations
open CannasHarness.Chapter25ActualHopfNativeRoundMap
open CannasHarness.Chapter25ActualHopfNativeConnectionCoordinates
open CannasHarness.Chapter25ActualHopfNativeTotalCurvature
open CannasHarness.Chapter25ActualHopfNativeBaseCurvature
open CannasHarness.Chapter29LiteralBookRoundSphereNativeAtlas
attribute [local instance] bookRoundSphereChartedSpace bookRoundSphere_real_isManifold
  hopfS3ChartedSpace hopfS3_real_isManifold
local notation "IB" => 𝓘(ℝ,ℂ)
local notation "IT" => 𝓘(ℝ,X3)

theorem rawOriginalBaseTwoGaugeFields (b : HopfS2) (h₀ : b ∈ cap 0) (h₁ : b ∈ cap 1) :
    actualHopfBaseCurvature b = actualHopfBaseCapTensor 0 b ∧
      actualHopfBaseCurvature b = actualHopfBaseCapTensor 1 b :=
  ⟨actualHopfBaseCurvature_in_cap 0 b h₀,actualHopfBaseCurvature_in_cap 1 b h₁⟩

theorem rawOriginalBaseClosedInActualChart (i : Fin 2) (w u v q : ℂ) :
    fderiv ℝ (fun y : ℂ => actualHopfBaseCurvature_in_stereo i y v q) w u -
      fderiv ℝ (fun y : ℂ => actualHopfBaseCurvature_in_stereo i y u q) w v +
      fderiv ℝ (fun y : ℂ => actualHopfBaseCurvature_in_stereo i y u v) w q = 0 :=
  actualHopfBaseCurvature_in_stereo_closed i w u v q

theorem rawOriginalGlobalBasePullback (i : Fin 2) (z : HopfS3)
    (hz : actualHopfRound z ∈ cap i) (u v : TangentSpace IT z) :
    actualHopfBaseCurvature (actualHopfRound z) (mfderiv IT IB actualHopfRound z u)
      (mfderiv IT IB actualHopfRound z v) = actualHopfTotalCapForm i z u v :=
  actualHopfGlobalPulledCurvature_local i z hz u v

#print axioms rawOriginalBaseTwoGaugeFields
#print axioms rawOriginalBaseClosedInActualChart
#print axioms rawOriginalGlobalBasePullback
end CannasHarness.Chapter25ActualHopfNativeBaseCurvatureRaw
