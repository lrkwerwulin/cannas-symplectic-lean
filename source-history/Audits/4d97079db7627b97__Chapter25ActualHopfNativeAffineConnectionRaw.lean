import CannasHarness.Chapter25ActualHopfNativeAffineConnection
set_option autoImplicit false
set_option warningAsError true

namespace CannasHarness.Chapter25ActualHopfNativeAffineConnectionRaw
open scoped ContDiff Manifold
open CannasHarness.Smooth.Ch11ActualS3Stereo
open CannasHarness.Chapter24WeightedSupportCircle (RadianGroup)
open CannasHarness.Chapter25ActualHopfRoundProjection
open CannasHarness.Chapter25ActualHopfNativeRoundMap
open CannasHarness.Chapter25ActualHopfNativeVerticalKernel
open CannasHarness.Chapter25ActualHopfNativeConnectionSplit
open CannasHarness.Chapter25ActualHopfNativeAffineConnection
open CannasHarness.Chapter29LiteralBookRoundSphereNativeAtlas

attribute [local instance] hopfS3ChartedSpace hopfS3_real_isManifold
  bookRoundSphereChartedSpace bookRoundSphere_real_isManifold
local notation "IT" => 𝓘(ℝ,X3)
local notation "IB" => 𝓘(ℝ,ℂ)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "TB" => TangentBundle IT HopfS3
local notation "BB" => TangentBundle IB HopfS2

theorem rawActualHopfAffineNativeSmooth
    (η : (b : HopfS2) → TangentSpace IB b →L[ℝ] ℝ)
    (hη : ContMDiff (ModelWithCorners.tangent IB) IR ∞ (fun p : BB => η p.1 p.2))
    (t : ℝ) :
    ContMDiff (ModelWithCorners.tangent IT) IR ∞ (fun p : TB =>
      actualHopfConnection p.1 p.2 +
        t * η (actualHopfRound p.1) (mfderiv IT IB actualHopfRound p.1 p.2)) :=
  actualHopfAffineConnection_eval_contMDiff η hη t

theorem rawActualHopfAffineHorizontalBasePreserved
    (η : (b : HopfS2) → TangentSpace IB b →L[ℝ] ℝ)
    (t : ℝ) (z : HopfS3) (v : TangentSpace IT z) :
    mfderiv IT IB actualHopfRound z (actualHopfAffineHorizontalProjection η t z v) =
      mfderiv IT IB actualHopfRound z v :=
  actualHopfAffineHorizontalProjection_projects η t z v

#print axioms rawActualHopfAffineNativeSmooth
#print axioms rawActualHopfAffineHorizontalBasePreserved
end CannasHarness.Chapter25ActualHopfNativeAffineConnectionRaw
