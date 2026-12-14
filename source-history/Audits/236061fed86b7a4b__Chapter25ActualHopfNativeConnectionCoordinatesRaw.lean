import CannasHarness.Chapter25ActualHopfNativeConnectionCoordinates

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace CannasHarness.Chapter25ActualHopfNativeConnectionCoordinatesRaw
open Set Function Complex ComplexConjugate
open scoped ContDiff Manifold
open CannasHarness.Smooth.Ch11ActualS3Stereo
open CannasHarness.Chapter25ActualHopfNativeRoundMap
open CannasHarness.Chapter25ActualHopfNativeCaps
open CannasHarness.Chapter25ActualHopfNativeConnectionSplit
open CannasHarness.Chapter25ActualHopfNativeConnectionCoordinates
open CannasHarness.Chapter29LiteralBookRoundSphereNativeAtlas
open CannasHarness.Chapter29LiteralBookRoundSphereNorthChart (bookRoundSphereDenominator)
attribute [local instance] hopfS3ChartedSpace bookRoundSphereChartedSpace
  hopfS3_real_isManifold bookRoundSphere_real_isManifold
local notation "IT" => 𝓘(ℝ,X3)
local notation "IB" => 𝓘(ℝ,ℂ)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IBR" => ModelWithCorners.prod IB IR

theorem rawOriginalConnectionRadianCoefficient (i : Fin 2) (w u : ℂ) (t a : ℝ) :
    actualHopfConnection (actualHopfCapParam i (w,t))
      (mfderiv IBR IT (actualHopfCapParam i) (w,t) (u,a)) =
    -(conj w*u).im / bookRoundSphereDenominator w + a :=
  actualHopfConnection_capParam i w u t a

theorem rawOriginalClockIsTrueLocalChart (i : Fin 2) (z : hopfCapTotalOpen i) :
    ∃ a : ℝ, z ∈ (actualHopfCapClockChart i a).source ∧
      ContMDiffAt IT IBR ∞ (actualHopfCapClockChart i a) z ∧
      ContMDiff (M' := ↥(hopfCapTotalOpen i)) IBR IT ∞ (actualHopfCapClockChart i a).symm := by
  obtain ⟨a,ha⟩ := actualHopfCapClockChart_cover i z
  exact ⟨a,ha,actualHopfCapClockChart_contMDiffAt i a z ha,
    actualHopfCapClockChart_inverse_contMDiff i a⟩

#print axioms rawOriginalConnectionRadianCoefficient
#print axioms rawOriginalClockIsTrueLocalChart
end CannasHarness.Chapter25ActualHopfNativeConnectionCoordinatesRaw
