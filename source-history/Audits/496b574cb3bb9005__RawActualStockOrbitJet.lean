import CannasHarness.Chapter28ActualStockComplementOrbitImmersion
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function
open scoped Manifold ContDiff
namespace RawActualStockOrbitJet
open CannasHarness.Chapter28ActualStockPeriodExponentialJet
open CannasHarness.Chapter28ActualStockComplementOrbitImmersion
open CannasHarness.Chapter29StandardCircleProductManifold

abbrev G := Unit→Circle
abbrev D := CircleProductModel Unit
local notation "IG" => 𝓘(ℝ,D)
local instance rawGCharts : ChartedSpace D G := standardCircleProductChartedSpace Unit
local instance rawLie : LieGroup IG ∞ G := standardCircleProductLieGroup Unit

/-- A genuinely nonzero parameter has its literal 6πi complex
directional derivative in the original stock native circle chart. -/
theorem raw_stock_circle_exponential_six_pi :
    (mfderiv IG 𝓘(ℝ,Unit→ℂ) (fun g : G↦fun k↦(g k : ℂ)) (1:G) :
      D→L[ℝ](Unit→ℂ)) (actualStockPeriodExponentialJet (fun _ : Unit↦3)) () =
        ((6*Real.pi : ℝ):ℂ)*Complex.I := by
  have h := congrFun (actualStockPeriodExponentialJet_complex (fun _ : Unit↦3)) ()
  calc
    _ = ((2*Real.pi*3 : ℝ):ℂ)*Complex.I := h
    _ = _ := by congr 2; ring

def rawBase : G := fun _↦Circle.exp (Real.pi/3)

/-- Real native translation of the actual circle is already an
immersion at a nonidentity basepoint; no rank premise appears. -/
theorem raw_stock_circle_orbit_native_immersion :
    Injective (mfderiv IG IG (fun g : G↦g*rawBase) (1:G) : D→L[ℝ]D) := by
  have hs : ContMDiff ((IG).prod IG) IG ∞ (fun q : G×G↦q.1*q.2) :=
    contMDiff_mul IG ∞
  have hI : Injective (fun g : G↦g*rawBase) := fun _ _ h↦mul_right_cancel h
  exact actualStockComplementOrbit_native_jet_injective (E:=D) rawBase hs hI

end RawActualStockOrbitJet

#print axioms CannasHarness.Chapter28NativeTargetDifferentialConstancy.actualNativeMapLocallyConstant_of_mfderiv_zero
#print axioms CannasHarness.Chapter28NativeOrbitCurveJetInjective.actualNativeOrbitCurve_constant_of_zero_velocity
#print axioms CannasHarness.Chapter28NativeOrbitCurveJetInjective.actualNativeOrbitJet_injective_of_oneParameters
#print axioms CannasHarness.Chapter28ActualStockPeriodExponentialJet.actualStockPeriodExp_add
#print axioms CannasHarness.Chapter28ActualStockPeriodExponentialJet.actualStockPeriodExponentialJet_complex
#print axioms CannasHarness.Chapter28ActualStockPeriodExponentialJet.actualStockPeriodExponentialJet_bijective
#print axioms CannasHarness.Chapter28ActualStockPeriodExponentialJet.actualStockPeriodExponential_realizes_every_velocity
#print axioms CannasHarness.Chapter28ActualStockComplementOrbitImmersion.actualStockComplementOrbit_native_jet_injective
#print axioms RawActualStockOrbitJet.raw_stock_circle_exponential_six_pi
#print axioms RawActualStockOrbitJet.raw_stock_circle_orbit_native_immersion
