import CannasHarness.Chapter28ActualStockPeriodOneCircleRestriction

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
noncomputable section

open scoped Manifold ContDiff
namespace RawActualStockPeriodOneCircleRestriction
open CannasHarness.Smooth.Ch27ClosedLiftLattice
open CannasHarness.Smooth.Ch27GeneralConvexity
open CannasHarness.Chapter28ActualStockPeriodExponentialJet
open CannasHarness.Chapter28ActualStockPeriodOneCircleRestriction
open CannasHarness.Chapter29StandardCircleProductManifold
local instance rawCircleAtlas (K:Type) [Fintype K] : ChartedSpace (CircleProductModel K) (K→Circle) :=
  standardCircleProductChartedSpace K

private def rawSignedRates : Fin 2→ℤ := fun i↦if i=0 then -2 else 3

theorem raw_original_signed_circle_period (t:ℝ) :
    actualStockIntegerCircle rawSignedRates (actualTorusPeriodization (t•(1:Fin 1→ℝ))) 0=
      Circle.exp (2*Real.pi*(-2)*t) := by
  rw [actualStockIntegerCircle_period]
  have hz : rawSignedRates 0=(-2:ℤ) := by decide
  rw [hz]
  congr 1
  norm_num
  ring

theorem raw_original_signed_circle_native_jet :
    (restrictionDerivative (D:=CircleProductModel (Fin 2)) (D':=CircleProductModel (Fin 1))
        (actualStockIntegerCircle rawSignedRates)) actualStockCirclePeriodGenerator=
      actualStockPeriodExponentialJet (realIntegerLatticePoint rawSignedRates) :=
  actualStockIntegerCircle_native_generator rawSignedRates

theorem raw_original_circle_negative_native_complex_coordinate :
    let J : CircleProductModel (Fin 2)→L[ℝ](Fin 2→ℂ) :=
      mfderiv 𝓘(ℝ,CircleProductModel (Fin 2)) 𝓘(ℝ,Fin 2→ℂ)
        (fun g:Fin 2→Circle↦fun i↦(g i:ℂ)) 1
    J ((restrictionDerivative (D:=CircleProductModel (Fin 2)) (D':=CircleProductModel (Fin 1))
      (actualStockIntegerCircle rawSignedRates)) actualStockCirclePeriodGenerator) 0=
        ((2*Real.pi*(-2):ℝ):ℂ)*Complex.I := by
  dsimp only
  rw [raw_original_signed_circle_native_jet]
  have h := congrFun (actualStockPeriodExponentialJet_complex (realIntegerLatticePoint rawSignedRates)) 0
  norm_num [realIntegerLatticePoint,rawSignedRates] at h ⊢
  exact h

end RawActualStockPeriodOneCircleRestriction
#print axioms CannasHarness.Chapter28ActualStockPeriodOneCircleRestriction.actualStockPeriodLine_hasMFDerivAt
#print axioms CannasHarness.Chapter28ActualStockPeriodOneCircleRestriction.actualStockIntegerCircle
#print axioms CannasHarness.Chapter28ActualStockPeriodOneCircleRestriction.actualStockIntegerCircle_smooth
#print axioms CannasHarness.Chapter28ActualStockPeriodOneCircleRestriction.actualStockIntegerCircle_period
#print axioms CannasHarness.Chapter28ActualStockPeriodOneCircleRestriction.actualStockCirclePeriodGenerator
#print axioms CannasHarness.Chapter28ActualStockPeriodOneCircleRestriction.actualStockCirclePeriodGenerator_ne_zero
#print axioms CannasHarness.Chapter28ActualStockPeriodOneCircleRestriction.actualStockIntegerCircle_native_generator
#print axioms RawActualStockPeriodOneCircleRestriction.raw_original_signed_circle_period
#print axioms RawActualStockPeriodOneCircleRestriction.raw_original_signed_circle_native_jet
#print axioms RawActualStockPeriodOneCircleRestriction.raw_original_circle_negative_native_complex_coordinate
