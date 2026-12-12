import CannasHarness.Chapter28ActualNativeOriginalSignedAmbientTube
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Manifold ContDiff
namespace ActualOriginalSignedAmbientTubeRAW
open CannasHarness.Chapter28ActualBookFreeCoframe
open CannasHarness.Chapter28ActualStockPeriodExponentialJet
open CannasHarness.Chapter28ActualBookStockPolarSignedJet
open CannasHarness.Chapter29StandardCircleProductManifold
local notation "T" => (Fin 1→Circle)
local notation "D" => CircleProductModel (Fin 1)
local instance rawCharts : ChartedSpace D T := standardCircleProductChartedSpace (Fin 1)
local instance rawLieGroup : LieGroup 𝓘(ℝ,D) ∞ T := standardCircleProductLieGroup (Fin 1)

theorem raw_book_angle_actual_stock_native_jet (g:T) :
    bookStockCircleAngleJet (g 0)
      ((mfderiv 𝓘(ℝ,D) (𝓡 1) (fun a:T↦a 0) g)
        (actualStockFreeLeftJet g (actualStockPeriodExponentialJet (fun _ : Fin 1↦(-3:ℝ)))))=-3 :=
  actualBookFreeAngle_of_leftPeriodJet g (fun _ : Fin 1↦(-3:ℝ)) 0

end ActualOriginalSignedAmbientTubeRAW
#print axioms CannasHarness.Chapter28ActualNativeOriginalSignedAmbientTube.exists_actualNativeOriginalSignedAmbientTube
#print axioms ActualOriginalSignedAmbientTubeRAW.raw_book_angle_actual_stock_native_jet
