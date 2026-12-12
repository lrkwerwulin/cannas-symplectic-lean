import CannasHarness.Chapter28ActualStockOrbitFreeNativeJet

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 14000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Function
open scoped ContDiff Manifold
namespace CannasHarness.RawActualStockFreeNativeOrbitJet
open CannasHarness.Smooth
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualStockOrbitFreeNativeJet

local notation "T" => (Fin 2→Circle)
local notation "B" => CircleProductModel (Fin 2)
local notation "Iᵀ" => 𝓘(ℝ,B)
local instance stockRankTwo : ChartedSpace B T := standardCircleProductChartedSpace (Fin 2)
local instance stockRankTwoLie : LieGroup Iᵀ ∞ T := standardCircleProductLieGroup (Fin 2)

private def actualRankTwoLeftMultiplication : SmoothAction B T B T where
  action a b := a*b
  one b := one_mul b
  mul a b c := mul_assoc a b c
  smooth := contMDiff_mul Iᵀ ∞

/-- A genuine rank-two stock angular orbit based at an arbitrary
original point. No native derivative hypothesis is supplied. -/
theorem rawRankTwo_actual_native_angular_orbit_injective (p:T) :
    Injective (mfderiv Iᵀ Iᵀ (fun g:T↦g*p) 1:B→L[ℝ]B) :=
  actualFreeStockOrbitJet_injective actualRankTwoLeftMultiplication p fun _ _ h↦mul_right_cancel h

#print axioms rawRankTwo_actual_native_angular_orbit_injective
end CannasHarness.RawActualStockFreeNativeOrbitJet
