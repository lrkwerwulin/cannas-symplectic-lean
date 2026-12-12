import CannasHarness.Chapter28ActualOriginalFiberBookMixedActions

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Module BigOperators
open scoped Manifold ContDiff
namespace CannasHarness.ActualOriginalMixedFiberRAW
open CannasHarness.Chapter28ActualOriginalFiberBookMixedAffine
open CannasHarness.Chapter28ActualOriginalFiberBookMixedActions
open CannasHarness.Chapter28ActualBookFreeCoframe
open CannasHarness.Chapter28ActualBookFreeCovectors
open CannasHarness.Chapter28ActualBookWholeSignedCoframe
open CannasHarness.Chapter28ActualStockPeriodExponentialJet
open CannasHarness.Chapter28ActualBookSlicePositiveScale
open CannasHarness.Chapter28ActualMatchedComplexSliceReindex
open CannasHarness.Chapter28ActualMixedModelMomentOrbitCoordinates
open CannasHarness.Chapter29StandardCircleProductManifold

local notation "L" => (Unit→Circle)
local notation "D" => (CircleProductModel Unit)
local notation "D'" => (D→L[ℝ]ℝ)
local notation "W" => (Unit→ℂ)
local notation "Y" => (W×D')
local notation "P" => ((Unit→ℝ)×W)
local notation "Iᴸ" => 𝓘(ℝ,D)
local notation "Iʸ" => (Iᴸ.prod 𝓘(ℝ,Y))
local notation "Iᴾ" => (Iᴸ.prod 𝓘(ℝ,P))
local instance stockAtlas : ChartedSpace D L := standardCircleProductChartedSpace Unit
def mixedSwap : (D'×W)≃L[ℝ]Y := ContinuousLinearEquiv.prodComm ℝ D' W
def mixedFrame : W≃L[ℝ]W := ContinuousLinearEquiv.refl ℝ W
def mixedTag : Unit≃Unit := Equiv.refl Unit
def mixedCenter : Unit→ℝ := fun _↦-2
def mixedAngle : L := fun _↦Circle.exp Real.pi
def mixedQ : L×Y := (mixedAngle,0)
def mixedU : D := actualStockPeriodExponentialJet (fun _ : Unit↦(1:ℝ))
def mixedA : D'×W := (0,fun _↦1)
def mixedB : D'×W := ((actualBookFreeMomentumCoordinates (J:=Unit)).symm (fun _↦2),fun _↦Complex.I)

/-- This raw native inverse uses a different original product
ordering: the complex slice is the FIRST transverse member. -/
theorem raw_swapped_collapsed_inverse :
    (actualOriginalMarkedFiberBookMixed mixedSwap mixedFrame mixedTag mixedCenter).symm
      (mixedAngle,(mixedCenter,0))=mixedQ := by
  rw [←actualOriginalMarkedFiberBookMixed_zero mixedSwap mixedFrame mixedTag mixedCenter mixedAngle]
  exact Diffeomorph.symm_apply_apply _ mixedQ

theorem raw_swapped_covector_calibration : mixedB.1 mixedU=2 := by
  have h := actualBookFreeMomentum_eval_periodSum mixedB.1 (fun _ : Unit↦(1:ℝ))
  change mixedB.1 mixedU=_ at h
  rw [h,Fintype.sum_unique]
  change 1*actualBookFreeMomentumCoordinates ((actualBookFreeMomentumCoordinates (J:=Unit)).symm
    (fun _↦2)) ()=_
  rw [ContinuousLinearEquiv.apply_symm_apply,one_mul]

/-- Both free and active pieces are genuinely nonzero in the full
native derivative, even at the mixed zero-slice center. -/
theorem raw_swapped_full_native_tensor :
    actualBookMixedNativeTensor (actualOriginalMarkedFiberBookMixed mixedSwap mixedFrame mixedTag mixedCenter mixedQ)
      ((mfderiv Iʸ Iᴾ (actualOriginalMarkedFiberBookMixed mixedSwap mixedFrame mixedTag mixedCenter) mixedQ :
        (D×Y)→L[ℝ](D×P)) (actualStockFreeLeftJet mixedQ.1 mixedU,mixedSwap mixedA))
      ((mfderiv Iʸ Iᴾ (actualOriginalMarkedFiberBookMixed mixedSwap mixedFrame mixedTag mixedCenter) mixedQ :
        (D×Y)→L[ℝ](D×P)) (actualStockFreeLeftJet mixedQ.1 0,mixedSwap mixedB))=3 := by
  have h := actualOriginalMarkedFiberBookMixed_wholeTensor mixedSwap mixedFrame mixedTag mixedCenter
    (fun x y↦actualStandardSlicePair x y) (fun _ _↦rfl) mixedQ mixedU 0 mixedA mixedB
  rw [h,raw_swapped_covector_calibration,map_zero]
  norm_num [actualStandardSlicePair,mixedA,mixedB,Complex.I_re,Complex.I_im]

/-- The literal nonzero input's affine free-coordinate readout. -/
theorem raw_swapped_free_momentum :
    (actualOriginalMarkedFiberBookMixed mixedSwap mixedFrame mixedTag mixedCenter
      (mixedAngle,mixedSwap mixedB)).2.1 ()=0 := by
  rw [actualOriginalMarkedFiberBookMixed_apply]
  change actualBookFreeMomentumCoordinates ((actualBookFreeMomentumCoordinates (J:=Unit)).symm
    (fun _↦2)) ()+(-2)=_
  rw [ContinuousLinearEquiv.apply_symm_apply]
  norm_num

end CannasHarness.ActualOriginalMixedFiberRAW

#print axioms CannasHarness.Chapter28ActualOriginalFiberBookMixedAffine.actualOriginalMarkedFiberCoordinates
#print axioms CannasHarness.Chapter28ActualOriginalFiberBookMixedAffine.actualOriginalMarkedFiberCoordinates_apply
#print axioms CannasHarness.Chapter28ActualOriginalFiberBookMixedAffine.actualOriginalMarkedFiberProduct
#print axioms CannasHarness.Chapter28ActualOriginalFiberBookMixedAffine.actualOriginalMarkedFiberProduct_jet
#print axioms CannasHarness.Chapter28ActualOriginalFiberBookMixedAffine.actualOriginalMarkedFiberBookMixed
#print axioms CannasHarness.Chapter28ActualOriginalFiberBookMixedAffine.actualOriginalMarkedFiberBookMixed_apply
#print axioms CannasHarness.Chapter28ActualOriginalFiberBookMixedAffine.actualOriginalMarkedFiberBookMixed_zero
#print axioms CannasHarness.Chapter28ActualOriginalFiberBookMixedAffine.actualOriginalMarkedFiberBookMixed_wholeTensor
#print axioms CannasHarness.Chapter28ActualOriginalFiberBookMixedActions.actualOriginalMarkedFiberBookMixed_action
#print axioms CannasHarness.Chapter28ActualOriginalFiberBookMixedActions.actualOriginalMarkedFiberBookMixed_moment
#print axioms CannasHarness.ActualOriginalMixedFiberRAW.raw_swapped_collapsed_inverse
#print axioms CannasHarness.ActualOriginalMixedFiberRAW.raw_swapped_covector_calibration
#print axioms CannasHarness.ActualOriginalMixedFiberRAW.raw_swapped_full_native_tensor
#print axioms CannasHarness.ActualOriginalMixedFiberRAW.raw_swapped_free_momentum
