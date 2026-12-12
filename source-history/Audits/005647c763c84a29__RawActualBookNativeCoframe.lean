import CannasHarness.Chapter28ActualBookMatchedAffineCoframe

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 8000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Module BigOperators
open scoped Manifold ContDiff
namespace CannasHarness.BookNativeCoframeRAW
open CannasHarness.Chapter28ActualBookFreeCoframe
open CannasHarness.Chapter28ActualBookFreeCovectors
open CannasHarness.Chapter28ActualBookWholeSignedCoframe
open CannasHarness.Chapter28ActualBookMatchedAffineCoframe
open CannasHarness.Chapter28ActualBookStockPolarSignedJet
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualStockPeriodExponentialJet
open CannasHarness.Chapter28ActualBookSlicePositiveScale
open CannasHarness.Chapter28ActualMatchedComplexSliceReindex
open CannasHarness.Chapter28ActualMixedModelMomentOrbitCoordinates

local notation "L" => (Unit→Circle)
local notation "D" => (CircleProductModel Unit)
local notation "V" => (Unit→ℝ)
local notation "D'" => (D→L[ℝ]ℝ)
local notation "A" => (D'×(Unit→ℂ))
local notation "P" => ((Unit→ℝ)×(Unit→ℂ))
local notation "S" => StockMixedCell Unit Unit
local notation "E₁" => (EuclideanSpace ℝ (Fin 1))
local notation "Iᴸ" => 𝓘(ℝ,D)
local notation "Iˢ" => (Iᴸ.prod 𝓘(ℝ,A))
local notation "Iᵗ" => (Iᴸ.prod 𝓘(ℝ,P))
local instance stockAtlas : ChartedSpace D L := standardCircleProductChartedSpace Unit

def angle : L := fun _↦Circle.exp Real.pi
def e : Unit≃Unit := Equiv.refl Unit
def center : V := fun _↦-2
def qa : A := 0
def z : L×A := (angle,qa)
def u : D := actualStockPeriodExponentialJet (fun _ : Unit↦(1:ℝ))
def α : A := (0,fun _↦1)
def β : A := ((actualBookFreeMomentumCoordinates (J:=Unit)).symm (fun _↦2),fun _↦Complex.I)

/-- The actual native circle derivative at the negative real
phase reads a nonzero prescribed period-one rate. -/
theorem raw_nonidentity_phase_rate :
    bookStockCircleAngleJet (angle ())
      ((mfderiv Iᴸ (𝓡 1) (fun a : L↦a ()) angle : D→L[ℝ]E₁)
        (actualStockFreeLeftJet angle
          (actualStockPeriodExponentialJet (fun _ : Unit↦(3:ℝ)))))=3 :=
  actualBookFreeAngle_of_leftPeriodJet angle (fun _↦3) ()

/-- Literal affine inverse of the true book center and collapse,
without an inverse function supplied as data. -/
theorem raw_inverse_collapsed_center :
    (actualBookMatchedMixedAffine e center).symm (angle,(center,0))=z := by
  change (actualBookMatchedMixedAffine e center).symm (angle,(center,0))=(angle,(0:A))
  rw [←actualBookMatchedMixedAffine_zero e center angle,
    Diffeomorph.symm_apply_apply]

/-- The original covector contribution is really 2, not zero. -/
theorem raw_signed_dual_value : β.1 u=2 := by
  have h := actualBookFreeMomentum_eval_periodSum β.1 (fun _ : Unit↦(1:ℝ))
  change β.1 u=_ at h
  rw [h,Fintype.sum_unique]
  change 1*actualBookFreeMomentumCoordinates ((actualBookFreeMomentumCoordinates (J:=Unit)).symm
    (fun _↦2)) ()=_
  rw [ContinuousLinearEquiv.apply_symm_apply,one_mul]

/-- The same genuine native derivative sees BOTH paired free
moment and complex slice pieces on a collapsed orbit: 2+1=3. -/
theorem raw_actual_full_pullback_nonzero :
    actualBookMixedNativeTensor (actualBookMatchedMixedAffine e center z)
      ((mfderiv Iˢ Iᵗ (actualBookMatchedMixedAffine e center) z : (D×A)→L[ℝ](D×P))
        (actualStockFreeLeftJet angle u,α))
      ((mfderiv Iˢ Iᵗ (actualBookMatchedMixedAffine e center) z : (D×A)→L[ℝ](D×P))
        (actualStockFreeLeftJet angle 0,β))=3 := by
  change actualBookMixedNativeTensor (actualBookMatchedMixedAffine e center z)
    ((mfderiv Iˢ Iᵗ (actualBookMatchedMixedAffine e center) z : (D×A)→L[ℝ](D×P))
      (actualStockFreeLeftJet z.1 u,α))
    ((mfderiv Iˢ Iᵗ (actualBookMatchedMixedAffine e center) z : (D×A)→L[ℝ](D×P))
      (actualStockFreeLeftJet z.1 0,β))=3
  rw [actualBookMatchedMixedAffine_pullback,raw_signed_dual_value,map_zero]
  norm_num [actualStandardSlicePair,α,β,Complex.I_re,Complex.I_im]

end CannasHarness.BookNativeCoframeRAW

#print axioms CannasHarness.Chapter28ActualBookFreeCoframe.actualStockFreeLeftJet
#print axioms CannasHarness.Chapter28ActualBookFreeCoframe.actualBookFreeAngle_of_leftPeriodJet
#print axioms CannasHarness.Chapter28ActualBookFreeCoframe.actualBookMixedPairJet_angle
#print axioms CannasHarness.Chapter28ActualBookFreeCovectors.actualBookFreePeriodBasis
#print axioms CannasHarness.Chapter28ActualBookFreeCovectors.actualBookFreePeriodBasis_apply
#print axioms CannasHarness.Chapter28ActualBookFreeCovectors.actualBookFreeMomentumCoordinates
#print axioms CannasHarness.Chapter28ActualBookFreeCovectors.actualBookFreeMomentumCoordinates_apply
#print axioms CannasHarness.Chapter28ActualBookFreeCovectors.actualBookFreeMomentum_eval_periodSum
#print axioms CannasHarness.Chapter28ActualBookWholeSignedCoframe.actualBookMixedNativeTensor
#print axioms CannasHarness.Chapter28ActualBookWholeSignedCoframe.actualBookMatchedCoframeVector
#print axioms CannasHarness.Chapter28ActualBookWholeSignedCoframe.actualBookMixedNativeTensor_matches_signed
#print axioms CannasHarness.Chapter28ActualBookMatchedAffineCoframe.actualBookMatchedFiberLinear
#print axioms CannasHarness.Chapter28ActualBookMatchedAffineCoframe.actualBookMatchedFiberAffine
#print axioms CannasHarness.Chapter28ActualBookMatchedAffineCoframe.actualBookMatchedMixedAffine
#print axioms CannasHarness.Chapter28ActualBookMatchedAffineCoframe.actualBookMatchedMixedAffine_val
#print axioms CannasHarness.Chapter28ActualBookMatchedAffineCoframe.actualBookMatchedMixedAffine_zero
#print axioms CannasHarness.Chapter28ActualBookMatchedAffineCoframe.actualBookMatchedMixedAffine_mfderiv
#print axioms CannasHarness.Chapter28ActualBookMatchedAffineCoframe.actualBookFreeLeftJet_matches_nativeTube
#print axioms CannasHarness.Chapter28ActualBookMatchedAffineCoframe.actualBookMatchedMixedAffine_pullback
#print axioms CannasHarness.BookNativeCoframeRAW.raw_nonidentity_phase_rate
#print axioms CannasHarness.BookNativeCoframeRAW.raw_inverse_collapsed_center
#print axioms CannasHarness.BookNativeCoframeRAW.raw_signed_dual_value
#print axioms CannasHarness.BookNativeCoframeRAW.raw_actual_full_pullback_nonzero
