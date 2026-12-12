import CannasHarness.Chapter28ActualBookMatchedAffineCoframe

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 1100000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Module
open scoped Manifold ContDiff
namespace CannasHarness.Chapter28ActualOriginalFiberBookMixedAffine
open CannasHarness.Chapter28ActualBookMatchedAffineCoframe
open CannasHarness.Chapter28ActualBookWholeSignedCoframe
open CannasHarness.Chapter28ActualBookFreeCoframe
open CannasHarness.Chapter28ActualBookFreeCovectors
open CannasHarness.Chapter28ActualMatchedComplexSliceReindex
open CannasHarness.Chapter28ActualBookSlicePositiveScale
open CannasHarness.Chapter28ActualMixedModelMomentOrbitCoordinates
open CannasHarness.Chapter29StandardCircleProductManifold

variable {I J K W Y : Type} [Fintype I] [Fintype J] [Fintype K]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
local notation "L" => (J→Circle)
local notation "D" => (CircleProductModel J)
local notation "D'" => (D→L[ℝ]ℝ)
local notation "P" => ((J→ℝ)×(I→ℂ))
local notation "A" => (D'×(K→ℂ))
local notation "X" => (L×Y)
local notation "Iʸ" => 𝓘(ℝ,Y)
local notation "Iᵃ" => 𝓘(ℝ,A)
local notation "Iᴸ" => 𝓘(ℝ,D)
local notation "Iˣ" => (Iᴸ.prod Iʸ)
local notation "Iᴬ" => (Iᴸ.prod Iᵃ)
local notation "Iᴾ" => (Iᴸ.prod 𝓘(ℝ,P))
local instance stockAtlas : ChartedSpace D L := standardCircleProductChartedSpace J

/-- Read the original native orbit-cotangent and slice slots and apply
the transported actual full-character frame to the slice slot. -/
def actualOriginalMarkedFiberCoordinates (fiberSplit : (D'×W)≃L[ℝ]Y)
    (sliceFrame : W≃L[ℝ](K→ℂ)) : Y≃L[ℝ]A :=
  fiberSplit.symm.trans ((ContinuousLinearEquiv.refl ℝ D').prodCongr sliceFrame)

omit [Fintype J] [Fintype K] in
theorem actualOriginalMarkedFiberCoordinates_apply (fiberSplit : (D'×W)≃L[ℝ]Y)
    (sliceFrame : W≃L[ℝ](K→ℂ)) (x : D'×W) :
    actualOriginalMarkedFiberCoordinates fiberSplit sliceFrame (fiberSplit x)=(x.1,sliceFrame x.2) := by
  change ((fiberSplit.symm (fiberSplit x)).1,sliceFrame (fiberSplit.symm (fiberSplit x)).2)=_
  rw [fiberSplit.symm_apply_apply]

def actualOriginalMarkedFiberProduct (fiberSplit : (D'×W)≃L[ℝ]Y)
    (sliceFrame : W≃L[ℝ](K→ℂ)) : Diffeomorph Iˣ Iᴬ X (L×A) ∞ := by
  let F := actualOriginalMarkedFiberCoordinates fiberSplit sliceFrame
  exact
    { toFun := fun x↦(x.1,F x.2)
      invFun := fun x↦(x.1,F.symm x.2)
      left_inv := fun x↦Prod.ext rfl (F.symm_apply_apply x.2)
      right_inv := fun x↦Prod.ext rfl (F.apply_symm_apply x.2)
      contMDiff_toFun := contMDiff_fst.prodMk (F.toContinuousLinearMap.contMDiff.comp contMDiff_snd)
      contMDiff_invFun := contMDiff_fst.prodMk (F.symm.toContinuousLinearMap.contMDiff.comp contMDiff_snd) }

/-- Literal native product jet, rather than a framed replacement. -/
theorem actualOriginalMarkedFiberProduct_jet (fiberSplit : (D'×W)≃L[ℝ]Y)
    (sliceFrame : W≃L[ℝ](K→ℂ)) (q : X) (u : D) (y : Y) :
    (mfderiv Iˣ Iᴬ (actualOriginalMarkedFiberProduct fiberSplit sliceFrame) q : (D×Y)→L[ℝ](D×A)) (u,y)=
      (u,actualOriginalMarkedFiberCoordinates fiberSplit sliceFrame y) := by
  let F := actualOriginalMarkedFiberCoordinates fiberSplit sliceFrame
  have ha : HasMFDerivAt Iʸ Iᵃ (F : Y→A) q.2 F.toContinuousLinearMap :=
    F.toContinuousLinearMap.hasFDerivAt.hasMFDerivAt
  have h₀ : HasMFDerivAt Iˣ Iᴸ (Prod.fst : X→L) q (ContinuousLinearMap.fst ℝ D Y) :=
    hasMFDerivAt_fst (I:=Iᴸ) (I':=Iʸ) (x:=q)
  have h₁ : HasMFDerivAt Iˣ Iʸ (Prod.snd : X→Y) q (ContinuousLinearMap.snd ℝ D Y) :=
    hasMFDerivAt_snd (I:=Iᴸ) (I':=Iʸ) (x:=q)
  have h := (h₀.prodMk (ha.comp q h₁)).mfderiv
  exact congrArg (fun T : (D×Y)→L[ℝ](D×A)↦T (u,y)) h

/-- The literal smooth affine precomparison from the original
transverse fiber into the actual book polar mixed ambient carrier. -/
def actualOriginalMarkedFiberBookMixed (fiberSplit : (D'×W)≃L[ℝ]Y)
    (sliceFrame : W≃L[ℝ](K→ℂ)) (tag : I≃K) (center : J→ℝ) :
    Diffeomorph Iˣ Iᴾ X (StockMixedCell I J) ∞ :=
  (actualOriginalMarkedFiberProduct fiberSplit sliceFrame).trans (actualBookMatchedMixedAffine tag center)

theorem actualOriginalMarkedFiberBookMixed_apply (fiberSplit : (D'×W)≃L[ℝ]Y)
    (sliceFrame : W≃L[ℝ](K→ℂ)) (tag : I≃K) (center : J→ℝ) (g : L) (x : D'×W) :
    actualOriginalMarkedFiberBookMixed fiberSplit sliceFrame tag center (g,fiberSplit x)=
      (g,(actualBookFreeMomentumCoordinates x.1+center,actualBookSliceReindex tag (sliceFrame x.2))) := by
  change actualBookMatchedMixedAffine tag center
    (g,actualOriginalMarkedFiberCoordinates fiberSplit sliceFrame (fiberSplit x))=_
  rw [actualOriginalMarkedFiberCoordinates_apply,actualBookMatchedMixedAffine_val]

theorem actualOriginalMarkedFiberBookMixed_zero (fiberSplit : (D'×W)≃L[ℝ]Y)
    (sliceFrame : W≃L[ℝ](K→ℂ)) (tag : I≃K) (center : J→ℝ) (g : L) :
    actualOriginalMarkedFiberBookMixed fiberSplit sliceFrame tag center (g,(0:Y))=(g,(center,0)) := by
  change actualBookMatchedMixedAffine tag center
    (g,actualOriginalMarkedFiberCoordinates fiberSplit sliceFrame 0)=_
  rw [map_zero,actualBookMatchedMixedAffine_zero]

/-- On every original marked-fiber vector the book mixed form reads
the original signed cotangent plus slice pairing, through the actual
native derivative of the same smooth precomparison. -/
theorem actualOriginalMarkedFiberBookMixed_wholeTensor (fiberSplit : (D'×W)≃L[ℝ]Y)
    (sliceFrame : W≃L[ℝ](K→ℂ)) (tag : I≃K) (center : J→ℝ)
    (Ω : W→W→ℝ) (hΩ : ∀ x y,actualStandardSlicePair (sliceFrame x) (sliceFrame y)=Ω x y)
    (q : X) (u v : D) (x y : D'×W) :
    actualBookMixedNativeTensor (actualOriginalMarkedFiberBookMixed fiberSplit sliceFrame tag center q)
      ((mfderiv Iˣ Iᴾ (actualOriginalMarkedFiberBookMixed fiberSplit sliceFrame tag center) q :
        (D×Y)→L[ℝ](D×P)) (actualStockFreeLeftJet q.1 u,fiberSplit x))
      ((mfderiv Iˣ Iᴾ (actualOriginalMarkedFiberBookMixed fiberSplit sliceFrame tag center) q :
        (D×Y)→L[ℝ](D×P)) (actualStockFreeLeftJet q.1 v,fiberSplit y))=
        y.1 u-x.1 v+Ω x.2 y.2 := by
  let a := actualOriginalMarkedFiberProduct fiberSplit sliceFrame
  let b := actualBookMatchedMixedAffine tag center
  let dA : (D×Y)→L[ℝ](D×A) := mfderiv Iˣ Iᴬ a q
  let dB : (D×A)→L[ℝ](D×P) := mfderiv Iᴬ Iᴾ b (a q)
  have hC : (mfderiv Iˣ Iᴾ (b ∘ a) q : (D×Y)→L[ℝ](D×P))=dB.comp dA :=
    mfderiv_comp q (b.contMDiff.mdifferentiableAt (x:=a q) (by simp))
      (a.contMDiff.mdifferentiableAt (x:=q) (by simp))
  change actualBookMixedNativeTensor (b (a q))
    ((mfderiv Iˣ Iᴾ (b ∘ a) q : (D×Y)→L[ℝ](D×P)) (actualStockFreeLeftJet q.1 u,fiberSplit x))
    ((mfderiv Iˣ Iᴾ (b ∘ a) q : (D×Y)→L[ℝ](D×P)) (actualStockFreeLeftJet q.1 v,fiberSplit y))=_
  rw [hC]
  change actualBookMixedNativeTensor (b (a q))
    (dB (dA (actualStockFreeLeftJet q.1 u,fiberSplit x)))
    (dB (dA (actualStockFreeLeftJet q.1 v,fiberSplit y)))=_
  have ha (u' : D) (z : D'×W) :
      dA (u',fiberSplit z)=(u',(z.1,sliceFrame z.2)) := by
    change (mfderiv Iˣ Iᴬ (actualOriginalMarkedFiberProduct fiberSplit sliceFrame) q :
      (D×Y)→L[ℝ](D×A)) (u',fiberSplit z)=_
    rw [actualOriginalMarkedFiberProduct_jet,actualOriginalMarkedFiberCoordinates_apply]
  rw [ha,ha]
  exact (actualBookMatchedMixedAffine_pullback tag center (a q) u v
    (x.1,sliceFrame x.2) (y.1,sliceFrame y.2)).trans (by rw [hΩ])

end CannasHarness.Chapter28ActualOriginalFiberBookMixedAffine
