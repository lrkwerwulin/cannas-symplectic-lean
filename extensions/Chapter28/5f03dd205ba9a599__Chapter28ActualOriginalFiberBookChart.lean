import CannasHarness.Chapter28ActualOriginalFiberBookMixedActions
import CannasHarness.CodexAIGCChapter01Manifold

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Module
open scoped Manifold ContDiff
namespace CannasHarness.Chapter28ActualOriginalFiberBookChart
open CannasHarness.Smooth
open CannasHarness.Chapter28ActualOriginalFiberBookMixedAffine
open CannasHarness.Chapter28ActualOriginalFiberBookMixedActions
open CannasHarness.Chapter28ActualBookWholeSignedCoframe
open CannasHarness.Chapter28ActualBookFreeCoframe
open CannasHarness.Chapter28ActualBookFreeCovectors
open CannasHarness.Chapter28ActualBookSlicePositiveScale
open CannasHarness.Chapter28ActualMatchedComplexSliceReindex
open CannasHarness.Chapter28ActualMixedModelMomentOrbitCoordinates
open CannasHarness.Chapter29StandardCircleProductManifold

variable {I J K W Y E Q : Type} [Fintype I] [Fintype J] [Fintype K]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace Q] [ChartedSpace E Q]
local notation "L" => (J→Circle)
local notation "D" => (CircleProductModel J)
local notation "D'" => (D→L[ℝ]ℝ)
local notation "P" => ((J→ℝ)×(I→ℂ))
local notation "X" => (L×Y)
local notation "S" => (StockMixedCell I J)
local notation "Iᴸ" => 𝓘(ℝ,D)
local notation "Iˣ" => (Iᴸ.prod 𝓘(ℝ,Y))
local notation "Iᴾ" => (Iᴸ.prod 𝓘(ℝ,P))
local notation "IQ" => 𝓘(ℝ,E)
local instance stockAtlas : ChartedSpace D L := standardCircleProductChartedSpace J

/-- Actual affine native precomposition of a genuine book open chart,
with the literal inverse, not a formal composition of tangent frames. -/
def actualOriginalFiberBookChart (fiberSplit : (D'×W)≃L[ℝ]Y)
    (sliceFrame : W≃L[ℝ](K→ℂ)) (tag : I≃K) (center : J→ℝ)
    (EBook : PartialDiffeomorph Iᴾ IQ S Q ∞) :
    PartialDiffeomorph Iˣ IQ X Q ∞ :=
  (actualOriginalMarkedFiberBookMixed fiberSplit sliceFrame tag center).toPartialDiffeomorph.trans EBook

theorem actualOriginalFiberBookChart_source (fiberSplit : (D'×W)≃L[ℝ]Y)
    (sliceFrame : W≃L[ℝ](K→ℂ)) (tag : I≃K) (center : J→ℝ)
    (EBook : PartialDiffeomorph Iᴾ IQ S Q ∞) (x : X) :
    x∈(actualOriginalFiberBookChart fiberSplit sliceFrame tag center EBook).source ↔
      actualOriginalMarkedFiberBookMixed fiberSplit sliceFrame tag center x∈EBook.source := by
  change (x∈univ ∧ actualOriginalMarkedFiberBookMixed fiberSplit sliceFrame tag center x∈EBook.source)↔_
  exact ⟨And.right,fun h↦⟨mem_univ _,h⟩⟩

theorem actualOriginalFiberBookChart_center (fiberSplit : (D'×W)≃L[ℝ]Y)
    (sliceFrame : W≃L[ℝ](K→ℂ)) (tag : I≃K) (center : J→ℝ)
    (EBook : PartialDiffeomorph Iᴾ IQ S Q ∞)
    (hCenter : ∀ g : L,(g,(center,(0:I→ℂ)))∈EBook.source)
    (g : L) :
    (g,(0:Y))∈(actualOriginalFiberBookChart fiberSplit sliceFrame tag center EBook).source ∧
      actualOriginalFiberBookChart fiberSplit sliceFrame tag center EBook (g,0)=EBook (g,(center,0)) := by
  refine ⟨?_,?_⟩
  · rw [actualOriginalFiberBookChart_source,actualOriginalMarkedFiberBookMixed_zero]
    exact hCenter g
  · change EBook (actualOriginalMarkedFiberBookMixed fiberSplit sliceFrame tag center (g,0))=_
    rw [actualOriginalMarkedFiberBookMixed_zero]

/-- Quantitative chain from the real native reduced chart to exact
signed original coordinates. These are full tangent vectors to the
entire carrier; the equality is not restricted to the zero orbit. -/
theorem actualOriginalFiberBookChart_tensor (fiberSplit : (D'×W)≃L[ℝ]Y)
    (sliceFrame : W≃L[ℝ](K→ℂ)) (tag : I≃K) (center : J→ℝ)
    (EBook : PartialDiffeomorph Iᴾ IQ S Q ∞) (ΩQ : Form E Q 2)
    (hBook : ∀ z∈EBook.source,∀ u v : D×P,
      Form.eval₂ ΩQ (EBook z)
        ((mfderiv Iᴾ IQ EBook z : (D×P)→L[ℝ]E) u)
        ((mfderiv Iᴾ IQ EBook z : (D×P)→L[ℝ]E) v)=actualBookMixedNativeTensor z u v)
    (ΩW : W→W→ℝ) (hΩ : ∀ x y,actualStandardSlicePair (sliceFrame x) (sliceFrame y)=ΩW x y)
    (q : X) (hq : q∈(actualOriginalFiberBookChart fiberSplit sliceFrame tag center EBook).source)
    (u v : D) (x y : D'×W) :
    let C := actualOriginalFiberBookChart fiberSplit sliceFrame tag center EBook
    let d : (D×Y)→L[ℝ]E := mfderiv Iˣ IQ C q
    Form.eval₂ ΩQ (C q) (d (actualStockFreeLeftJet q.1 u,fiberSplit x)) (d (actualStockFreeLeftJet q.1 v,fiberSplit y))=
      y.1 u-x.1 v+ΩW x.2 y.2 := by
  let ABook := actualOriginalMarkedFiberBookMixed fiberSplit sliceFrame tag center
  let B : S→Q := EBook
  let dB : (D×P)→L[ℝ]E := mfderiv Iᴾ IQ B (ABook q)
  let dA : (D×Y)→L[ℝ](D×P) := mfderiv Iˣ Iᴾ ABook q
  have hq' : ABook q∈EBook.source :=
    (actualOriginalFiberBookChart_source fiberSplit sliceFrame tag center EBook q).mp hq
  have hD : (mfderiv Iˣ IQ (B ∘ ABook) q : (D×Y)→L[ℝ]E)=dB.comp dA :=
    mfderiv_comp q (EBook.mdifferentiableAt (by simp) hq') (ABook.contMDiff.mdifferentiableAt (by simp))
  change Form.eval₂ ΩQ (B (ABook q))
    ((mfderiv Iˣ IQ (B ∘ ABook) q : (D×Y)→L[ℝ]E) (actualStockFreeLeftJet q.1 u,fiberSplit x))
    ((mfderiv Iˣ IQ (B ∘ ABook) q : (D×Y)→L[ℝ]E) (actualStockFreeLeftJet q.1 v,fiberSplit y))=_
  rw [hD]
  change Form.eval₂ ΩQ (B (ABook q))
    (dB (dA (actualStockFreeLeftJet q.1 u,fiberSplit x)))
    (dB (dA (actualStockFreeLeftJet q.1 v,fiberSplit y)))=_
  exact (hBook (ABook q) hq' (dA (actualStockFreeLeftJet q.1 u,fiberSplit x))
    (dA (actualStockFreeLeftJet q.1 v,fiberSplit y))).trans
      (actualOriginalMarkedFiberBookMixed_wholeTensor fiberSplit sliceFrame tag center ΩW hΩ q u v x y)

end CannasHarness.Chapter28ActualOriginalFiberBookChart
