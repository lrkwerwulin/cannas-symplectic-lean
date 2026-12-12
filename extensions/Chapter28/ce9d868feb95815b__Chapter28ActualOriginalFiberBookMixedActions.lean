import CannasHarness.Chapter28ActualOriginalFiberBookMixedAffine

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Module
open scoped Manifold ContDiff
namespace CannasHarness.Chapter28ActualOriginalFiberBookMixedActions
open CannasHarness.Chapter28ActualOriginalFiberBookMixedAffine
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
local instance stockAtlas : ChartedSpace D L := standardCircleProductChartedSpace J

variable {H : Type} [Group H]

/-- The SAME affine chart sends the actual original marked group
action to the literal book action on both the original free angles
and the properly collapsed complex coordinates. In the cotangent
slot the subgroup fixes the original dual space exactly. -/
theorem actualOriginalMarkedFiberBookMixed_action
    (fiberSplit : (D'×W)≃L[ℝ]Y) (sliceFrame : W≃L[ℝ](K→ℂ))
    (tag : I≃K) (center : J→ℝ)
    (ρ : H→*(W≃L[ℝ]W))
    (χ : K→H→*Circle) (ψ : I→H→*Circle) (hχ : ∀j,ψ j=χ (tag j))
    (hτ : ∀ (h : H)(w : W)(k : K),sliceFrame (ρ h w) k=(χ k h:ℂ)*sliceFrame w k)
    (a g : L) (h : H) (x : D'×W) :
    actualOriginalMarkedFiberBookMixed fiberSplit sliceFrame tag center (a*g,fiberSplit (x.1,ρ h x.2))=
      stockMixedAct (a,fun i↦ψ i h) (actualOriginalMarkedFiberBookMixed fiberSplit sliceFrame tag center (g,fiberSplit x)) := by
  rw [actualOriginalMarkedFiberBookMixed_apply,actualOriginalMarkedFiberBookMixed_apply]
  have hT : sliceFrame (ρ h x.2)=actualComplexSliceCharacterAction χ h (sliceFrame x.2) := funext (hτ h x.2)
  change (a*g,(actualBookFreeMomentumCoordinates x.1+center,
      actualBookSliceReindex tag (sliceFrame (ρ h x.2))))=
    (a*g,(actualBookFreeMomentumCoordinates x.1+center,
      actualComplexSliceCharacterAction ψ h (actualBookSliceReindex tag (sliceFrame x.2))))
  rw [hT,actualBookSliceReindex_intertwines tag χ ψ hχ h]

/-- Both actual normalized moment contributions are read off from
the SAME affine chart: the free momentum is affine, and the active
quadratic coefficients use exactly the book half-normalization. -/
theorem actualOriginalMarkedFiberBookMixed_moment
    (fiberSplit : (D'×W)≃L[ℝ]Y) (sliceFrame : W≃L[ℝ](K→ℂ))
    (tag : I≃K) (center : J→ℝ)
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (n : K→(V→L[ℝ]ℝ)) (m : I→(V→L[ℝ]ℝ)) (hm : ∀i,m i=n (tag i))
    (g : L) (x : D'×W) :
    (actualOriginalMarkedFiberBookMixed fiberSplit sliceFrame tag center (g,fiberSplit x)).2.1=actualBookFreeMomentumCoordinates x.1+center ∧
    actualBookNormalizedSliceMoment m (actualOriginalMarkedFiberBookMixed fiberSplit sliceFrame tag center (g,fiberSplit x)).2.2=actualStandardSliceMoment n (sliceFrame x.2) := by
  rw [actualOriginalMarkedFiberBookMixed_apply]
  exact ⟨rfl,actualBookSliceReindex_preserves_moment tag n m hm (sliceFrame x.2)⟩

end CannasHarness.Chapter28ActualOriginalFiberBookMixedActions
