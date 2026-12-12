import CannasHarness.Chapter28ActualBookFreeCovectors
import CannasHarness.Chapter28ActualBookSlicePositiveScale
import CannasHarness.Chapter28ActualTubeWholeOrbitDifferential

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 9300000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Module BigOperators
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ActualBookWholeSignedCoframe
open CannasHarness.Chapter28ActualBookFreeCovectors
open CannasHarness.Chapter28ActualBookFreeCoframe
open CannasHarness.Chapter28ActualBookFiniteMixedPolarTensor
open CannasHarness.Chapter28ActualBookStockPolarSignedJet
open CannasHarness.Chapter28ActualBookPolarSymplecticPullback
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualStockPeriodExponentialJet
open CannasHarness.Chapter28ActualMixedModelMomentOrbitCoordinates
open CannasHarness.Chapter28ActualBookSlicePositiveScale
open CannasHarness.Chapter28ActualMatchedComplexSliceReindex
open CannasHarness.Chapter28ActualTubeWholeOrbitDifferential

variable {J I K : Type} [Fintype J] [Fintype I] [Fintype K]
local notation "L" => (J→Circle)
local notation "D" => (CircleProductModel J)
local notation "V" => (J→ℝ)
local notation "D'" => (D→L[ℝ]ℝ)
local notation "Iᴸ" => 𝓘(ℝ,D)
local notation "E₁" => (EuclideanSpace ℝ (Fin 1))
local notation "S" => (StockMixedCell I J)
local notation "P" => ((J→ℝ)×(I→ℂ))
local notation "X" => (D×P)
local instance stockAtlas : ChartedSpace D L := standardCircleProductChartedSpace J
local instance stockLie : LieGroup Iᴸ ∞ L := standardCircleProductLieGroup J

/-- The book's genuine full mixed tensor expression in its own
native polar coordinates. All active complex and free tangent
slots are retained even on a collapsed orbit. -/
def actualBookMixedNativeTensor (x : S) (u v : X) : ℝ :=
  (∑i : I,(2*Real.pi)⁻¹*complexCoordinateArea (u.2.2 i) (v.2.2 i))+
    ∑j : J,(bookStockCircleAngleJet (x.1 j) (bookMixedPolarPairJet j x u).1*v.2.1 j-
      u.2.1 j*bookStockCircleAngleJet (x.1 j) (bookMixedPolarPairJet j x v).1)

/-- Left-translate the actual normalized angle tangent and use the
true dual coordinate map and correctly scaled active slice. -/
def actualBookMatchedCoframeVector (e : I≃K) (g : L)
    (u : D) (x : D'×(K→ℂ)) : X :=
  (actualStockFreeLeftJet g u,(actualBookFreeMomentumCoordinates x.1,actualBookSliceReindex e x.2))

/-- The full actual book mixed tensor matches the original
signed orbit-cotangent-slice expression. No only-horizontal
or only-tangent-to-orbit restriction is present. -/
theorem actualBookMixedNativeTensor_matches_signed (e : I≃K) (x : S)
    (u v : D) (a b : D'×(K→ℂ)) :
    actualBookMixedNativeTensor x
      (actualBookMatchedCoframeVector e x.1 u a)
      (actualBookMatchedCoframeVector e x.1 v b)=
      b.1 u-a.1 v+actualStandardSlicePair a.2 b.2 := by
  obtain ⟨u',rfl⟩ := (actualStockPeriodExponentialJet_bijective (K:=J)).2 u
  obtain ⟨v',rfl⟩ := (actualStockPeriodExponentialJet_bijective (K:=J)).2 v
  unfold actualBookMixedNativeTensor
  have active :
      (∑i : I,(2*Real.pi)⁻¹*
        complexCoordinateArea (actualBookSliceReindex e a.2 i) (actualBookSliceReindex e b.2 i))=
      actualStandardSlicePair a.2 b.2 := by
    rw [←Finset.mul_sum]
    exact actualBookSliceReindex_symplectic e a.2 b.2
  change
    (∑i : I,(2*Real.pi)⁻¹*
      complexCoordinateArea (actualBookSliceReindex e a.2 i) (actualBookSliceReindex e b.2 i))+
    (∑j : J,(bookStockCircleAngleJet (x.1 j)
      (bookMixedPolarPairJet j x (actualBookMatchedCoframeVector e x.1
        (actualStockPeriodExponentialJet u') a)).1*actualBookFreeMomentumCoordinates b.1 j-
      actualBookFreeMomentumCoordinates a.1 j*bookStockCircleAngleJet (x.1 j)
        (bookMixedPolarPairJet j x (actualBookMatchedCoframeVector e x.1
          (actualStockPeriodExponentialJet v') b)).1))=_
  rw [active]
  simp_rw [actualBookMixedPairJet_angle]
  simp only [actualBookMatchedCoframeVector]
  simp_rw [actualBookFreeAngle_of_leftPeriodJet]
  rw [Finset.sum_sub_distrib,actualBookFreeMomentum_eval_periodSum b.1 u',
    actualBookFreeMomentum_eval_periodSum a.1 v']
  have hh : (∑j : J,actualBookFreeMomentumCoordinates a.1 j*v' j)=
      (∑j : J,v' j*actualBookFreeMomentumCoordinates a.1 j) :=
    Finset.sum_congr rfl (fun _ _↦mul_comm _ _)
  rw [hh]
  ring

end CannasHarness.Chapter28ActualBookWholeSignedCoframe
