import CannasHarness.Chapter28ActualBookWholeSignedCoframe

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 9000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Module BigOperators
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ActualBookMatchedAffineCoframe
open CannasHarness.Chapter28ActualBookFreeCoframe
open CannasHarness.Chapter28ActualBookFreeCovectors
open CannasHarness.Chapter28ActualBookWholeSignedCoframe
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualMixedModelMomentOrbitCoordinates
open CannasHarness.Chapter28ActualBookSlicePositiveScale
open CannasHarness.Chapter28ActualMatchedComplexSliceReindex
open CannasHarness.Chapter28ActualTubeWholeOrbitDifferential

variable {J I K : Type} [Fintype J] [Fintype I] [Fintype K]
local notation "L" => (J→Circle)
local notation "D" => (CircleProductModel J)
local notation "D'" => (D→L[ℝ]ℝ)
local notation "V" => (J→ℝ)
local notation "Iᴸ" => 𝓘(ℝ,D)
local notation "A" => (D'×(K→ℂ))
local notation "P" => ((J→ℝ)×(I→ℂ))
local notation "S" => (StockMixedCell I J)
local notation "Iᵃ" => 𝓘(ℝ,A)
local notation "Iᵖ" => 𝓘(ℝ,P)
local notation "Iˢ" => (Iᴸ.prod Iᵃ)
local notation "Iᵗ" => (Iᴸ.prod Iᵖ)
local instance stockAtlas : ChartedSpace D L := standardCircleProductChartedSpace J
local instance stockLie : LieGroup Iᴸ ∞ L := standardCircleProductLieGroup J

def actualBookMatchedFiberLinear (e : I≃K) : A≃L[ℝ]P :=
  (actualBookFreeMomentumCoordinates (J:=J)).prodCongr
    (((actualBookSliceReindex e).toLinearEquiv.restrictScalars ℝ).toContinuousLinearEquiv)

/-- A genuine smooth affine model change with smooth inverse,
keeping the actual stock angular factor fixed. The momentum
value on the zero section is the true chosen center p. -/
def actualBookMatchedFiberAffine (e : I≃K) (p : V) :
    Diffeomorph Iᵃ Iᵖ A P ∞ := by
  let E := actualBookMatchedFiberLinear (J:=J) e
  let c : P := (p,0)
  exact
    { toFun := fun x↦E x+c
      invFun := fun y↦E.symm (y-c)
      left_inv := fun x↦by
        change E.symm (E x+c-c)=x
        rw [add_sub_cancel_right,E.symm_apply_apply]
      right_inv := fun y↦by
        change E (E.symm (y-c))+c=y
        rw [E.apply_symm_apply,sub_add_cancel]
      contMDiff_toFun := (E.toContinuousLinearMap.contDiff.add contDiff_const).contMDiff
      contMDiff_invFun := (E.symm.toContinuousLinearMap.contDiff.comp
        (contDiff_id.sub contDiff_const)).contMDiff }

def actualBookMatchedMixedAffine (e : I≃K) (p : V) :
    Diffeomorph Iˢ Iᵗ (L×A) S ∞ := by
  let F := actualBookMatchedFiberAffine e p
  exact
    { toFun := fun x↦(x.1,F x.2)
      invFun := fun x↦(x.1,F.symm x.2)
      left_inv := fun x↦Prod.ext rfl (F.symm_apply_apply x.2)
      right_inv := fun x↦Prod.ext rfl (F.apply_symm_apply x.2)
      contMDiff_toFun := contMDiff_fst.prodMk (F.contMDiff.comp contMDiff_snd)
      contMDiff_invFun := contMDiff_fst.prodMk (F.symm.contMDiff.comp contMDiff_snd) }

theorem actualBookMatchedMixedAffine_val (e : I≃K) (p : V) (g : L) (x : A) :
    actualBookMatchedMixedAffine e p (g,x)=
      (g,(actualBookFreeMomentumCoordinates x.1+p,actualBookSliceReindex e x.2)) := by
  change (g,(actualBookFreeMomentumCoordinates x.1+p,actualBookSliceReindex e x.2+0))=_
  rw [add_zero]

theorem actualBookMatchedMixedAffine_zero (e : I≃K) (p : V) (g : L) :
    actualBookMatchedMixedAffine e p (g,(0:A))=(g,(p,0)) := by
  rw [actualBookMatchedMixedAffine_val]
  change (g,(actualBookFreeMomentumCoordinates (0:D')+p,actualBookSliceReindex e 0))=_
  rw [map_zero,zero_add,map_zero]

/-- The exact original native derivative, rather than a
separately defined tangent-frame comparison. -/
theorem actualBookMatchedMixedAffine_mfderiv (e : I≃K) (p : V) (q : L×A) (u : D) (x : A) :
    (mfderiv Iˢ Iᵗ (actualBookMatchedMixedAffine e p) q : (D×A)→L[ℝ](D×P)) (u,x)=
      (u,actualBookMatchedFiberLinear e x) := by
  let E := actualBookMatchedFiberLinear (J:=J) e
  let c : P := (p,0)
  have hE : HasMFDerivAt Iᵃ Iᵖ (actualBookMatchedFiberAffine e p) q.2 E.toContinuousLinearMap :=
    (E.toContinuousLinearMap.hasFDerivAt.add_const c).hasMFDerivAt
  have hF : HasMFDerivAt Iˢ Iᴸ (Prod.fst : L×A→L) q (ContinuousLinearMap.fst ℝ D A) :=
    hasMFDerivAt_fst (I:=Iᴸ) (I':=Iᵃ) (x:=q)
  have hS : HasMFDerivAt Iˢ Iᵃ (Prod.snd : L×A→A) q (ContinuousLinearMap.snd ℝ D A) :=
    hasMFDerivAt_snd (I:=Iᴸ) (I':=Iᵃ) (x:=q)
  have h := (hF.prodMk (hE.comp q hS)).mfderiv
  exact congrArg (fun T : (D×A)→L[ℝ](D×P)↦T (u,x)) h

variable {Y Z : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [TopologicalSpace Z] [ChartedSpace Y Z]

/-- A left jet in the actual original product chart is exactly
the book-certified free left differential and the identity on
the original transverse slot. -/
theorem actualBookFreeLeftJet_matches_nativeTube (z : Z) (g : L) (u : D) (y : Y) :
    actualTubeLeftJetEquiv z g (u,y)=(actualStockFreeLeftJet g u,y) := by
  let IP := Iᴸ.prod 𝓘(ℝ,Y)
  let l : L→L := fun a↦g*a
  have h₁ : ContMDiff Iᴸ Iᴸ ∞ l := contMDiff_const.mul contMDiff_id
  have hL : HasMFDerivAt Iᴸ Iᴸ l (1:L) (actualStockFreeLeftJet g) :=
    (h₁.mdifferentiableAt (by simp)).hasMFDerivAt
  have hF : HasMFDerivAt IP Iᴸ (Prod.fst : L×Z→L) ((1:L),z) (ContinuousLinearMap.fst ℝ D Y) :=
    hasMFDerivAt_fst (I:=Iᴸ) (I':=𝓘(ℝ,Y)) (x:=((1:L),z))
  have hS : HasMFDerivAt IP 𝓘(ℝ,Y) (Prod.snd : L×Z→Z) ((1:L),z) (ContinuousLinearMap.snd ℝ D Y) :=
    hasMFDerivAt_snd (I:=Iᴸ) (I':=𝓘(ℝ,Y)) (x:=((1:L),z))
  have h := ((hL.comp ((1:L),z) hF).prodMk hS).mfderiv
  change actualTubeLeftJet z g (u,y)=_
  exact congrArg (fun T : (D×Y)→L[ℝ](D×Y)↦T (u,y)) h

/-- Actual original/book-affine model derivative pushes the
literal original signed cotangent-and-slice tensor to the book
native angle-and-momentum tensor, at all points. -/
theorem actualBookMatchedMixedAffine_pullback (e : I≃K) (p : V) (q : L×A)
    (u v : D) (a b : A) :
    actualBookMixedNativeTensor (actualBookMatchedMixedAffine e p q)
      ((mfderiv Iˢ Iᵗ (actualBookMatchedMixedAffine e p) q : (D×A)→L[ℝ](D×P))
        (actualStockFreeLeftJet q.1 u,a))
      ((mfderiv Iˢ Iᵗ (actualBookMatchedMixedAffine e p) q : (D×A)→L[ℝ](D×P))
        (actualStockFreeLeftJet q.1 v,b))=
      b.1 u-a.1 v+actualStandardSlicePair a.2 b.2 := by
  rw [actualBookMatchedMixedAffine_mfderiv,actualBookMatchedMixedAffine_mfderiv]
  exact actualBookMixedNativeTensor_matches_signed e (actualBookMatchedMixedAffine e p q) u v a b

end CannasHarness.Chapter28ActualBookMatchedAffineCoframe
