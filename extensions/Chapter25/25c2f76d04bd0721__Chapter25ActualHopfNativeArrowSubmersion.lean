import CannasHarness.Chapter25ActualHopfNativeFibreGroupoid

/-! The source and target of the actual original Hopf fibre arrows are
first projections in exact native product coordinates. Holding the true
arrow phase fixed gives smooth sections through every source point;
reversal gives the corresponding true target sections. Differentiating
those exact identities splits the native differentials. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section

namespace CannasHarness.Chapter25ActualHopfNativeArrowSubmersion
open Set Function
open scoped ContDiff Manifold
open CannasHarness.Smooth.Ch11ActualS3Stereo
open CannasHarness.Chapter24WeightedSupportCircle (RadianGroup)
open CannasHarness.Chapter25ActualHopfRoundProjection
open CannasHarness.Chapter25ActualHopfNativeRoundMap
open CannasHarness.Chapter25ActualHopfNativeRadianAction
open CannasHarness.Chapter25ActualHopfNativeFibreDivision
open CannasHarness.Chapter25ActualHopfNativeFibreProduct
open CannasHarness.Chapter25ActualHopfNativeFibreGroupoid

attribute [local instance] hopfS3ChartedSpace actualHopfRadianGroupChartedSpace
  actualHopfFibrePairChartedSpace
local notation "IT" => 𝓘(ℝ,X3)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IJ" => ModelWithCorners.prod IT IR
local notation "A" => ActualHopfFibrePair

/-- The inverse is the very same already verified smooth reversal. -/
def actualHopfArrowReversalDiffeomorph : Diffeomorph IJ IJ A A ∞ where
  toEquiv := {
    toFun := actualHopfArrowInv
    invFun := actualHopfArrowInv
    left_inv := actualHopfArrowInv_involutive
    right_inv := actualHopfArrowInv_involutive }
  contMDiff_toFun := actualHopfArrowInv_contMDiff
  contMDiff_invFun := actualHopfArrowInv_contMDiff

/-- Same native product, but using the target point instead of the
source. This is the actual original action graph followed by reversal. -/
def actualHopfArrowTargetProductDiffeomorph :
    Diffeomorph IJ IJ (HopfS3 × RadianGroup) A ∞ :=
  actualHopfFibrePairDiffeomorph.trans actualHopfArrowReversalDiffeomorph

theorem actualHopfArrowSource_product_fst :
    actualHopfArrowSource ∘ actualHopfFibrePairDiffeomorph = Prod.fst := rfl

theorem actualHopfArrowTarget_product_fst :
    actualHopfArrowTarget ∘ actualHopfArrowTargetProductDiffeomorph = Prod.fst := rfl

/-- The fixed phase is the actual division from the source of a to its
target. Nothing is chosen in a particular cap or chart. -/
def actualHopfArrowSourceSection (a : A) (z : HopfS3) : A :=
  actualHopfFibrePairDiffeomorph (z,actualHopfArrowPhase a)

theorem actualHopfArrowSourceSection_contMDiff (a : A) :
    ContMDiff IT IJ ∞ (actualHopfArrowSourceSection a) :=
  actualHopfFibrePairDiffeomorph.contMDiff_toFun.comp
    (contMDiff_id.prodMk contMDiff_const)

theorem actualHopfArrowSourceSection_comp (a : A) :
    actualHopfArrowSource ∘ actualHopfArrowSourceSection a = id := rfl

theorem actualHopfArrowSourceSection_through (a : A) :
    actualHopfArrowSourceSection a (actualHopfArrowSource a) = a := by
  have h : actualHopfFibrePairDiffeomorph.symm a =
      (actualHopfArrowSource a,actualHopfArrowPhase a) :=
    actualHopfFibrePairDiffeomorph_inverse a
  change actualHopfFibrePairDiffeomorph (actualHopfArrowSource a,actualHopfArrowPhase a) = a
  rw [← h,Diffeomorph.apply_symm_apply]

def actualHopfArrowTargetSection (a : A) : HopfS3 → A :=
  actualHopfArrowInv ∘ actualHopfArrowSourceSection (actualHopfArrowInv a)

theorem actualHopfArrowTargetSection_contMDiff (a : A) :
    ContMDiff IT IJ ∞ (actualHopfArrowTargetSection a) :=
  actualHopfArrowInv_contMDiff.comp
    (actualHopfArrowSourceSection_contMDiff (actualHopfArrowInv a))

theorem actualHopfArrowTargetSection_comp (a : A) :
    actualHopfArrowTarget ∘ actualHopfArrowTargetSection a = id := rfl

theorem actualHopfArrowTargetSection_through (a : A) :
    actualHopfArrowTargetSection a (actualHopfArrowTarget a) = a := by
  change actualHopfArrowInv (actualHopfArrowSourceSection (actualHopfArrowInv a)
    (actualHopfArrowSource (actualHopfArrowInv a))) = a
  rw [actualHopfArrowSourceSection_through,actualHopfArrowInv_involutive]

private theorem actualHopfArrow_split_on_section (q : A → HopfS3) (L : HopfS3 → A) (a : A)
    (hq : ContMDiff IJ IT ∞ q) (hL : ContMDiff IT IJ ∞ L)
    (hcomp : q ∘ L = id) (ha : L (q a) = a) :
    (mfderiv IJ IT q a).comp (mfderiv IT IJ L (q a)) =
      ContinuousLinearMap.id ℝ (TangentSpace IT (q a)) := by
  have hOuter : MDifferentiableAt IJ IT q a := hq.mdifferentiableAt (by simp)
  have hInner : MDifferentiableAt IT IJ L (q a) := hL.mdifferentiableAt (by simp)
  have h := mfderiv_comp_of_eq hOuter hInner ha
  rw [hcomp,mfderiv_id,ha] at h
  exact h.symm

theorem actualHopfArrowSource_mfderiv_split (a : A) :
    (mfderiv IJ IT actualHopfArrowSource a).comp
      (mfderiv IT IJ (actualHopfArrowSourceSection a) (actualHopfArrowSource a)) =
      ContinuousLinearMap.id ℝ (TangentSpace IT (actualHopfArrowSource a)) :=
  actualHopfArrow_split_on_section _ _ a actualHopfArrowSource_contMDiff
    (actualHopfArrowSourceSection_contMDiff a) (actualHopfArrowSourceSection_comp a)
    (actualHopfArrowSourceSection_through a)

theorem actualHopfArrowTarget_mfderiv_split (a : A) :
    (mfderiv IJ IT actualHopfArrowTarget a).comp
      (mfderiv IT IJ (actualHopfArrowTargetSection a) (actualHopfArrowTarget a)) =
      ContinuousLinearMap.id ℝ (TangentSpace IT (actualHopfArrowTarget a)) :=
  actualHopfArrow_split_on_section _ _ a actualHopfArrowTarget_contMDiff
    (actualHopfArrowTargetSection_contMDiff a) (actualHopfArrowTargetSection_comp a)
    (actualHopfArrowTargetSection_through a)

theorem actualHopfArrowSource_mfderiv_surjective (a : A) :
    Surjective (mfderiv IJ IT actualHopfArrowSource a) := by
  intro v
  exact ⟨mfderiv IT IJ (actualHopfArrowSourceSection a) (actualHopfArrowSource a) v,
    DFunLike.congr_fun (actualHopfArrowSource_mfderiv_split a) v⟩

theorem actualHopfArrowTarget_mfderiv_surjective (a : A) :
    Surjective (mfderiv IJ IT actualHopfArrowTarget a) := by
  intro v
  exact ⟨mfderiv IT IJ (actualHopfArrowTargetSection a) (actualHopfArrowTarget a) v,
    DFunLike.congr_fun (actualHopfArrowTarget_mfderiv_split a) v⟩

#print axioms actualHopfArrowReversalDiffeomorph
#print axioms actualHopfArrowSource_product_fst
#print axioms actualHopfArrowTarget_product_fst
#print axioms actualHopfArrowSourceSection_contMDiff
#print axioms actualHopfArrowSourceSection_comp
#print axioms actualHopfArrowSourceSection_through
#print axioms actualHopfArrowTargetSection_contMDiff
#print axioms actualHopfArrowTargetSection_comp
#print axioms actualHopfArrowTargetSection_through
#print axioms actualHopfArrowSource_mfderiv_split
#print axioms actualHopfArrowTarget_mfderiv_split
#print axioms actualHopfArrowSource_mfderiv_surjective
#print axioms actualHopfArrowTarget_mfderiv_surjective
end CannasHarness.Chapter25ActualHopfNativeArrowSubmersion
