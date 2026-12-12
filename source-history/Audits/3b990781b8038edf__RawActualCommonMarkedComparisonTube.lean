import CannasHarness.Chapter28ActualTwoChartMarkedRelativeComparison
import CannasHarness.Chapter29StandardCircleProductManifold

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 11100000
noncomputable section
open Set Function Topology TopologicalSpace
open scoped ContDiff Manifold
namespace CannasHarness.RawActualCommonMarkedComparisonTube
open CannasHarness.Smooth
open CannasHarness.Chapter28ActualPartialDiffeomorphOpenImage
open CannasHarness.Chapter28ActualCommonMarkedConvexComparisonTube
open CannasHarness.Chapter28ActualTwoChartMarkedRelativeComparison
open CannasHarness.Chapter29StandardCircleProductManifold

def rawShift2 : Diffeomorph 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) ℝ ℝ ∞ where
  toFun x := x+2
  invFun x := x-2
  left_inv x := add_sub_cancel_right x 2
  right_inv x := sub_add_cancel x 2
  contMDiff_toFun := (contDiff_id.add contDiff_const).contMDiff
  contMDiff_invFun := (contDiff_id.sub contDiff_const).contMDiff

def rawInterval : Opens ℝ := ⟨Ioo (-1) 1,isOpen_Ioo⟩
def rawZero : rawInterval := ⟨0,by norm_num [rawInterval]⟩

private theorem rawShift_partialOpen_subset :
    (rawInterval : Set ℝ)⊆rawShift2.toPartialDiffeomorph.source := subset_univ _

theorem rawLiteralTranslation_forward :
    (actualPartialDiffeomorphRestrictOpen rawShift2.toPartialDiffeomorph rawInterval
      rawShift_partialOpen_subset rawZero).val=2 := by
  rw [actualPartialDiffeomorphRestrictOpen_apply]
  change (0:ℝ)+2=2
  norm_num

theorem rawLiteralTranslation_actualInverse :
    let f := actualPartialDiffeomorphRestrictOpen rawShift2.toPartialDiffeomorph rawInterval
      rawShift_partialOpen_subset
    (f.symm (f rawZero)).val=0 := by
  intro f
  rw [f.symm_apply_apply]
  rfl

local notation "L" => (Unit→Circle)
local notation "DRaw" => CircleProductModel Unit
local notation "Iᴾ" => (𝓘(ℝ,DRaw).prod 𝓘(ℝ,ℝ))
local instance rawStockChart : ChartedSpace DRaw L := standardCircleProductChartedSpace Unit
local instance rawStockLie : LieGroup 𝓘(ℝ,DRaw) ∞ L := standardCircleProductLieGroup Unit
local instance rawStockFullProductChart : ChartedSpace (DRaw×ℝ) (L×ℝ) := prodChartedSpace DRaw L ℝ ℝ
local instance rawStockOpenProductChart (A : Opens ℝ) : ChartedSpace (DRaw×ℝ) (L×A) :=
  prodChartedSpace DRaw L ℝ A
local instance rawStockFullSmooth : IsManifold 𝓘(ℝ,DRaw×ℝ) ∞ (L×ℝ) := by
  rw [modelWithCornersSelf_prod]
  exact IsManifold.prod (I:=𝓘(ℝ,DRaw)) (I':=𝓘(ℝ,ℝ)) (n:=∞) L ℝ 
local instance rawStockOpenSmooth (A : Opens ℝ) : IsManifold 𝓘(ℝ,DRaw×ℝ) ∞ (L×A) := by
  rw [modelWithCornersSelf_prod]
  exact IsManifold.prod (I:=𝓘(ℝ,DRaw)) (I':=𝓘(ℝ,ℝ)) (n:=∞) L A

def rawStockTransverseShift (c : ℝ) : Diffeomorph Iᴾ Iᴾ (L×ℝ) (L×ℝ) ∞ where
  toFun x := (x.1,x.2+c)
  invFun x := (x.1,x.2-c)
  left_inv x := Prod.ext rfl (add_sub_cancel_right x.2 c)
  right_inv x := Prod.ext rfl (sub_add_cancel x.2 c)
  contMDiff_toFun := contMDiff_fst.prodMk
    ((contDiff_id.add contDiff_const).contMDiff.comp contMDiff_snd)
  contMDiff_invFun := contMDiff_fst.prodMk
    ((contDiff_id.sub contDiff_const).contMDiff.comp contMDiff_snd)

def rawStockTransversePartial (c : ℝ) :
    PartialDiffeomorph Iᴾ 𝓘(ℝ,DRaw×ℝ) (L×ℝ) (L×ℝ) ∞ :=
  (show Diffeomorph Iᴾ 𝓘(ℝ,DRaw×ℝ) (L×ℝ) (L×ℝ) ∞ from
    ⟨(rawStockTransverseShift c).toEquiv,
      (by rw [modelWithCornersSelf_prod]; exact (rawStockTransverseShift c).contMDiff),
      (by rw [modelWithCornersSelf_prod]; exact (rawStockTransverseShift c).symm.contMDiff)⟩).toPartialDiffeomorph

theorem rawTwoActualStockShiftCharts_haveCommonTube :
    ∃ A : Opens ℝ,(0:ℝ)∈A ∧ Convex ℝ (A:Set ℝ) ∧
      ∃ (U V : Opens (L×ℝ))
        (e : Diffeomorph Iᴾ 𝓘(ℝ,DRaw×ℝ) (L×A) U ∞)
        (f : Diffeomorph Iᴾ 𝓘(ℝ,DRaw×ℝ) (L×A) V ∞),
        ∀ x : L×A,(e x).val=(x.1,x.2.val+2) ∧ (f x).val=(x.1,x.2.val-3) := by
  let e := rawStockTransversePartial 2
  let f := rawStockTransversePartial (-3)
  let R : L→*(ℝ≃L[ℝ]ℝ) := 1
  have hR : Continuous (fun g : L↦(R g).toContinuousLinearMap) := by
    change Continuous (fun _ : L↦(1:ℝ≃L[ℝ]ℝ).toContinuousLinearMap)
    exact continuous_const
  have hZ (l : L) : (l,(0:ℝ))∈e.source∩f.source := ⟨mem_univ _,mem_univ _⟩
  obtain ⟨A,h0,hA,_hinv,hA₀,hA₁,d₀,d₁,hD⟩ :=
    exists_actualCommonMarkedConvexComparisonTube (D:=DRaw) (E:=DRaw×ℝ) (F:=DRaw×ℝ) e f hZ R hR
  refine ⟨A,h0,hA,_,_,d₀,d₁,?_⟩
  intro x
  obtain ⟨h₀,h₁⟩ := hD x
  exact ⟨h₀,h₁.trans (Prod.ext rfl (sub_eq_add_neg x.2.val 3).symm)⟩

/-- A genuine original stock product chart yields a symplectic
pullback of the entire original form, not only evaluation at zero. -/
theorem rawActualStockShift_global_pulledForm
    (w : SymplecticForm (DRaw×ℝ) (L×ℝ)) :
    let A : Opens ℝ := rawInterval
    let e := rawStockTransversePartial 2
    let h : ((univ:Set L)×ˢ(A:Set ℝ))⊆e.source := subset_univ _
    (Form.pullback (E:=DRaw×ℝ) (F:=DRaw×ℝ)
      (fun x : L×A↦(actualMarkedProductTubeDiffeomorph (D:=DRaw) (E:=DRaw×ℝ) e A h x).val) w.form).IsSymplectic := by
  intro A e h
  exact (actualMarkedOpenChartSymplecticForm A _ (actualMarkedProductTubeDiffeomorph (D:=DRaw) (E:=DRaw×ℝ) e A h) w).isSymplectic

end CannasHarness.RawActualCommonMarkedComparisonTube

#print axioms CannasHarness.Chapter28ActualPartialDiffeomorphOpenImage.actualPartialDiffeomorphOpenImage
#print axioms CannasHarness.Chapter28ActualPartialDiffeomorphOpenImage.actualPartialDiffeomorphOpenImage_le_target
#print axioms CannasHarness.Chapter28ActualPartialDiffeomorphOpenImage.actualPartialDiffeomorphOpenForward
#print axioms CannasHarness.Chapter28ActualPartialDiffeomorphOpenImage.actualPartialDiffeomorphOpenInverse
#print axioms CannasHarness.Chapter28ActualPartialDiffeomorphOpenImage.actualPartialDiffeomorphRestrictOpen
#print axioms CannasHarness.Chapter28ActualPartialDiffeomorphOpenImage.actualPartialDiffeomorphRestrictOpen_apply
#print axioms CannasHarness.Chapter28ActualPartialDiffeomorphOpenImage.actualPartialDiffeomorphRestrictOpen_symm_apply
#print axioms CannasHarness.Chapter28ActualCommonMarkedConvexComparisonTube.actualMarkedProductCarrier
#print axioms CannasHarness.Chapter28ActualCommonMarkedConvexComparisonTube.actualMarkedProductCarrierDiffeomorph
#print axioms CannasHarness.Chapter28ActualCommonMarkedConvexComparisonTube.actualMarkedProductCarrierDiffeomorph_apply
#print axioms CannasHarness.Chapter28ActualCommonMarkedConvexComparisonTube.actualMarkedProductTubeDiffeomorph
#print axioms CannasHarness.Chapter28ActualCommonMarkedConvexComparisonTube.actualMarkedProductTubeDiffeomorph_apply
#print axioms CannasHarness.Chapter28ActualCommonMarkedConvexComparisonTube.exists_actualCommonMarkedConvexComparisonTube
#print axioms CannasHarness.Chapter28ActualTwoChartMarkedRelativeComparison.actualMarkedChartFlattenSource
#print axioms CannasHarness.Chapter28ActualTwoChartMarkedRelativeComparison.actualMarkedOpenChartSymplecticForm
#print axioms CannasHarness.Chapter28ActualTwoChartMarkedRelativeComparison.actualMarkedOpenChartEmbedding_contMDiff
#print axioms CannasHarness.Chapter28ActualTwoChartMarkedRelativeComparison.actualMarkedOpenChartSymplecticForm_invariant
#print axioms CannasHarness.Chapter28ActualTwoChartMarkedRelativeComparison.exists_actualTwoChartMarkedRelativeComparison
#print axioms CannasHarness.RawActualCommonMarkedComparisonTube.rawLiteralTranslation_forward
#print axioms CannasHarness.RawActualCommonMarkedComparisonTube.rawLiteralTranslation_actualInverse
#print axioms CannasHarness.RawActualCommonMarkedComparisonTube.rawTwoActualStockShiftCharts_haveCommonTube
#print axioms CannasHarness.RawActualCommonMarkedComparisonTube.rawActualStockShift_global_pulledForm
