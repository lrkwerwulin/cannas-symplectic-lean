import CannasHarness.Chapter28ActualMarkedRelativeEndpoint
import CannasHarness.Chapter28ActualInvariantComparisonOrbitGerm

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function TopologicalSpace
open scoped Manifold ContDiff
namespace ActualRelativeEndpointRAW
open CannasHarness.Chapter28ActualNativeComparisonOpenTransport
open CannasHarness.Chapter28ActualPartialDiffeomorphOpenImage
open CannasHarness.Chapter28ActualCompactInvariantComparisonWindow

local notation "IR" => 𝓘(ℝ,ℝ)

def rawShift (a : ℝ) : Diffeomorph IR IR ℝ ℝ ∞ where
  toFun x := x+a
  invFun x := x-a
  left_inv x := add_sub_cancel_right x a
  right_inv x := sub_add_cancel x a
  contMDiff_toFun := (contDiff_id.add contDiff_const).contMDiff
  contMDiff_invFun := (contDiff_id.sub contDiff_const).contMDiff

def rawSource : Opens ℝ := ⟨Set.Ioo (-1) 1,isOpen_Ioo⟩
def rawCenter : rawSource := ⟨0,by constructor <;> norm_num⟩

local notation "E₀" => (rawShift 2).toPartialDiffeomorph
local notation "E₁" => (rawShift 1).toPartialDiffeomorph
local notation "C0" => (rawShift 5).toPartialDiffeomorph

theorem raw_open_comparison_actual_nontrivial_value :
    (actualNativeRelativeOpenComparison E₀ E₁ C0 rawSource
      (fun x _↦mem_univ x) (fun x _↦mem_univ x) (fun _ _↦mem_univ _)
      (actualPartialDiffeomorphRestrictOpen E₀ rawSource (fun x _↦mem_univ x) rawCenter):ℝ)=6 := by
  rw [actualNativeRelativeOpenComparison_value]
  change (0:ℝ)+5+1=6
  norm_num

def rawWide : Opens ℝ := ⟨Set.Ioo (-2) 2,isOpen_Ioo⟩

theorem raw_actual_nested_product_preconnected :
    IsPreconnected ({x:Unit×rawWide | x.2.val∈rawSource}:Set (Unit×rawWide)) := by
  have hL : rawSource≤rawWide := by
    intro x hx
    change -1<x∧x<1 at hx
    change -2<x∧x<2
    exact ⟨by linarith [hx.1],by linarith [hx.2]⟩
  exact actualMarkedOpenProduct_preconnected rawWide rawSource hL (convex_Ioo _ _)

end ActualRelativeEndpointRAW

#print axioms CannasHarness.Chapter28ActualNativeComparisonOpenTransport.actualNativeFullDiffeomorph_pullback_injective
#print axioms CannasHarness.Chapter28ActualNativeComparisonOpenTransport.actualNativeComparison_form_from_parameter
#print axioms CannasHarness.Chapter28ActualNativeComparisonOpenTransport.actualNativeRelativeComposite
#print axioms CannasHarness.Chapter28ActualNativeComparisonOpenTransport.actualNativeRelativeComposite_source_of
#print axioms CannasHarness.Chapter28ActualNativeComparisonOpenTransport.actualNativeRelativeComposite_value
#print axioms CannasHarness.Chapter28ActualNativeComparisonOpenTransport.actualNativeRelativeOpenImage_le
#print axioms CannasHarness.Chapter28ActualNativeComparisonOpenTransport.actualNativeRelativeOpenComparison
#print axioms CannasHarness.Chapter28ActualNativeComparisonOpenTransport.actualNativeRelativeOpenComparison_value
#print axioms CannasHarness.Chapter28ActualNativeComparisonOpenTransport.actualNativeRelativeOpenComparison_form
#print axioms CannasHarness.Chapter28ActualInvariantComparisonOrbitGerm.exists_actualLocalMomentOrbitGerm_of_invariantComparison
#print axioms CannasHarness.Chapter28ActualCompactInvariantComparisonWindow.exists_actualCompactInvariantComparisonWindow
#print axioms CannasHarness.Chapter28ActualCompactInvariantComparisonWindow.actualMarkedOpenProduct_preconnected
#print axioms CannasHarness.Chapter28ActualMarkedRelativeEndpoint.actualFullMarkedProductChart
#print axioms CannasHarness.Chapter28ActualMarkedRelativeEndpoint.actualFullMarkedProductChart_source
#print axioms CannasHarness.Chapter28ActualMarkedRelativeEndpoint.actualFullMarkedProductChart_value
#print axioms CannasHarness.Chapter28ActualMarkedRelativeEndpoint.exists_actualMarkedRelativeEndpoint
#print axioms ActualRelativeEndpointRAW.raw_open_comparison_actual_nontrivial_value
#print axioms ActualRelativeEndpointRAW.raw_actual_nested_product_preconnected
