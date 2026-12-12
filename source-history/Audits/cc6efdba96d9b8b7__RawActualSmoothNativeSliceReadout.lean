import CannasHarness.Chapter28ActualSmoothNativeSliceReadout

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set
open scoped Manifold ContDiff
open CannasHarness.Smooth
open CannasHarness.Chapter28ActualOrbitTensorFromCenter
open CannasHarness.Chapter28ActualSmoothNativeSliceReadout
namespace RawActualSmoothNativeSliceReadout

abbrev S := ℝ×ℝ
theorem actual_eval_is_linear_in_first_real_slot (A:S [⋀^Fin 2]→L[ℝ]ℝ) :
    actualSliceAlternatingBilinReadout A ((1,0)+(0,1)) (2,3)=
      A ![(1,0),(2,3)]+A ![(0,1),(2,3)] := by
  simp only [map_add,LinearMap.add_apply,actualSliceAlternatingBilinReadout_eval]

abbrev X := ℝ×(ℝ×S)
local notation "I" => 𝓘(ℝ,X)
local instance markedCharts : ChartedSpace X X := prodChartedSpace ℝ ℝ (ℝ×S) (ℝ×S)

def actualIdentityChart : PartialDiffeomorph I I X X ∞ :=
  (Diffeomorph.refl I X ∞).toPartialDiffeomorph

theorem actual_identity_chart_slice_readout (A:Form X X 2) :
    actualNativeSliceBilinearReadout actualIdentityChart A (2:ℝ) (3:ℝ) (4,5) (1,0) (0,1)=
      actualChartTensor actualIdentityChart A (2,3,(4,5)) (0,0,(1,0)) (0,0,(0,1)) :=
  actualNativeSliceBilinearReadout_eval actualIdentityChart A (2:ℝ) (3:ℝ) (4,5)
    (mem_univ _) (1,0) (0,1)

end RawActualSmoothNativeSliceReadout

#print axioms CannasHarness.Chapter28ActualSmoothNativeSliceReadout.actualSliceAlternatingBilinReadout_eval
#print axioms CannasHarness.Chapter28ActualSmoothNativeSliceReadout.actualNativeSliceBilinearReadout_eval
#print axioms CannasHarness.Chapter28ActualSmoothNativeSliceReadout.actualNativeSliceBilinearReadout_continuousAt
#print axioms CannasHarness.Chapter28ActualSmoothNativeSliceReadout.actualNativeSmoothCenterSliceTensor_from_moment
#print axioms RawActualSmoothNativeSliceReadout.actual_eval_is_linear_in_first_real_slot
#print axioms RawActualSmoothNativeSliceReadout.actual_identity_chart_slice_readout

