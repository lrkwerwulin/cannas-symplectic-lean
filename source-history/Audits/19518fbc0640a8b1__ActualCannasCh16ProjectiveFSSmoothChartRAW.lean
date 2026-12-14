import CannasHarness.Chapter16ActualProjectiveFSSmoothChart

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section

open scoped Manifold ContDiff
open CannasHarness.Ch16HW12Log
open CannasHarness.Chapter24ActualOrdinaryProjectivePivots
open CannasHarness.Chapter24ActualOrdinaryProjectiveAtlas

local instance (n : ℕ) : ChartedSpace (HW12ChartCoord n) (ActualOrdinaryProjective (n+1)) :=
  actualOrdinaryProjectiveChartedSpace (n+1)

theorem actualCannasCh16Raw_literal_projective_FS_inverse_readout (n : ℕ)
    (i : Fin (n+1+1)) (z : HW12ChartCoord n) :
    ((hw12ActualProjectiveGlobalPointwiseFS n) ((ordinaryStdChart i).symm z)).compContinuousLinearMap
        (mfderiv (𝓘(ℝ,HW12ChartCoord n)) (𝓘(ℝ,HW12ChartCoord n))
          ((ordinaryStdChart i).symm : HW12ChartCoord n → ActualOrdinaryProjective (n+1)) z) =
      hw12ActualAmbientFS z :=
  hw12ActualProjective_global_FS_inverse_pivot_readout i z

theorem actualCannasCh16Raw_literal_projective_FS_smooth_on_whole_pivot (n : ℕ)
    (i : Fin (n+1+1)) :
    ContDiff ℝ ∞ (fun z : HW12ChartCoord n =>
      (((hw12ActualProjectiveGlobalPointwiseFS n) ((ordinaryStdChart i).symm z)).compContinuousLinearMap
        (mfderiv (𝓘(ℝ,HW12ChartCoord n)) (𝓘(ℝ,HW12ChartCoord n))
          ((ordinaryStdChart i).symm : HW12ChartCoord n → ActualOrdinaryProjective (n+1)) z) :
        HW12ChartCoord n [⋀^Fin 2]→L[ℝ] ℝ)) :=
  hw12ActualProjective_global_FS_smooth_inverse_pivot i

#print axioms actualCannasCh16Raw_literal_projective_FS_inverse_readout
#print axioms actualCannasCh16Raw_literal_projective_FS_smooth_on_whole_pivot
