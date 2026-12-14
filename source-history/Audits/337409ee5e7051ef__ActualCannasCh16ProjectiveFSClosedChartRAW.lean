import CannasHarness.Chapter16ActualProjectiveFSClosedChart

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section

open ContinuousAlternatingMap
open scoped Manifold ContDiff
open CannasHarness.Ch16HW12Log
open CannasHarness.Chapter24ActualOrdinaryProjectivePivots
open CannasHarness.Chapter24ActualOrdinaryProjectiveAtlas

local instance (n : ℕ) : ChartedSpace (HW12ChartCoord n) (ActualOrdinaryProjective (n+1)) :=
  actualOrdinaryProjectiveChartedSpace (n+1)

theorem actualCannasCh16Raw_literal_affine_FS_exterior_zero (n : ℕ) (z : HW12ChartCoord n) :
    alternatizeUncurryFin (fderiv ℝ (hw12ActualAmbientFS (n := n)) z) = 0 :=
  hw12ActualAmbientFS_chart_d_zero z

theorem actualCannasCh16Raw_literal_projective_inverse_readout_exterior_zero (n : ℕ)
    (i : Fin (n+1+1)) (z : HW12ChartCoord n) :
    alternatizeUncurryFin (fderiv ℝ (fun w : HW12ChartCoord n =>
        (((hw12ActualProjectiveGlobalPointwiseFS n) ((ordinaryStdChart i).symm w)).compContinuousLinearMap
          (mfderiv (𝓘(ℝ,HW12ChartCoord n)) (𝓘(ℝ,HW12ChartCoord n))
            ((ordinaryStdChart i).symm : HW12ChartCoord n → ActualOrdinaryProjective (n+1)) w) :
          HW12ChartCoord n [⋀^Fin 2]→L[ℝ] ℝ)) z) = 0 :=
  hw12ActualProjective_global_FS_inverse_pivot_d_zero i z

#print axioms actualCannasCh16Raw_literal_affine_FS_exterior_zero
#print axioms actualCannasCh16Raw_literal_projective_inverse_readout_exterior_zero
