import CannasHarness.Chapter16ActualGlobalPointwiseProjectiveFS

set_option autoImplicit false
set_option warningAsError true
noncomputable section

open scoped Manifold ContDiff
open CannasHarness.Ch16HW12Log
open CannasHarness.Chapter24ActualOrdinaryProjectivePivots
open CannasHarness.Chapter24ActualOrdinaryProjectiveAtlas

theorem actualCannasCh16Raw_every_true_affine_Fubini_Study_overlap (n : ℕ)
    (i j : Fin (n+1+1)) (z : HW12ChartCoord n)
    (hz : z ∈ (hw12ActualProjectiveTransition i j).source) :
    (hw12ActualAmbientFS (hw12ActualProjectiveTransition i j z)).compContinuousLinearMap
      (fderiv ℝ (hw12ActualProjectiveTransition i j : HW12ChartCoord n → HW12ChartCoord n) z) =
    hw12ActualAmbientFS z :=
  hw12ActualProjective_all_overlap_FS i j z hz

theorem actualCannasCh16Raw_pivot_independent_actual_native_Fubini_Study (n : ℕ)
    (q : ActualOrdinaryProjective (n+1)) (i j : Fin (n+1+1))
    (hi : q ∈ (ordinaryStdChart i).source) (hj : q ∈ (ordinaryStdChart j).source) :
    hw12ActualProjectiveGlobalPointwiseFS n q = hw12ProjectiveFSPivotPairing i q ∧
    hw12ActualProjectiveGlobalPointwiseFS n q = hw12ProjectiveFSPivotPairing j q :=
  ⟨hw12ActualProjectiveGlobalPointwiseFS_eq_in_pivot i q hi,
    hw12ActualProjectiveGlobalPointwiseFS_eq_in_pivot j q hj⟩

#print axioms actualCannasCh16Raw_every_true_affine_Fubini_Study_overlap
#print axioms actualCannasCh16Raw_pivot_independent_actual_native_Fubini_Study
