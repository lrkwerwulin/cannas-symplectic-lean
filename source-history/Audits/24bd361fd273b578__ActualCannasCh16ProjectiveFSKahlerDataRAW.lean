import CannasHarness.Chapter16ActualNativeProjectiveFSGramHermitian

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section

open scoped Manifold ContDiff
open CannasHarness.Ch16HW12Log
open CannasHarness.Ch17ActualKahlerProduct
open CannasHarness.Chapter24ActualOrdinaryProjectivePivots
open CannasHarness.Chapter24ActualOrdinaryProjectiveAtlas

local instance (n : ℕ) : ChartedSpace (HW12ChartCoord n) (ActualOrdinaryProjective (n+1)) :=
  actualOrdinaryProjectiveChartedSpace (n+1)

theorem actualCannasCh16Raw_same_Kahler_omega_and_gram (n : ℕ) (q : ActualOrdinaryProjective (n+1))
    (u v : TangentSpace (𝓘(ℝ,HW12ChartCoord n)) q) :
    (hw12ActualNativeProjectiveFSTensor n).omega q u v =
      hw12ActualProjectiveGlobalPointwiseFS n q ![u,v] ∧
    (hw12ActualNativeProjectiveFSTensor n).gram q u v =
      hw12ActualProjectiveGlobalPointwiseFS n q ![u,tangentJ q v] :=
  ⟨hw12ActualNativeProjectiveFSTensor_omega_eval q u v, hw12ActualProjectiveFS_gram_eval q u v⟩

theorem actualCannasCh16Raw_same_Kahler_gram_positive_smooth (n : ℕ)
    (q : ActualOrdinaryProjective (n+1)) (u : TangentSpace (𝓘(ℝ,HW12ChartCoord n)) q) (hu : u ≠ 0) :
    0 < (hw12ActualNativeProjectiveFSTensor n).gram q u u ∧
      NativeChartSmooth (hw12ActualNativeProjectiveFSTensor n).gram :=
  ⟨(hw12ActualNativeProjectiveFSTensor n).gram_positive q u hu,
    hw12ActualProjectiveFS_gram_smooth n⟩

#print axioms actualCannasCh16Raw_same_Kahler_omega_and_gram
#print axioms actualCannasCh16Raw_same_Kahler_gram_positive_smooth
