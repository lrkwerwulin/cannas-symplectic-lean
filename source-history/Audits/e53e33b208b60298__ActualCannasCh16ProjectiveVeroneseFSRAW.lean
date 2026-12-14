import CannasHarness.Chapter16ActualProjectiveVeroneseNativeFS

/-! The signed factor is two between the actual existing Fubini–Study
tensors, not a respecified source or target form. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Function
open scoped Manifold ContDiff
open CannasHarness.Ch16ProjectiveVeronese CannasHarness.Ch16HW12Log
open CannasHarness.Chapter24ActualOrdinaryProjectivePivots
open CannasHarness.Chapter24ActualOrdinaryProjectiveAtlas

local instance (d : ℕ) :
    ChartedSpace (OrdinaryProjectiveModel d) (ActualOrdinaryProjective d) :=
  actualOrdinaryProjectiveChartedSpace d

theorem raw_true_veronese_normalized_Fubini_Study_factor_two
    (q : ActualOrdinaryProjective 1) (u v : TangentSpace (𝓘(ℝ,OrdinaryProjectiveModel 1)) q) :
    let D := mfderiv (𝓘(ℝ,OrdinaryProjectiveModel 1))
      (𝓘(ℝ,OrdinaryProjectiveModel 2)) actualProjectiveVeronese q
    (hw12ActualNativeProjectiveFSTensor 1).omega (actualProjectiveVeronese q) (D u) (D v) =
      2 * (hw12ActualNativeProjectiveFSTensor 0).omega q u v :=
  actualProjectiveVeronese_nativeFS q u v

theorem raw_true_veronese_native_immersion (q : ActualOrdinaryProjective 1) :
    Injective (mfderiv (𝓘(ℝ,OrdinaryProjectiveModel 1)) (𝓘(ℝ,OrdinaryProjectiveModel 2))
      actualProjectiveVeronese q) :=
  actualProjectiveVeronese_mfderiv_injective q

#print axioms raw_true_veronese_normalized_Fubini_Study_factor_two
#print axioms raw_true_veronese_native_immersion
