import CannasHarness.Chapter16ActualProjectiveUnitaryNativeFS

/-! Literal statements linking the actual unitary, projectivization and
both exact normalized Fubini–Study tensors over the real native tangents. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Manifold ContDiff
open CannasHarness.Ch16ProjectiveLinearHyperplane CannasHarness.Ch16HW12Log
open CannasHarness.Chapter24ActualOrdinaryProjectivePivots
open CannasHarness.Chapter24ActualOrdinaryProjectiveAtlas

local instance (d : ℕ) :
    ChartedSpace (OrdinaryProjectiveModel d) (ActualOrdinaryProjective d) :=
  actualOrdinaryProjectiveChartedSpace d

theorem raw_actual_projectivized_unitary_preserves_normalized_Fubini_Study {d : ℕ}
    (U : (Fin (d+1+1) → ℂ) ≃L[ℂ] (Fin (d+1+1) → ℂ))
    (hU : PreservesHomogeneousHermitian U)
    (q : ActualOrdinaryProjective (d+1)) (u v : TangentSpace (𝓘(ℝ,OrdinaryProjectiveModel (d+1))) q) :
    let f := actualProjectiveLinearMap U
    let D := mfderiv (𝓘(ℝ,OrdinaryProjectiveModel (d+1)))
      (𝓘(ℝ,OrdinaryProjectiveModel (d+1))) f q
    (hw12ActualNativeProjectiveFSTensor d).omega (f q) (D u) (D v) =
      (hw12ActualNativeProjectiveFSTensor d).omega q u v :=
  actualProjectiveUnitary_normalizedFS U hU q u v

theorem raw_actual_arbitrary_linear_hyperplane_pulls_back_both_normalized_tensors
    {d : ℕ} (c : Fin (d+1+1+1) → ℂ) (hc : c ≠ 0)
    (q : ActualOrdinaryProjective (d+1)) (u v : TangentSpace (𝓘(ℝ,OrdinaryProjectiveModel (d+1))) q) :
    let f := actualProjectiveLinearHyperplaneInclusion c hc
    let D := mfderiv (𝓘(ℝ,OrdinaryProjectiveModel (d+1)))
      (𝓘(ℝ,OrdinaryProjectiveModel (d+1+1))) f q
    (hw12ActualNativeProjectiveFSTensor (d+1)).omega (f q) (D u) (D v) =
      (hw12ActualNativeProjectiveFSTensor d).omega q u v :=
  actualProjectiveLinearHyperplane_normalizedFS c hc q u v

#print axioms raw_actual_projectivized_unitary_preserves_normalized_Fubini_Study
#print axioms raw_actual_arbitrary_linear_hyperplane_pulls_back_both_normalized_tensors
