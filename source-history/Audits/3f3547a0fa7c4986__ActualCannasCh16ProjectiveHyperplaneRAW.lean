import CannasHarness.Chapter16ActualProjectiveCoordinateHyperplaneFS

/-! Literal checks of the actual homogeneous-zero-locus example and
the normalized Fubini–Study tensor on the identical quotient carrier. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Topology
open scoped ContDiff Manifold
open CannasHarness.Ch16ProjectiveHyperplane CannasHarness.Ch16HW12Log
open CannasHarness.Chapter24ActualOrdinaryProjectivePivots
open CannasHarness.Chapter24ActualOrdinaryProjectiveAtlas

local instance (d : ℕ) :
    ChartedSpace (OrdinaryProjectiveModel d) (ActualOrdinaryProjective d) :=
  actualOrdinaryProjectiveChartedSpace d

theorem raw_analytic_closed_embedding_with_actual_leading_zero (d : ℕ) :
    IsClosedEmbedding (actualProjectiveCoordinateHyperplane d) ∧
    ContMDiff (𝓘(ℂ,OrdinaryProjectiveModel d)) (𝓘(ℂ,OrdinaryProjectiveModel (d+1))) ω
      (actualProjectiveCoordinateHyperplane d) ∧
    range (actualProjectiveCoordinateHyperplane d) =
      (ordinaryStdChart (0 : Fin (d+1+1))).sourceᶜ :=
  ⟨actualProjectiveCoordinateHyperplane_isClosedEmbedding d,
    actualProjectiveCoordinateHyperplane_analytic d,
    actualProjectiveCoordinateHyperplane_range d⟩

theorem raw_true_local_slice {d : ℕ} (i : Fin (d+1)) :
    ordinaryStdChart i.succ '' (range (actualProjectiveCoordinateHyperplane d) ∩
      (ordinaryStdChart i.succ).source) = {z : OrdinaryProjectiveModel (d+1) | z 0 = 0} :=
  actualProjectiveCoordinateHyperplane_ambient_chart_range i

theorem raw_same_normalized_native_kahler_tensor {d : ℕ}
    (q : ActualOrdinaryProjective (d+1))
    (u v : TangentSpace (𝓘(ℝ,OrdinaryProjectiveModel (d+1))) q) :
    let f := actualProjectiveCoordinateHyperplane (d+1)
    let D := mfderiv (𝓘(ℝ,OrdinaryProjectiveModel (d+1)))
      (𝓘(ℝ,OrdinaryProjectiveModel (d+1+1))) f q
    (hw12ActualNativeProjectiveFSTensor (d+1)).omega (f q) (D u) (D v) =
      (hw12ActualNativeProjectiveFSTensor d).omega q u v :=
  actualProjectiveCoordinateHyperplane_normalizedFS q u v

#print axioms raw_analytic_closed_embedding_with_actual_leading_zero
#print axioms raw_true_local_slice
#print axioms raw_same_normalized_native_kahler_tensor
