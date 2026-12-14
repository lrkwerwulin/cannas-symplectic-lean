import CannasHarness.Chapter24ActualTeardropFlatConeTopology

set_option autoImplicit false
set_option warningAsError true
noncomputable section

namespace CannasHarness.Chapter24ActualTeardropFlatConeTopology.Raw
open Set
open Chapter24WeightedNegativeLevelSlice Chapter24WeightedRealSliceQuotient
  Chapter24ActualTeardropFlatCone

/-- The literal original open patch has the same topology as its actual flat metric. -/
theorem original_quotient_topology_literal (k : ℕ) (ξ : ℝ) (hk : 2 ≤ k)
    (hp : 0 < wts k 0) (U : Set (realLevelPatch (wts k) 0 ξ)) :
    IsOpen U ↔ ∀ p ∈ U, ∃ r > 0, ∀ q, actualFlatDistance k ξ hp p q < r → q ∈ U :=
  original_open_iff_flatBall k ξ hk hp U

theorem original_level_slice_literal (k : ℕ) (ξ : ℝ) (hk : 2 ≤ k)
    (hp : 0 < wts k 0) (x : PivotSlice (wts k) 0 ξ) :
    (actualSliceDiskHomeomorph k ξ hk hp x).val = x.val.val 1 :=
  actualSliceDiskHomeomorph_value k ξ hk hp x

theorem native_metric_literal (k : ℕ) (ξ : ℝ) (hk : 2 ≤ k)
    (hp : 0 < wts k 0) (x y : realLevelPatch (wts k) 0 ξ) :
    letI := actualFlatMetricSpace k ξ hk hp
    dist x y = actualFlatDistance k ξ hp x y :=
  actualFlatMetricSpace_distance k ξ hk hp x y

#print axioms original_quotient_topology_literal
#print axioms original_level_slice_literal
#print axioms native_metric_literal
end CannasHarness.Chapter24ActualTeardropFlatConeTopology.Raw
