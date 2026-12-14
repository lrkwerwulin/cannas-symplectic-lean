import CannasHarness.Chapter24ActualWeightedCrossPivotStabilizerGerm

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 280000

noncomputable section
open Set Function Topology
open scoped ContDiff

namespace CannasHarness.RawChapter24ActualWeightedCrossPivotStabilizer

open Chapter24WeightedFiniteCoordinateChart Chapter24ActualWeightedPivotTransitions
  Chapter24ActualWeightedResidualBall Chapter24ActualWeightedCrossPivotStabilizer
  Chapter24ActualWeightedCrossPivotStabilizerGerm

/-- The same centered root formula intertwines the literal units of the
two actual center groups in a true invariant open neighborhood. -/
theorem raw_actual_weighted_cross_pivot_center_germ
    {n : ℕ} (w : Fin n → ℕ) (i j : Fin n) (hji : j ≠ i) (hi : 0 < w i) (hj : 0 < w j)
    (v : Transverse i) (hv : (sliceVector i v).val j ≠ 0) (r s : ℝ) (hr : 0 < r) (hs : 0 < s) :
    let F : Transverse i → Transverse j := fun x t =>
      (centeredRoot (w j) ((sliceVector i v).val j) ((sliceVector i x).val j))⁻¹ ^ w t.val *
        (sliceVector i x).val t.val
    ∃ e : actualWeightedAffineStabilizer w i v ≃* actualWeightedAffineStabilizer w j (F v),
      (∀ g, (e g).val.val = g.val.val) ∧
      ∃ U : Set (Transverse i), IsOpen U ∧ v ∈ U ∧
        U ⊆ Metric.ball v r ∧ U ⊆ {x | (sliceVector i x).val j ≠ 0} ∧
        MapsTo F U (Metric.ball (F v) s) ∧ ContDiffOn ℂ 1 F U ∧
        (∀ g : actualWeightedAffineStabilizer w i v, MapsTo (residualScale w i g.val) U U) ∧
        (∀ g : actualWeightedAffineStabilizer w i v, ∀ x ∈ U,
          F (residualScale w i g.val x) = residualScale w j (e g).val (F x)) ∧
        (∀ x ∈ U, (weightedCoordinateChart w j hj (residualMk w j (F x))).val =
          (weightedCoordinateChart w i hi (residualMk w i x)).val) :=
  ⟨actualWeightedCrossPivotStabilizerEquiv w i j hj v hv,
    actualWeightedCrossPivotStabilizerEquiv_val w i j hj v hv,
    actualWeightedCrossPivot_stabilizer_openGerm w i j hji hi hj v hv r s hr hs⟩

#print axioms raw_actual_weighted_cross_pivot_center_germ

end CannasHarness.RawChapter24ActualWeightedCrossPivotStabilizer
