import CannasHarness.Chapter24ActualWeightedPivotTransitions

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 240000

noncomputable section
open scoped ContDiff
namespace CannasHarness.RawChapter24ActualWeightedPivotTransitions

open Chapter24WeightedActualProjectivization Chapter24WeightedFiniteCoordinateChart
  Chapter24ActualWeightedPivotTransitions

/-- No chosen abstract orbit model: this is the actual weighted C×
quotient point and the formula at a genuinely different affine pivot. -/
theorem raw_actual_weighted_distinct_pivot_contDiff_and_orbit
    {n : ℕ} (w : Fin n → ℕ) (i j : Fin n) (hji : j ≠ i)
    (hi : 0 < w i) (hj : 0 < w j) (v : Transverse i)
    (hv : v ⟨j,hji⟩ ≠ 0) :
    let a := v ⟨j,hji⟩
    let T : Transverse i → Transverse j := fun u t =>
      (centeredRoot (w j) a ((sliceVector i u).val j))⁻¹ ^ w t.val *
        (sliceVector i u).val t.val
    ContDiffAt ℂ ∞ T v ∧
      (weightedCoordinateChart w j hj (residualMk w j (T v))).val =
        complexQuotientMk w (sliceVector i v) := by
  have h : (sliceVector i v).val j ≠ 0 := by
    rwa [sliceVector_transverse i v j hji]
  constructor
  · have hc := actualWeightedCrossPivot_contDiffAt w i j hj v h
    rw [sliceVector_transverse i v j hji] at hc
    change ContDiffAt ℂ ∞ (actualWeightedCrossPivot w i j (v ⟨j,hji⟩)) v
    exact hc
  · exact (actualWeightedCrossPivot_quotient_eq w i j hi hj hv v h).trans
      (congrArg Subtype.val (weightedCoordinateChart_on_representative w i hi v))

#print axioms raw_actual_weighted_distinct_pivot_contDiff_and_orbit

end CannasHarness.RawChapter24ActualWeightedPivotTransitions
