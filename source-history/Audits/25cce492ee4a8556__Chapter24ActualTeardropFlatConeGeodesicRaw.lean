import CannasHarness.Chapter24ActualTeardropFlatConeGeodesic

set_option autoImplicit false
set_option warningAsError true
noncomputable section

namespace CannasHarness.Chapter24ActualTeardropFlatConeGeodesic.Raw
open Set
open Chapter24WeightedNegativeLevelSlice Chapter24WeightedRealSliceQuotient
  Chapter24ActualTeardropFlatCone

/-- Every pair in the literal original quotient patch is joined by a projected
straight segment with their exact flat endpoint distance as constant speed. -/
theorem literal_original_projected_minimizer (k : ℕ) (ξ : ℝ) (hk : 2 ≤ k)
    (hp : 0 < wts k 0) (p q : realLevelPatch (wts k) 0 ξ) :
    ∃ (x y : PivotSlice (wts k) 0 ξ) (v : Icc (0 : ℝ) 1 → PivotSlice (wts k) 0 ξ),
      slicePointInPatch (wts k) 0 ξ x = p ∧ slicePointInPatch (wts k) 0 ξ y = q ∧
      dist (x.val.val 1) (y.val.val 1) = actualFlatDistance k ξ hp p q ∧
      v timeZero = x ∧ v timeOne = y ∧
      (∀ t : Icc (0 : ℝ) 1, (v t).val.val 1 = chord (x.val.val 1) (y.val.val 1) t.val) ∧
      ∀ s t : Icc (0 : ℝ) 1, actualFlatDistance k ξ hp
        (slicePointInPatch (wts k) 0 ξ (v s)) (slicePointInPatch (wts k) 0 ξ (v t)) =
          |s.val-t.val| * actualFlatDistance k ξ hp p q :=
  original_projected_chord_geodesic_data k ξ hk hp p q

theorem literal_actual_native_isometric_interval (k : ℕ) (ξ : ℝ) (hk : 2 ≤ k)
    (hp : 0 < wts k 0) (p q : realLevelPatch (wts k) 0 ξ) :
    letI := Chapter24ActualTeardropFlatConeTopology.actualFlatMetricSpace k ξ hk hp
    ∃ γ : Icc (0 : ℝ) (actualFlatDistance k ξ hp p q) → realLevelPatch (wts k) 0 ξ,
      Isometry γ ∧ (∀ t, t.val = 0 → γ t = p) ∧
        (∀ t, t.val = actualFlatDistance k ξ hp p q → γ t = q) :=
  original_geodesic_isometric_interval k ξ hk hp p q

#print axioms literal_original_projected_minimizer
#print axioms literal_actual_native_isometric_interval
end CannasHarness.Chapter24ActualTeardropFlatConeGeodesic.Raw
