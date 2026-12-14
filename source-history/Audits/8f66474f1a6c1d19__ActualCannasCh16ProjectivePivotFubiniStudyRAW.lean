import CannasHarness.Chapter16ActualHW12ProjectiveTangentFS

set_option autoImplicit false
set_option warningAsError true
noncomputable section

open scoped Manifold ContDiff
open CannasHarness.Ch16HW12Log
open CannasHarness.Chapter24ActualOrdinaryProjectivePivots
open CannasHarness.Chapter24ActualOrdinaryProjectiveAtlas

theorem actualCannasCh16Raw_projective_overlap_source_and_FS (n : ℕ) (z : HW12ChartCoord n)
    (hz : z 0 ≠ 0) :
    z ∈ (hw12ProjectiveZeroToOne n).source ∧
      (hw12ActualAmbientFS (hw12ProjectiveZeroToOne n z)).compContinuousLinearMap
        (fderiv ℝ (hw12ProjectiveZeroToOne n : HW12ChartCoord n → HW12ChartCoord n) z) =
        hw12ActualAmbientFS z := by
  have h : z ∈ (hw12ProjectiveZeroToOne n).source := by
    rw [hw12ProjectiveZeroToOne_source]
    exact hz
  exact ⟨h,hw12ProjectiveZeroToOne_normalized_FS z h⟩

theorem actualCannasCh16Raw_projective_same_native_pairing (n : ℕ)
    (q : ActualOrdinaryProjective (n+1))
    (h₀ : q ∈ (ordinaryStdChart (0 : Fin (n+1+1))).source)
    (h₁ : q ∈ (ordinaryStdChart ((0 : Fin (n+1)).succ)).source) :
    hw12ProjectiveFSPivotPairing ((0 : Fin (n+1)).succ) q =
      hw12ProjectiveFSPivotPairing (0 : Fin (n+1+1)) q :=
  hw12ProjectivePivotFS_pairings_agree_on_actual_overlap q h₀ h₁

#print axioms actualCannasCh16Raw_projective_overlap_source_and_FS
#print axioms actualCannasCh16Raw_projective_same_native_pairing
