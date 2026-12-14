import CannasHarness.Chapter29LiteralBookAuthorSphereRatios
import CannasHarness.Chapter29LiteralBookRoundSphereNativeAtlas

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 1300000
noncomputable section

open Set Function Topology
open scoped ContDiff Manifold

namespace RawChapter29LiteralBookRoundSphereCharts
open CannasHarness.Chapter29LiteralBookCylinderSphere
open CannasHarness.Chapter29LiteralBookAuthorLevelSphere
open CannasHarness.Chapter29LiteralBookIntervalSphereComparison
open CannasHarness.Chapter29LiteralBookRoundSphereNorthChart
open CannasHarness.Chapter29LiteralBookRoundSphereOppositeCharts
open CannasHarness.Chapter29LiteralBookAuthorSphereRatios
open CannasHarness.Chapter29LiteralBookRoundSphereNativeAtlas

theorem raw_literal_opposite_poles (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    (p ∈ bookNorthSphereChart.source ↔ p ≠ bookSouthSpherePole) ∧
    (p ∈ bookSouthSphereChart.source ↔ p ≠ bookNorthSpherePole) := by
  rw [bookNorthSphereChart_omits_actual_pole,bookSouthSphereChart_omits_actual_pole]
  exact ⟨Iff.rfl,Iff.rfl⟩

theorem raw_literal_sphere_overlap (w : ℂ) :
    (w ∈ (bookNorthSphereChart.symm.trans bookSouthSphereChart).source ↔ w ≠ 0) ∧
    (w ≠ 0 → bookSouthSphereChart (bookNorthSphereChart.symm w) = w⁻¹) := by
  rw [bookSphereNorthToSouth_source]
  exact ⟨Iff.rfl,bookSphereNorthToSouth_inv w⟩

theorem raw_actual_quotient_both_ratio_windows (w : BookAuthorIntervalLevel) :
    (bookAuthorOrbitProjection w ∈ bookAuthorSphereNorthChart.source ↔ w.val 0 ≠ 0) ∧
    (bookAuthorOrbitProjection w ∈ bookAuthorSphereSouthChart.source ↔ w.val 1 ≠ 0) :=
  ⟨bookAuthorSphereNorthChart_source_original w,bookAuthorSphereSouthChart_source_original w⟩

theorem raw_actual_quotient_both_ratios (w : BookAuthorIntervalLevel)
    (h₀ : w.val 0 ≠ 0) (h₁ : w.val 1 ≠ 0) :
    bookAuthorSphereNorthChart (bookAuthorOrbitProjection w) = w.val 1 / w.val 0 ∧
    bookAuthorSphereSouthChart (bookAuthorOrbitProjection w) = w.val 0 / w.val 1 :=
  ⟨bookAuthorSphereNorthChart_ratio w h₀,bookAuthorSphereSouthChart_ratio w h₁⟩

theorem raw_actual_phase_cylinder_ratio (x : BookUnitPhase × BookHeight)
    (ha : -1 < x.2.val) (hb : x.2.val < 1) :
    bookAuthorSphereNorthChart (bookAuthorOrbitProjection (bookAuthorPolarRepresentative x)) =
      ((bookSecondAuthorRadius x.2 / bookFirstAuthorRadius x.2 : ℝ) : ℂ) * x.1.val ∧
    bookAuthorSphereSouthChart (bookAuthorOrbitProjection (bookAuthorPolarRepresentative x)) =
      ((bookFirstAuthorRadius x.2 / bookSecondAuthorRadius x.2 : ℝ) : ℂ) * x.1.val⁻¹ :=
  ⟨bookAuthorNorthChart_phaseRadius x ha,bookAuthorSouthChart_phaseRadius x hb⟩

theorem raw_literal_sphere_real_and_complex :
    letI := bookRoundSphereChartedSpace
    IsManifold 𝓘(ℝ,ℂ) ∞ BookRoundSphere ∧ IsManifold 𝓘(ℂ,ℂ) ∞ BookRoundSphere :=
  ⟨bookRoundSphere_real_isManifold,bookRoundSphere_complex_isManifold⟩

#print axioms raw_literal_opposite_poles
#print axioms raw_literal_sphere_overlap
#print axioms raw_actual_quotient_both_ratio_windows
#print axioms raw_actual_quotient_both_ratios
#print axioms raw_actual_phase_cylinder_ratio
#print axioms raw_literal_sphere_real_and_complex
end RawChapter29LiteralBookRoundSphereCharts
