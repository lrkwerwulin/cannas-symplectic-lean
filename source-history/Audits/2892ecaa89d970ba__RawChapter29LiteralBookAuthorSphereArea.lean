import CannasHarness.Chapter29LiteralBookAuthorSphereSectionArea

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 1400000
noncomputable section

open Complex Set
namespace RawChapter29LiteralBookAuthorSphereArea
open CannasHarness.Chapter29LiteralBookAuthorLevelSphere
open CannasHarness.Chapter29LiteralBookIntervalSphereComparison
open CannasHarness.Chapter29LiteralBookRoundSphereNorthChart
open CannasHarness.Chapter29LiteralBookRoundSphereOppositeCharts
open CannasHarness.Chapter29LiteralBookAuthorSphereRatios
open CannasHarness.Chapter29LiteralBookPositiveRealSphereSections
open CannasHarness.Chapter29LiteralBookAuthorSphereRatioJets
open CannasHarness.Chapter29LiteralBookAuthorSphereFullArea
open CannasHarness.Chapter29LiteralBookAuthorSphereSectionArea

theorem raw_original_representatives (z : ℂ) :
    bookAuthorDiagonalSphereHomeomorph (bookAuthorOrbitProjection (bookNorthAuthorSection z)) =
      bookNorthSphereChart.symm z ∧
    bookAuthorDiagonalSphereHomeomorph (bookAuthorOrbitProjection (bookSouthAuthorSection z)) =
      bookSouthSphereChart.symm z :=
  ⟨bookNorthAuthorSection_actual_sphere_inverse z,bookSouthAuthorSection_actual_sphere_inverse z⟩

theorem raw_actual_author_regular_zero (w : BookAuthorIntervalLevel) :
    (fderiv ℝ (fun x : Fin 2 → ℂ => bookAuthorAmbientMoment x 0 + bookAuthorAmbientMoment x 1)
      w.val) w.val = -4 ∧
    Function.Surjective
      (fderiv ℝ (fun x : Fin 2 → ℂ => bookAuthorAmbientMoment x 0 + bookAuthorAmbientMoment x 1) w.val) :=
  ⟨bookAuthorDiagonalMoment_radial w,bookAuthorDiagonalMoment_surj_on_level w⟩

theorem raw_north_true_signed_kernel_pullback (w : BookAuthorIntervalLevel)
    (hw : bookAuthorOrbitProjection w ∈ bookAuthorSphereNorthChart.source) (u v : Fin 2 → ℂ)
    (hu : (fderiv ℝ bookAuthorDiagonalMoment w.val) u = 0)
    (hv : (fderiv ℝ bookAuthorDiagonalMoment w.val) v = 0) :
    ((u 0).re * (v 0).im - (u 0).im * (v 0).re) +
      ((u 1).re * (v 1).im - (u 1).im * (v 1).re) =
      (2 / (Real.pi * (1 + Complex.normSq
        (bookAuthorSphereNorthChart (bookAuthorOrbitProjection w)))^2)) *
        bookAuthorPlaneArea
          (fderiv ℝ (fun x : Fin 2 → ℂ => x 1 / x 0) w.val u)
          (fderiv ℝ (fun x : Fin 2 → ℂ => x 1 / x 0) w.val v) := by
  have hh := bookAuthorNorth_full_kernel_pullback w
    ((bookAuthorSphereNorthChart_source_original w).mp hw) u v hu hv
  rw [bookAuthorAmbientArea_standard] at hh
  exact hh

theorem raw_south_true_signed_kernel_pullback (w : BookAuthorIntervalLevel)
    (hw : bookAuthorOrbitProjection w ∈ bookAuthorSphereSouthChart.source) (u v : Fin 2 → ℂ)
    (hu : (fderiv ℝ bookAuthorDiagonalMoment w.val) u = 0)
    (hv : (fderiv ℝ bookAuthorDiagonalMoment w.val) v = 0) :
    ((u 0).re * (v 0).im - (u 0).im * (v 0).re) +
      ((u 1).re * (v 1).im - (u 1).im * (v 1).re) =
      (2 / (Real.pi * (1 + Complex.normSq
        (bookAuthorSphereSouthChart (bookAuthorOrbitProjection w)))^2)) *
        bookAuthorPlaneArea
          (fderiv ℝ (fun x : Fin 2 → ℂ => x 0 / x 1) w.val u)
          (fderiv ℝ (fun x : Fin 2 → ℂ => x 0 / x 1) w.val v) := by
  have hh := bookAuthorSouth_full_kernel_pullback w
    ((bookAuthorSphereSouthChart_source_original w).mp hw) u v hu hv
  rw [bookAuthorAmbientArea_standard] at hh
  exact hh

theorem raw_actual_positive_sections_signed (z u v : ℂ) :
    bookAuthorAmbientArea (fderiv ℝ bookNorthAuthorAmbientSection z u)
        (fderiv ℝ bookNorthAuthorAmbientSection z v) =
      2 / (Real.pi * (1 + Complex.normSq z)^2) * (u.re*v.im-u.im*v.re) ∧
    bookAuthorAmbientArea (fderiv ℝ bookSouthAuthorAmbientSection z u)
        (fderiv ℝ bookSouthAuthorAmbientSection z v) =
      2 / (Real.pi * (1 + Complex.normSq z)^2) * (u.re*v.im-u.im*v.re) := by
  constructor
  · simpa only [bookAuthorSphereSignedCoefficient,bookRoundSphereDenominator,bookAuthorPlaneArea_dxdy]
      using bookNorthAuthorSection_actual_area z u v
  · simpa only [bookAuthorSphereSignedCoefficient,bookRoundSphereDenominator,bookAuthorPlaneArea_dxdy]
      using bookSouthAuthorSection_actual_area z u v

theorem raw_actual_both_poles_positive :
    bookAuthorAmbientArea (fderiv ℝ bookNorthAuthorAmbientSection 0 1)
        (fderiv ℝ bookNorthAuthorAmbientSection 0 Complex.I) = 2 / Real.pi ∧
    bookAuthorAmbientArea (fderiv ℝ bookSouthAuthorAmbientSection 0 1)
        (fderiv ℝ bookSouthAuthorAmbientSection 0 Complex.I) = 2 / Real.pi := by
  simpa [Complex.normSq_zero] using raw_actual_positive_sections_signed 0 1 Complex.I

#print axioms raw_original_representatives
#print axioms raw_actual_author_regular_zero
#print axioms raw_north_true_signed_kernel_pullback
#print axioms raw_south_true_signed_kernel_pullback
#print axioms raw_actual_positive_sections_signed
#print axioms raw_actual_both_poles_positive
end RawChapter29LiteralBookAuthorSphereArea
