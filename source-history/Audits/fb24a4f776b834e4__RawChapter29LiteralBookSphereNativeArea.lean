import CannasHarness.Chapter29LiteralBookSphereRoundAreaComparison

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 1550000
noncomputable section

open Set Complex
open scoped ContDiff Manifold
namespace RawChapter29LiteralBookSphereNativeArea
open CannasHarness.Chapter29LiteralBookCylinderSphere
open CannasHarness.Chapter29LiteralBookAuthorLevelSphere
open CannasHarness.Chapter29LiteralBookIntervalSphereComparison
open CannasHarness.Chapter29LiteralBookRoundSphereNorthChart
open CannasHarness.Chapter29LiteralBookRoundSphereOppositeCharts
open CannasHarness.Chapter29LiteralBookRoundSphereNativeAtlas
open CannasHarness.Chapter29LiteralBookAuthorSphereFullArea
open CannasHarness.Chapter29LiteralBookSphereOutwardArea
open CannasHarness.Chapter29LiteralBookRoundSphereAreaTransitions
open CannasHarness.Chapter29LiteralBookRoundSphereNativeArea
open CannasHarness.Chapter29LiteralBookSphereRoundAreaComparison

local instance : ChartedSpace ℂ BookRoundSphere := bookRoundSphereChartedSpace

theorem raw_actual_reciprocal_signed_overlap (z : ℂ) (hz : z ≠ 0) :
    bookSouthSphereChart (bookNorthSphereChart.symm z) = z⁻¹ ∧
    (bookSphereLocalAlternating (bookSouthSphereChart (bookNorthSphereChart.symm z))).compContinuousLinearMap
      (fderiv ℝ (bookNorthSphereChart.symm.trans bookSouthSphereChart) z) =
      bookSphereLocalAlternating z := by
  refine ⟨bookSphereNorthToSouth_inv z hz,?_⟩
  apply bookSphereAreaTransition_actual_tensor false true
  exact (bookSphereAreaTransition_mem_iff false true z).mpr ((bookNorthSphereInverse_mem_south z).mpr hz)

theorem raw_actual_native_area_both_charts (z u v : ℂ) :
    bookSphereNativeAreaPullback bookSphereNativeAuthorArea false z ![u,v] =
      2 / (Real.pi * (1 + Complex.normSq z)^2) * (u.re * v.im - u.im * v.re) ∧
    bookSphereNativeAreaPullback bookSphereNativeAuthorArea true z ![u,v] =
      2 / (Real.pi * (1 + Complex.normSq z)^2) * (u.re * v.im - u.im * v.re) := by
  rw [bookSphereNativeAuthorArea_actual_chart,bookSphereNativeAuthorArea_actual_chart]
  simp [bookSphereLocalAlternating_apply,bookAuthorPlaneArea_dxdy,
    bookAuthorSphereSignedCoefficient,bookRoundSphereDenominator]

theorem raw_actual_native_area_is_smooth_and_nondegenerate :
    (∀ e : OpenPartialHomeomorph BookRoundSphere ℂ, e ∈ atlas ℂ BookRoundSphere →
      ContDiff ℝ ∞ (fun z : ℂ => ((bookSphereNativeAuthorArea (e.symm z)).compContinuousLinearMap
        (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) e.symm z) : ℂ [⋀^Fin 2]→L[ℝ] ℝ))) ∧
    (∀ (p : BookRoundSphere) (u : TangentSpace 𝓘(ℝ,ℂ) p),
      (∀ v : TangentSpace 𝓘(ℝ,ℂ) p, bookSphereNativeAuthorArea p ![u,v] = 0) → u = 0) :=
  ⟨bookSphereNativeAuthorArea_smooth_atlas,bookSphereNativeAuthorArea_nondegenerate⟩

theorem raw_actual_period_one_outward_comparison
    (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (u v : TangentSpace 𝓘(ℝ,ℂ) p) :
    (2*Real.pi) * bookSphereNativeAuthorArea p ![u,v] =
      bookOutwardCartesianArea (bookSphereCartesian p)
        (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,BookCartesian3) bookSphereCartesian p u)
        (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,BookCartesian3) bookSphereCartesian p v) :=
  bookSphereNativeAuthorArea_matches_round_outward p u v

theorem raw_exact_author_level_to_actual_sphere (i : Bool) (z u v : ℂ) :
    bookAuthorDiagonalSphereHomeomorph (bookAuthorOrbitProjection (bookOriginalSphereLevelSection i z)) =
      (bookSphereTwoCharts i).symm z ∧
    bookSphereNativeAreaPullback bookSphereNativeAuthorArea i z ![u,v] =
      bookAuthorAmbientArea (fderiv ℝ (fun x : ℂ => (bookOriginalSphereLevelSection i x).val) z u)
        (fderiv ℝ (fun x : ℂ => (bookOriginalSphereLevelSection i x).val) z v) :=
  ⟨bookOriginalSphereLevelSection_projects_to_inverse i z,
    bookSphereNativeAuthorArea_matches_original_section i z u v⟩

theorem raw_physical_pole_basis_positive (i : Bool) :
    bookOutwardCartesianArea (bookSphereChartCartesian i 0)
      (fderiv ℝ (bookSphereChartCartesian i) 0 1) (fderiv ℝ (bookSphereChartCartesian i) 0 Complex.I) = 4 := by
  rw [bookSphereChart_actual_outward_area,← mul_assoc,← bookSphereInvScale_sq_matches_author]
  norm_num [bookSphereInvScale,bookRoundSphereDenominator,bookAuthorPlaneArea_dxdy]

#print axioms raw_actual_reciprocal_signed_overlap
#print axioms raw_actual_native_area_both_charts
#print axioms raw_actual_native_area_is_smooth_and_nondegenerate
#print axioms raw_actual_period_one_outward_comparison
#print axioms raw_exact_author_level_to_actual_sphere
#print axioms raw_physical_pole_basis_positive
end RawChapter29LiteralBookSphereNativeArea
