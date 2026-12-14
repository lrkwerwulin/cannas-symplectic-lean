import CannasHarness.Chapter29LiteralBookRoundSphereNativeArea
import CannasHarness.Chapter29LiteralBookAuthorSphereSectionArea
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 1650000
noncomputable section

open Set Function Topology Complex
open scoped ContDiff Manifold
namespace CannasHarness.Chapter29LiteralBookSphereRoundAreaComparison
open CannasHarness.Chapter29LiteralBookCylinderSphere
open CannasHarness.Chapter29LiteralBookAuthorLevelSphere
open CannasHarness.Chapter29LiteralBookIntervalSphereComparison
open CannasHarness.Chapter29LiteralBookRoundSphereNorthChart
open CannasHarness.Chapter29LiteralBookRoundSphereOppositeCharts
open CannasHarness.Chapter29LiteralBookRoundSphereNativeAtlas
open CannasHarness.Chapter29LiteralBookAuthorSphereFullArea
open CannasHarness.Chapter29LiteralBookPositiveRealSphereSections
open CannasHarness.Chapter29LiteralBookAuthorSphereSectionArea
open CannasHarness.Chapter29LiteralBookSphereOutwardArea
open CannasHarness.Chapter29LiteralBookRoundSphereAreaTransitions
open CannasHarness.Chapter29LiteralBookRoundSphereNativeArea

local instance : ChartedSpace ℂ BookRoundSphere := bookRoundSphereChartedSpace
local instance : IsManifold 𝓘(ℝ,ℂ) ∞ BookRoundSphere := bookRoundSphere_real_isManifold

/-- The actual inclusion into Cartesian coordinates is smooth for
the very same sphere charts; no change of the native atlas is made. -/
theorem bookSphereCartesian_contMDiff :
    ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,BookCartesian3) ∞ bookSphereCartesian := by
  rw [contMDiff_iff]
  refine ⟨bookSphereCartesian_continuous,?_⟩
  intro p q
  rw [extChartAt_model_space_eq_id,extChartAt_coe_symm,bookSphereActualChartAt p]
  exact (bookSphereChartCartesian_contDiff (bookSphereChartKind p)).contDiffOn

theorem bookSphereCartesian_mfderiv (p : BookRoundSphere) :
    mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,BookCartesian3) bookSphereCartesian p =
      fderiv ℝ (bookSphereChartCartesian (bookSphereChartKind p)) (chartAt ℂ p p) := by
  have hd : MDifferentiableAt 𝓘(ℝ,ℂ) 𝓘(ℝ,BookCartesian3) bookSphereCartesian p :=
    bookSphereCartesian_contMDiff.mdifferentiableAt (by simp)
  rw [mfderiv,if_pos hd]
  simp only [writtenInExtChartAt,extChartAt_model_space_eq_id,extChartAt_coe,
    extChartAt_coe_symm,bookSphereActualChartAt,modelWithCornersSelf_coe,
    modelWithCornersSelf_coe_symm,PartialEquiv.refl_coe,Function.id_comp,Function.comp_id,
    range_id,fderivWithin_univ]
  rfl

/-- The form just glued from the original w-quotient chart expressions
is precisely the outward round area divided by 2π, on every actual
native tangent fiber including both fixed poles. -/
theorem bookSphereNativeAuthorArea_matches_round_outward (p : BookRoundSphere)
    (u v : TangentSpace 𝓘(ℝ,ℂ) p) :
    (2 * Real.pi) * bookSphereNativeAuthorArea p ![u,v] =
      bookOutwardCartesianArea (bookSphereCartesian p)
        (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,BookCartesian3) bookSphereCartesian p u)
        (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,BookCartesian3) bookSphereCartesian p v) := by
  let i := bookSphereChartKind p
  let z := chartAt ℂ p p
  have hchart : chartAt ℂ p = bookSphereTwoCharts i := bookSphereActualChartAt p
  have hpt : (bookSphereTwoCharts i).symm z = p := by
    change (bookSphereTwoCharts i).symm (chartAt ℂ p p) = p
    rw [← hchart]
    exact (chartAt ℂ p).left_inv (mem_chart_source ℂ p)
  have hgeom : bookSphereChartCartesian i z = bookSphereCartesian p :=
    congrArg bookSphereCartesian hpt
  rw [bookSphereCartesian_mfderiv]
  change (2 * Real.pi) * bookSphereLocalAlternating z ![u,v] =
    bookOutwardCartesianArea (bookSphereCartesian p)
      (fderiv ℝ (bookSphereChartCartesian i) z u)
      (fderiv ℝ (bookSphereChartCartesian i) z v)
  rw [bookSphereLocalAlternating_apply]
  exact (bookSphereChart_actual_outward_area i z u v).symm.trans
    (congrArg (fun x => bookOutwardCartesianArea x (fderiv ℝ (bookSphereChartCartesian i) z u)
      (fderiv ℝ (bookSphereChartCartesian i) z v)) hgeom)

def bookOriginalSphereLevelSection (isSouth : Bool) (z : ℂ) : BookAuthorIntervalLevel :=
  if isSouth then bookSouthAuthorSection z else bookNorthAuthorSection z

theorem bookOriginalSphereLevelSection_projects_to_inverse (i : Bool) (z : ℂ) :
    bookAuthorDiagonalSphereHomeomorph (bookAuthorOrbitProjection (bookOriginalSphereLevelSection i z)) =
      (bookSphereTwoCharts i).symm z := by
  cases i
  · exact bookNorthAuthorSection_actual_sphere_inverse z
  · exact bookSouthAuthorSection_actual_sphere_inverse z

theorem bookSphereNativeAuthorArea_matches_original_section (i : Bool) (z u v : ℂ) :
    bookSphereNativeAreaPullback bookSphereNativeAuthorArea i z ![u,v] =
      bookAuthorAmbientArea (fderiv ℝ (fun x : ℂ => (bookOriginalSphereLevelSection i x).val) z u)
        (fderiv ℝ (fun x : ℂ => (bookOriginalSphereLevelSection i x).val) z v) := by
  rw [bookSphereNativeAuthorArea_actual_chart,bookSphereLocalAlternating_apply]
  cases i
  · exact (bookNorthAuthorSection_actual_area z u v).symm
  · exact (bookSouthAuthorSection_actual_area z u v).symm

#print axioms bookSphereCartesian_contMDiff
#print axioms bookSphereCartesian_mfderiv
#print axioms bookSphereNativeAuthorArea_matches_round_outward
#print axioms bookOriginalSphereLevelSection_projects_to_inverse
#print axioms bookSphereNativeAuthorArea_matches_original_section
end CannasHarness.Chapter29LiteralBookSphereRoundAreaComparison
