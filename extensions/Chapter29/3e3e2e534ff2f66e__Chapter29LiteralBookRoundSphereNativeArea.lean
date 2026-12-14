import CannasHarness.Chapter29LiteralBookRoundSphereAreaTransitions
import CannasHarness.Chapter29LiteralBookRoundSphereNativeAtlas
import Mathlib.Geometry.Manifold.MFDeriv.Atlas

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 1650000
noncomputable section

open Set Function Topology
open scoped ContDiff Manifold
namespace CannasHarness.Chapter29LiteralBookRoundSphereNativeArea
open CannasHarness.Chapter29LiteralBookCylinderSphere
open CannasHarness.Chapter29LiteralBookRoundSphereNorthChart
open CannasHarness.Chapter29LiteralBookRoundSphereOppositeCharts
open CannasHarness.Chapter29LiteralBookRoundSphereNativeAtlas
open CannasHarness.Chapter29LiteralBookSphereOutwardArea
open CannasHarness.Chapter29LiteralBookRoundSphereAreaTransitions

local instance : ChartedSpace ℂ BookRoundSphere := bookRoundSphereChartedSpace
local instance : IsManifold 𝓘(ℝ,ℂ) ∞ BookRoundSphere := bookRoundSphere_real_isManifold
local instance : IsManifold 𝓘(ℝ,ℂ) 1 BookRoundSphere :=
  IsManifold.of_le (m := 1) (n := ∞) (by simp)

def bookSphereChartKind (p : BookRoundSphere) : Bool := by
  classical
  exact if p ∈ bookNorthSphereChart.source then false else true

theorem bookSphereActualChartAt (p : BookRoundSphere) :
    chartAt ℂ p = bookSphereTwoCharts (bookSphereChartKind p) := by
  classical
  change (if p ∈ bookNorthSphereChart.source then bookNorthSphereChart else bookSouthSphereChart) = _
  unfold bookSphereChartKind
  split_ifs
  · rfl
  · rfl

theorem bookSphereTwoCharts_mem_atlas (i : Bool) :
    bookSphereTwoCharts i ∈ atlas ℂ BookRoundSphere := by
  change bookSphereTwoCharts i = bookNorthSphereChart ∨ bookSphereTwoCharts i = bookSouthSphereChart
  cases i
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem bookSphereInverseChart_mdifferentiableAt (i : Bool) (z : ℂ) :
    MDifferentiableAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) (bookSphereTwoCharts i).symm z :=
  mdifferentiableAt_atlas_symm (bookSphereTwoCharts_mem_atlas i)
    (by rw [bookSphereTwoCharts_target]; exact mem_univ _)

/-- The true inverse sphere chart's mfderiv in the existing native
tangent bundle is the ordinary jet of its transition to chartAt. -/
theorem bookSphereInverseChart_mfderiv (i : Bool) (z : ℂ) :
    mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) (bookSphereTwoCharts i).symm z =
      fderiv ℝ (bookSphereAreaTransition i
        (bookSphereChartKind ((bookSphereTwoCharts i).symm z))) z := by
  rw [mfderiv,if_pos (bookSphereInverseChart_mdifferentiableAt i z)]
  simp only [writtenInExtChartAt,extChartAt_model_space_eq_id,extChartAt_coe,
    bookSphereActualChartAt,modelWithCornersSelf_coe,PartialEquiv.refl_coe,
    PartialEquiv.refl_symm,Function.id_comp,Function.comp_id,range_id,fderivWithin_univ]
  rfl

/-- A real degree-two form on the original native tangent space at
each point of the inherited physical sphere. -/
abbrev BookSphereNativeTwoForm :=
  ∀ p : BookRoundSphere, (TangentSpace 𝓘(ℝ,ℂ) p) [⋀^Fin 2]→L[ℝ] ℝ

def bookSphereNativeAuthorArea : BookSphereNativeTwoForm :=
  fun p => bookSphereLocalAlternating (chartAt ℂ p p)

/-- True native pullback by the literal inverse sphere chart. -/
def bookSphereNativeAreaPullback (σ : BookSphereNativeTwoForm) (i : Bool) (z : ℂ) :
    ℂ [⋀^Fin 2]→L[ℝ] ℝ :=
  (σ ((bookSphereTwoCharts i).symm z)).compContinuousLinearMap
    (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) (bookSphereTwoCharts i).symm z)

theorem bookSphereNativeAuthorArea_actual_chart (i : Bool) (z : ℂ) :
    bookSphereNativeAreaPullback bookSphereNativeAuthorArea i z = bookSphereLocalAlternating z := by
  let p := (bookSphereTwoCharts i).symm z
  let j := bookSphereChartKind p
  have hp : p ∈ (bookSphereTwoCharts j).source := by
    change p ∈ (bookSphereTwoCharts (bookSphereChartKind p)).source
    rw [← bookSphereActualChartAt p]
    exact mem_chart_source ℂ p
  have ht : z ∈ (bookSphereAreaTransition i j).source :=
    (bookSphereAreaTransition_mem_iff i j z).mpr hp
  unfold bookSphereNativeAreaPullback bookSphereNativeAuthorArea
  rw [bookSphereInverseChart_mfderiv,bookSphereActualChartAt]
  exact bookSphereAreaTransition_actual_tensor i j z ht

/-- Smoothness on the WHOLE target of either original chart, so the
intrinsic tensor is smooth in the unchanged sphere atlas. -/
theorem bookSphereNativeAuthorArea_smooth (i : Bool) :
    ContDiff ℝ ∞ (bookSphereNativeAreaPullback bookSphereNativeAuthorArea i) := by
  rw [show bookSphereNativeAreaPullback bookSphereNativeAuthorArea i = bookSphereLocalAlternating from
    funext (bookSphereNativeAuthorArea_actual_chart i)]
  exact bookSphereLocalAlternating_contDiff

theorem bookSphereNativeAuthorArea_smooth_atlas
    (e : OpenPartialHomeomorph BookRoundSphere ℂ) (he : e ∈ atlas ℂ BookRoundSphere) :
    ContDiff ℝ ∞ (fun z : ℂ => ((bookSphereNativeAuthorArea (e.symm z)).compContinuousLinearMap
      (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) e.symm z) : ℂ [⋀^Fin 2]→L[ℝ] ℝ)) := by
  change e = bookNorthSphereChart ∨ e = bookSouthSphereChart at he
  rcases he with rfl | rfl
  · exact bookSphereNativeAuthorArea_smooth false
  · exact bookSphereNativeAuthorArea_smooth true

theorem bookSphereNativeAuthorArea_nondegenerate (p : BookRoundSphere)
    (u : TangentSpace 𝓘(ℝ,ℂ) p)
    (h : ∀ v : TangentSpace 𝓘(ℝ,ℂ) p, bookSphereNativeAuthorArea p ![u,v] = 0) :
    u = 0 :=
  bookSphereLocalAlternating_nondegenerate (chartAt ℂ p p) u h

#print axioms bookSphereActualChartAt
#print axioms bookSphereInverseChart_mdifferentiableAt
#print axioms bookSphereInverseChart_mfderiv
#print axioms bookSphereNativeAuthorArea
#print axioms bookSphereNativeAuthorArea_actual_chart
#print axioms bookSphereNativeAuthorArea_smooth
#print axioms bookSphereNativeAuthorArea_smooth_atlas
#print axioms bookSphereNativeAuthorArea_nondegenerate
end CannasHarness.Chapter29LiteralBookRoundSphereNativeArea
