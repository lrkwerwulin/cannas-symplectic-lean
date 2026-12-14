import CannasHarness.Chapter29ActualFacetZeroSliceTransition
import CannasHarness.Chapter29ActualFacetAllZeroRegularCharts

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
noncomputable section

open Set Function Topology
open scoped ContDiff
namespace CannasHarness.Chapter29ActualFacetAllZeroSliceCharts
open CannasHarness.Chapter29ActualPrimitiveFacetPresentation
open CannasHarness.Chapter29ActualFacetPhaseQuotientTransport
open CannasHarness.Chapter29ActualFacetNativeZeroJet
open CannasHarness.Chapter29ActualFacetRegularChartTransport
open CannasHarness.Chapter29ActualFacetVertexActiveIndependence
open CannasHarness.Chapter29ActualFacetAllZeroRegularCharts
open CannasHarness.Chapter29ActualFacetZeroSliceChart
open CannasHarness.Chapter29ActualFacetZeroSliceTransition

variable {K I : Type} [Fintype K] {P : Set ((K → ℝ) →L[ℝ] ℝ)}
  (A : ActualPrimitiveFacetPresentation K I P) (hP : IsCompact P) (hV : FacetVertexActiveIndependent A)

def facetAllZeroSliceChart (x : facetLevel A) :
    OpenPartialHomeomorph (facetLevel A) (facetLevelTangentKernel A x.val) :=
  facetZeroSliceChart A (facetAllNativeZeroRegularChart A hP hV x)

theorem facetAllZeroSliceChart_center (x : facetLevel A) :
    x ∈ (facetAllZeroSliceChart A hP hV x).source ∧ facetAllZeroSliceChart A hP hV x x = 0 :=
  facetZeroSliceChart_center A (facetAllNativeZeroRegularChart A hP hV x)

theorem facetAllZeroSliceChart_sources_cover :
    (⋃ x : facetLevel A, (facetAllZeroSliceChart A hP hV x).source) = univ := by
  apply eq_univ_of_forall
  intro x
  exact mem_iUnion.mpr ⟨x,(facetAllZeroSliceChart_center A hP hV x).1⟩

/-- Each pair in the actual covering gives a genuinely smooth inverse
pair on the two open overlap domains. No regular chart or pointwise
derivative data is supplied by the caller. -/
theorem facetAllZeroSliceChart_change (x y : facetLevel A) :
    let T := (facetAllZeroSliceChart A hP hV x).symm.trans (facetAllZeroSliceChart A hP hV y)
    ContDiffOn ℝ ∞ T T.source ∧ ContDiffOn ℝ ∞ T.symm T.target :=
  ⟨facetZeroSliceTransition_contDiffOn A (facetAllNativeZeroRegularChart A hP hV x)
      (facetAllNativeZeroRegularChart A hP hV y),
    facetZeroSliceTransition_symm_contDiffOn A (facetAllNativeZeroRegularChart A hP hV x)
      (facetAllNativeZeroRegularChart A hP hV y)⟩

theorem facetAllZeroSliceChart_ambientInclusion_jet (x : facetLevel A) :
    HasFDerivAt (fun u ↦ ((facetAllZeroSliceChart A hP hV x).symm u).val)
      (facetLevelTangentKernel A x.val).subtypeL 0 :=
  facetZeroSliceChart_inv_val_hasFDerivAt_zero A (facetAllNativeZeroRegularChart A hP hV x)

#print axioms facetAllZeroSliceChart_center
#print axioms facetAllZeroSliceChart_sources_cover
#print axioms facetAllZeroSliceChart_change
#print axioms facetAllZeroSliceChart_ambientInclusion_jet
end CannasHarness.Chapter29ActualFacetAllZeroSliceCharts
