import CannasHarness.Chapter29ActualFacetZeroSliceChart

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
noncomputable section

open Set Function Topology
open scoped ContDiff
namespace CannasHarness.Chapter29ActualFacetZeroSliceTransition
open CannasHarness.Chapter29ActualPrimitiveFacetPresentation
open CannasHarness.Chapter29ActualFacetPhaseQuotientTransport
open CannasHarness.Chapter29ActualFacetNativeZeroJet
open CannasHarness.Chapter29ActualFacetRegularChartTransport
open CannasHarness.Chapter29ActualFacetRegularSliceForm
open CannasHarness.Chapter29ActualFacetZeroSliceChart

variable {K I : Type} [Fintype K] {P : Set ((K → ℝ) →L[ℝ] ℝ)}
  (A : ActualPrimitiveFacetPresentation K I P)
  {x y w : facetLevel A}
  (C : FacetRegularChart A x) (D : FacetRegularChart A y)

/-- The actual transition uses the two zero-slice charts of the same
inherited zero subtype. It does not identify their different kernels. -/
def facetZeroSliceTransition :
    OpenPartialHomeomorph (facetLevelTangentKernel A x.val) (facetLevelTangentKernel A y.val) :=
  (facetZeroSliceChart A C).symm.trans (facetZeroSliceChart A D)

theorem facetZeroSliceTransition_source_iff (u : facetLevelTangentKernel A x.val) :
    u ∈ (facetZeroSliceTransition A C D).source ↔
      u ∈ facetRegularSliceDomain A C ∧ facetRegularSlice A C u ∈ D.coordinates.source := by
  change (u ∈ facetRegularSliceDomain A C ∧
    (facetZeroSliceInverse A C u).val ∈ D.coordinates.source) ↔ _
  exact and_congr_right fun hu ↦ by rw [facetZeroSliceInverse_val A C u hu]

theorem facetZeroSliceTransition_symm :
    (facetZeroSliceTransition A C D).symm = facetZeroSliceTransition A D C := by
  unfold facetZeroSliceTransition
  rw [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm,OpenPartialHomeomorph.symm_symm]

theorem facetZeroSliceTransition_target_iff (v : facetLevelTangentKernel A y.val) :
    v ∈ (facetZeroSliceTransition A C D).target ↔
      v ∈ facetRegularSliceDomain A D ∧ facetRegularSlice A D v ∈ C.coordinates.source := by
  change v ∈ (facetZeroSliceTransition A C D).symm.source ↔ _
  rw [facetZeroSliceTransition_symm A C D]
  exact facetZeroSliceTransition_source_iff A D C v

/-- This is the actual image of the common original window, not the
intersection of two unrelated coordinate ranges. -/
theorem facetZeroSliceTransition_source_image :
    (facetZeroSliceTransition A C D).source =
      (facetZeroSliceChart A C) '' ((facetZeroSliceChart A C).source ∩ (facetZeroSliceChart A D).source) := by
  unfold facetZeroSliceTransition
  rw [OpenPartialHomeomorph.trans_source'',OpenPartialHomeomorph.symm_symm]
  rfl

theorem facetZeroSliceTransition_apply (u : facetLevelTangentKernel A x.val)
    (hu : u ∈ (facetZeroSliceTransition A C D).source) :
    facetZeroSliceTransition A C D u = (D.coordinates (facetRegularSlice A C u)).2 := by
  change (D.coordinates (facetZeroSliceInverse A C u).val).2 = _
  rw [facetZeroSliceInverse_val A C u ((facetZeroSliceTransition_source_iff A C D u).mp hu).1]

theorem facetZeroSliceTransition_contDiffOn :
    ContDiffOn ℝ ∞ (facetZeroSliceTransition A C D) (facetZeroSliceTransition A C D).source := by
  have hs := (facetRegularSlice_contDiffOn A C).mono fun u hu ↦
    ((facetZeroSliceTransition_source_iff A C D u).mp hu).1
  exact (D.forward_smooth.snd.comp_contDiffOn hs).congr (facetZeroSliceTransition_apply A C D)

theorem facetZeroSliceTransition_symm_contDiffOn :
    ContDiffOn ℝ ∞ (facetZeroSliceTransition A C D).symm (facetZeroSliceTransition A C D).target := by
  change ContDiffOn ℝ ∞ (facetZeroSliceTransition A C D).symm (facetZeroSliceTransition A C D).symm.source
  rw [facetZeroSliceTransition_symm A C D]
  exact facetZeroSliceTransition_contDiffOn A D C

theorem facetZeroSliceTransition_same_original_point (u : facetLevelTangentKernel A x.val)
    (hu : u ∈ (facetZeroSliceTransition A C D).source) :
    (facetZeroSliceChart A D).symm (facetZeroSliceTransition A C D u) =
      (facetZeroSliceChart A C).symm u := by
  change (facetZeroSliceChart A D).symm (facetZeroSliceChart A D ((facetZeroSliceChart A C).symm u)) =
    (facetZeroSliceChart A C).symm u
  exact (facetZeroSliceChart A D).left_inv hu.2

theorem facetZeroSliceTransition_at_original_point (p : facetLevel A)
    (hx : p ∈ (facetZeroSliceChart A C).source) (hy : p ∈ (facetZeroSliceChart A D).source) :
    facetZeroSliceChart A C p ∈ (facetZeroSliceTransition A C D).source ∧
      facetZeroSliceTransition A C D (facetZeroSliceChart A C p) = facetZeroSliceChart A D p := by
  have h := (facetZeroSliceChart A C).left_inv hx
  constructor
  · change facetZeroSliceChart A C p ∈ (facetZeroSliceChart A C).target ∧
        (facetZeroSliceChart A C).symm (facetZeroSliceChart A C p) ∈ (facetZeroSliceChart A D).source
    exact ⟨(facetZeroSliceChart A C).map_source hx,by rwa [h]⟩
  · exact congrArg (facetZeroSliceChart A D) h

/-- Three overlaps have the usual exact cocycle on an actual point
in the three original source windows; no hypothetical common domain
or equality off the overlap is used. -/
theorem facetZeroSliceTransition_at_original_triple (E : FacetRegularChart A w) (p : facetLevel A)
    (hx : p ∈ (facetZeroSliceChart A C).source) (hy : p ∈ (facetZeroSliceChart A D).source)
    (hw : p ∈ (facetZeroSliceChart A E).source) :
    facetZeroSliceTransition A C D (facetZeroSliceChart A C p) ∈ (facetZeroSliceTransition A D E).source ∧
      facetZeroSliceTransition A D E (facetZeroSliceTransition A C D (facetZeroSliceChart A C p)) =
        facetZeroSliceTransition A C E (facetZeroSliceChart A C p) := by
  rw [(facetZeroSliceTransition_at_original_point A C D p hx hy).2,
    (facetZeroSliceTransition_at_original_point A C E p hx hw).2]
  exact facetZeroSliceTransition_at_original_point A D E p hy hw

#print axioms facetZeroSliceTransition_source_iff
#print axioms facetZeroSliceTransition_target_iff
#print axioms facetZeroSliceTransition_source_image
#print axioms facetZeroSliceTransition_contDiffOn
#print axioms facetZeroSliceTransition_symm_contDiffOn
#print axioms facetZeroSliceTransition_same_original_point
#print axioms facetZeroSliceTransition_at_original_triple
end CannasHarness.Chapter29ActualFacetZeroSliceTransition
