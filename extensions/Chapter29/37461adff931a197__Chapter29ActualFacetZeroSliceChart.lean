import CannasHarness.Chapter29ActualFacetRegularSliceForm

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
noncomputable section

open Set Function Topology
open scoped ContDiff
namespace CannasHarness.Chapter29ActualFacetZeroSliceChart
open CannasHarness.Chapter29ActualPrimitiveFacetPresentation
open CannasHarness.Chapter29ActualFacetPhaseQuotientTransport
open CannasHarness.Chapter29ActualFacetNativeRestrictedMoment
open CannasHarness.Chapter29ActualFacetNativeZeroJet
open CannasHarness.Chapter29ActualFacetRegularChartTransport
open CannasHarness.Chapter29ActualFacetRegularSliceForm

variable {K I : Type} [Fintype K] {P : Set ((K → ℝ) →L[ℝ] ℝ)}
  (A : ActualPrimitiveFacetPresentation K I P)

local instance facetZeroSliceNorm (D : ActualPrimitiveFacetPresentation K I P) :
    NormedAddCommGroup (facetRestrictedMomentTarget D) := inferInstance
local instance facetZeroSliceSpace (D : ActualPrimitiveFacetPresentation K I P) :
    NormedSpace ℝ (facetRestrictedMomentTarget D) := inferInstance

variable {z : facetLevel A} (C : FacetRegularChart A z)

def facetZeroSliceSource : Set (facetLevel A) :=
  Subtype.val ⁻¹' C.coordinates.source

theorem facetZeroSliceSource_open : IsOpen (facetZeroSliceSource A C) :=
  C.coordinates.open_source.preimage continuous_subtype_val

def facetZeroSliceCoordinate (p : facetLevel A) : facetLevelTangentKernel A z.val :=
  (C.coordinates p.val).2

theorem facetZeroSlice_momentCoordinate (p : facetLevel A) :
    C.coordinates p.val = (0,facetZeroSliceCoordinate A C p) := by
  apply Prod.ext
  · exact (C.moment_coordinate p.val).trans
      ((facetRestrictedMoment_zero_iff A p.val).mpr p.property)
  · rfl

/-- The true inverse slice as a map to the original level subtype, on its
open target. A fixed center only totalizes it outside that target. -/
def facetZeroSliceInverse (u : facetLevelTangentKernel A z.val) : facetLevel A := by
  classical
  exact if hu : u ∈ facetRegularSliceDomain A C then
    ⟨facetRegularSlice A C u,facetRegularSlice_zero_level A C u hu⟩
  else z

theorem facetZeroSliceInverse_val (u : facetLevelTangentKernel A z.val)
    (hu : u ∈ facetRegularSliceDomain A C) :
    (facetZeroSliceInverse A C u).val = facetRegularSlice A C u := by
  simp only [facetZeroSliceInverse,dif_pos hu]

theorem facetRegularSlice_contDiffOn :
    ContDiffOn ℝ ∞ (facetRegularSlice A C) (facetRegularSliceDomain A C) := by
  change ContDiffOn ℝ ∞ (C.coordinates.symm ∘ fun u ↦ (0,u)) (facetRegularSliceDomain A C)
  exact C.inverse_smooth.comp
    (((contDiff_const : ContDiff ℝ ∞ (fun _ : facetLevelTangentKernel A z.val ↦
      (0 : facetRestrictedMomentTarget A))).prodMk contDiff_id).contDiffOn) (fun _ h ↦ h)

/-- The genuine zero slice is a partial homeomorphism for the inherited
subtype topology, with source the original ambient chart intersection
and target the actual open slice, not a whole tangent space. -/
def facetZeroSliceChart : OpenPartialHomeomorph (facetLevel A) (facetLevelTangentKernel A z.val) where
  source := facetZeroSliceSource A C
  target := facetRegularSliceDomain A C
  toFun := facetZeroSliceCoordinate A C
  invFun := facetZeroSliceInverse A C
  map_source' := by
    intro p hp
    have h := C.coordinates.map_source hp
    rw [facetZeroSlice_momentCoordinate A C p] at h
    exact h
  map_target' := by
    intro u hu
    change (facetZeroSliceInverse A C u).val ∈ C.coordinates.source
    rw [facetZeroSliceInverse_val A C u hu]
    exact C.coordinates.map_target hu
  left_inv' := by
    intro p hp
    have h := C.coordinates.map_source hp
    rw [facetZeroSlice_momentCoordinate A C p] at h
    apply Subtype.ext
    rw [facetZeroSliceInverse_val A C _ h]
    change C.coordinates.symm (0,facetZeroSliceCoordinate A C p) = p.val
    rw [← facetZeroSlice_momentCoordinate A C p]
    exact C.coordinates.left_inv hp
  right_inv' := by
    intro u hu
    change (C.coordinates (facetZeroSliceInverse A C u).val).2 = u
    rw [facetZeroSliceInverse_val A C u hu]
    exact congrArg Prod.snd (C.coordinates.right_inv hu)
  open_source := facetZeroSliceSource_open A C
  open_target := facetRegularSliceDomain_open A C
  continuousOn_toFun := ((C.forward_smooth.continuous.comp continuous_subtype_val).snd).continuousOn
  continuousOn_invFun := IsInducing.subtypeVal.continuousOn_iff.mpr <|
    (facetRegularSlice_contDiffOn A C).continuousOn.congr (facetZeroSliceInverse_val A C)

theorem facetZeroSliceChart_center :
    z ∈ (facetZeroSliceChart A C).source ∧ facetZeroSliceChart A C z = 0 :=
  ⟨C.center_mem,congrArg Prod.snd C.center_value⟩

theorem facetZeroSliceChart_inv_val (u : facetLevelTangentKernel A z.val)
    (hu : u ∈ (facetZeroSliceChart A C).target) :
    ((facetZeroSliceChart A C).symm u).val = C.coordinates.symm (0,u) :=
  facetZeroSliceInverse_val A C u hu

theorem facetZeroSliceChart_inv_val_contDiffOn :
    ContDiffOn ℝ ∞ (fun u ↦ ((facetZeroSliceChart A C).symm u).val)
      (facetZeroSliceChart A C).target :=
  (facetRegularSlice_contDiffOn A C).congr (facetZeroSliceChart_inv_val A C)

theorem facetZeroSliceChart_inv_val_hasFDerivAt_zero :
    HasFDerivAt (fun u ↦ ((facetZeroSliceChart A C).symm u).val)
      (facetLevelTangentKernel A z.val).subtypeL 0 := by
  have h0 := (facetZeroSliceChart A C).map_source (facetZeroSliceChart_center A C).1
  rw [(facetZeroSliceChart_center A C).2] at h0
  apply C.inverse_slice_jet.congr_of_eventuallyEq
  filter_upwards [(facetZeroSliceChart A C).open_target.mem_nhds h0] with u hu
  exact facetZeroSliceChart_inv_val A C u hu

#print axioms facetZeroSliceSource_open
#print axioms facetRegularSlice_contDiffOn
#print axioms facetZeroSliceChart
#print axioms facetZeroSliceChart_inv_val_contDiffOn
#print axioms facetZeroSliceChart_inv_val_hasFDerivAt_zero
end CannasHarness.Chapter29ActualFacetZeroSliceChart
