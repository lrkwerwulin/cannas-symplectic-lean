import CannasHarness.Chapter29ActualFacetVertexNativeOrbitProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
noncomputable section

open Set Function Topology TopologicalSpace
open scoped ContDiff Manifold
namespace CannasHarness.Chapter29ActualFacetVertexNativeProductOverQuotient
open CannasHarness.Chapter29ActualPrimitiveFacetPresentation
open CannasHarness.Chapter29ActualFacetRegularFromActiveSupport
open CannasHarness.Chapter29ActualFacetPhaseQuotientTransport
open CannasHarness.Chapter29ActualFacetActiveIntegerReadouts
open CannasHarness.Chapter29ActualFacetVertexIntegralBasis
open CannasHarness.Chapter29ActualFacetKernelOriginalLieAtlas
open CannasHarness.Chapter29ActualFacetZeroModelDimension
open CannasHarness.Chapter29ActualFacetZeroNativeAtlas
open CannasHarness.Chapter29ActualFacetVertexPositiveRadialSlice
open CannasHarness.Chapter29ActualFacetVertexWindowOrbitProduct
open CannasHarness.Chapter29ActualFacetVertexQuotientChart
open CannasHarness.Chapter29ActualFacetVertexSmoothRadial
open CannasHarness.Chapter29ActualFacetCompactOrbitQuotient
open CannasHarness.Chapter29ActualFacetQuotientFixedComplexCharts
open CannasHarness.Chapter29ActualFacetOriginalQuotientNativeAtlas
open CannasHarness.Chapter29ActualFacetOriginalQuotientProjectionSmooth
open CannasHarness.Chapter29ActualFacetOriginalQuotientPointedSections
open CannasHarness.Chapter29ActualFacetVertexNativeOrbitProduct

variable {K I : Type} [Fintype K] {P : Set ((K → ℝ) →L[ℝ] ℝ)}
  (A : ActualPrimitiveFacetPresentation K I P) (m : FacetQuotientVertexMark A)

local notation "π" => facetActualOrbitProject A
local notation "Iz" => 𝓘(ℝ,facetZeroModel A)
local notation "Iq" => 𝓘(ℝ,K → ℂ)
local notation "Ir" => 𝓘(ℝ,facetPhysicalActive A m.vertex → ℂ)
local notation "Lv" => facetQuotientLevelOpens A m
local notation "Ov" => facetQuotientChartOpens A m
local notation "Rv" => facetVertexRadialOpens A m.vertex m.isVertex m.dual
local notation "Pr" => facetQuotientProjectedLevelWindowPoint A m
local notation "Rad" => facetQuotientRadialCoordinate A m
local notation "L" => facetQuotientComplexCoordinates A m
local notation "S" => facetVertexPositiveSection A m.vertex m.isVertex m.dual
local notation "Old" => facetVertexQuotientWindowHomeomorph A m.vertex m.isVertex m.dual

/-- The checked homeomorphism in the literal active coordinates agrees
with the original fixed-model quotient chart readout after reindexing back. -/
theorem facetVertexQuotientWindowHomeomorph_eq_radial (x : Ov) :
    (Old x : Rv) = Rad x := by
  apply Subtype.ext
  change (facetVertexQuotientCut A m.vertex m.isVertex m.dual x).val =
    (L).symm (facetQuotientFixedComplexChart A m x.val)
  rw [facetQuotientFixedComplexChart_apply,ContinuousLinearEquiv.symm_apply_apply]
  exact (facetVertexQuotientChart_apply A m.vertex m.isVertex m.dual x.property).symm

variable (hP : IsCompact P) (hInt : FacetVertexActiveIntegerReadouts A)

local notation "hV" => facetVertex_realIndependent_of_integerReadouts A hInt
local notation "ZA" => facetZeroNativeChartedSpace A hP hV
local notation "QA" => facetQuotientOriginalChartedSpace A hP hInt
local notation "HA" => facetKernelNativeChartedSpace A m.vertex m.dual

theorem facetVertexProjectedLevelWindowPoint_contMDiff :
    letI := ZA
    letI := QA
    ContMDiff Iz Iq ∞ (Pr : Lv → Ov) := by
  letI := ZA
  letI := QA
  exact (ContMDiff.subtypeVal_comp_iff Ov (Pr : Lv → Ov)).mp
    (facetQuotientProjection_on_originalWindow_contMDiff A hP hInt m)

def facetVertexQuotientNativeBaseForward (x : Ov) : Rv := Old x

def facetVertexQuotientNativeBaseInverse (u : Rv) : Ov := (Old).symm u

/-- The previous literal homeomorphism of the actual quotient window
to the exact active-coordinate base is smooth in both directions. -/
def facetVertexQuotientWindowDiffeomorph :
    letI := QA
    Diffeomorph Iq Ir Ov Rv ∞ := by
  letI := QA
  refine {
    toEquiv := {
      toFun := facetVertexQuotientNativeBaseForward A m
      invFun := facetVertexQuotientNativeBaseInverse A m
      left_inv := (Old).left_inv
      right_inv := (Old).right_inv }
    contMDiff_toFun := ?_
    contMDiff_invFun := ?_ }
  · have he : (facetVertexQuotientNativeBaseForward A m) = Rad := funext (facetVertexQuotientWindowHomeomorph_eq_radial A m)
    have hF : ContMDiff Iq Ir ∞ (facetVertexQuotientNativeBaseForward A m) := by
      rw [he]
      exact facetQuotientRadialCoordinate_contMDiff A m hP hInt
    exact hF
  · letI := ZA
    apply (ContMDiff.subtypeVal_comp_iff Ov (facetVertexQuotientNativeBaseInverse A m)).mp
    exact (facetActualOrbitProject_contMDiff A hP hInt).comp
      (facetVertexPositiveSection_contMDiff_level A m.vertex m.isVertex m.dual hP hV)

local notation "Ψ" => facetVertexQuotientWindowDiffeomorph A m hP hInt
local notation "Φ" => facetVertexWindowOrbitDiffeomorph A m hP hInt

theorem facetVertexQuotientWindowDiffeomorph_apply (x : Ov) :
    letI := QA
    Ψ x = Rad x := facetVertexQuotientWindowHomeomorph_eq_radial A m x

theorem facetVertexQuotientWindowDiffeomorph_symm_project (u : Rv) :
    letI := QA
    ((Ψ).symm u).val = π (S u).val := rfl

/-- In precisely these true native windows the actual original projection
is the second projection of the native product, without a new base or
a different orbit relation. -/
theorem facetVertexNativeProduct_over_projection (z : Lv) :
    letI := ZA
    letI := QA
    letI := HA
    Ψ (Pr z) = (Φ z).2 := by
  letI := ZA
  letI := QA
  letI := HA
  rw [facetVertexQuotientWindowDiffeomorph_apply]
  exact facetQuotientRadialCoordinate_projected A m z

#print axioms facetVertexQuotientWindowHomeomorph_eq_radial
#print axioms facetVertexProjectedLevelWindowPoint_contMDiff
#print axioms facetVertexQuotientWindowDiffeomorph
#print axioms facetVertexQuotientWindowDiffeomorph_apply
#print axioms facetVertexQuotientWindowDiffeomorph_symm_project
#print axioms facetVertexNativeProduct_over_projection
end CannasHarness.Chapter29ActualFacetVertexNativeProductOverQuotient
