import CannasHarness.Chapter29ActualFacetAuthorVertexQuotientWindow
import CannasHarness.Chapter29ActualFacetQuotientFixedComplexCharts

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
noncomputable section

open Set Function Topology
namespace CannasHarness.Chapter29ActualFacetAuthorQuotientFixedScale
open CannasHarness.Chapter29ActualPrimitiveFacetPresentation
open CannasHarness.Chapter29ActualFacetRegularFromActiveSupport
open CannasHarness.Chapter29ActualFacetPhaseQuotientTransport
open CannasHarness.Chapter29ActualFacetAuthorLinearDilation
open CannasHarness.Chapter29ActualFacetAuthorLevelDilation
open CannasHarness.Chapter29ActualFacetAuthorOrbitDilation
open CannasHarness.Chapter29ActualFacetAuthorVertexAffineRadius
open CannasHarness.Chapter29ActualFacetAuthorVertexPositiveSection
open CannasHarness.Chapter29ActualFacetAuthorVertexPhaseCut
open CannasHarness.Chapter29ActualFacetAuthorVertexQuotientWindow
open CannasHarness.Chapter29ActualFacetVertexAffineRadialReadout
open CannasHarness.Chapter29ActualFacetVertexQuotientImage
open CannasHarness.Chapter29ActualFacetVertexQuotientChart
open CannasHarness.Chapter29ActualFacetQuotientFixedComplexCharts

/-- The same author-to-normalized positive scalar in the common
complex chart coordinates K → ℂ. It does not alter K or the marking. -/
def facetAuthorQuotientModelDilation (K : Type) [Fintype K] :
    (K → ℂ) ≃L[ℝ] (K → ℂ) :=
  (Units.mk0 facetAuthorDilationScale (ne_of_gt facetAuthorDilationScale_pos)) •
    ContinuousLinearEquiv.refl ℝ (K → ℂ)

theorem facetAuthorQuotientModelDilation_apply (K : Type) [Fintype K] (u : K → ℂ) :
    facetAuthorQuotientModelDilation K u = facetAuthorDilationScale • u := rfl

theorem facetAuthorQuotientModelDilation_symm_apply (K : Type) [Fintype K] (u : K → ℂ) :
    (facetAuthorQuotientModelDilation K).symm u = facetAuthorDilationScale⁻¹ • u := rfl

variable {K I : Type} [Fintype K] {P : Set ((K → ℝ) →L[ℝ] ℝ)}
  (A : ActualPrimitiveFacetPresentation K I P)
local notation "QW" => facetAuthorQuotient A
local notation "QZ" => facetQuotient A
local notation "EM" => (K → ℂ)
local notation "FQ" => facetAuthorQuotientHomeomorph A
local notation "Mark" => FacetQuotientVertexMark A
local notation "C" => facetAuthorQuotientModelDilation K
local notation "R" => facetQuotientComplexCoordinates A
local notation "ZC" => facetQuotientFixedComplexChart A
local notation "WS(" m ")" => facetAuthorVertexPositiveSection A (m).vertex (m).isVertex (m).dual
local notation "WB(" m ")" => facetAuthorVertexRadialBase A (m).vertex (m).isVertex (m).dual
local notation "WA(" m ")" => facetAuthorVertexQuotientChart A (m).vertex (m).isVertex (m).dual
local notation "CA(" m ")" => facetAuthorVertexActiveDilation A (m).vertex
local notation "πw" => (Quotient.mk (facetAuthorOrbitRel A) : facetAuthorLevel A → QW)

theorem facetAuthorQuotientModelDilation_reindex (m : Mark)
    (u : facetPhysicalActive A m.vertex → ℂ) :
    C (R m u) = R m (CA(m) u) :=
  (map_smul (R m) facetAuthorDilationScale u).symm

theorem facetAuthorQuotientModelDilation_reindex_symm (m : Mark) (u : EM) :
    CA(m) ((R m).symm u) = (R m).symm (C u) := by
  apply (R m).injective
  rw [← facetAuthorQuotientModelDilation_reindex,(R m).apply_symm_apply,(R m).apply_symm_apply]

/-- Reindex the genuine author's actual topology chart, so the
coordinates still read the literal gauge-fixed author slots. -/
def facetAuthorQuotientFixedChart (m : Mark) : OpenPartialHomeomorph QW EM :=
  (WA(m)).transHomeomorph (R m).toHomeomorph

local notation "WC" => facetAuthorQuotientFixedChart A

theorem facetAuthorQuotientFixedChart_source (m : Mark) :
    (WC m).source = facetAuthorVertexQuotientWindow A m.vertex :=
  facetAuthorVertexQuotientChart_source A m.vertex m.isVertex m.dual

theorem facetAuthorQuotientFixedChart_target (m : Mark) :
    (WC m).target = (R m).symm ⁻¹' WB(m) := by
  change (R m).symm ⁻¹' (WA(m)).target = _
  rw [facetAuthorVertexQuotientChart_target]

theorem facetAuthorQuotientFixedChart_dilation (m : Mark) (x : QW) :
    C (WC m x) = ZC m (FQ x) := by
  change C (R m (WA(m) x)) = R m (facetVertexQuotientChart A m.vertex m.isVertex m.dual (FQ x))
  rw [facetAuthorQuotientModelDilation_reindex,facetAuthorVertexQuotientChart_dilation]

theorem facetAuthorQuotientFixedChart_symm_dilation (m : Mark) (u : EM) :
    FQ ((WC m).symm u) = (ZC m).symm (C u) := by
  change FQ ((FQ).symm ((facetVertexQuotientChart A m.vertex m.isVertex m.dual).symm
      (CA(m) ((R m).symm u)))) = _
  rw [(FQ).apply_symm_apply,facetAuthorQuotientModelDilation_reindex_symm]
  exact (facetQuotientFixedComplexChart_symm_apply A m (C u)).symm

theorem facetAuthorQuotientFixedChart_source_dilation (m : Mark) :
    (WC m).source = FQ ⁻¹' (ZC m).source := by
  rw [facetAuthorQuotientFixedChart_source,facetQuotientFixedComplexChart_source,
    facetAuthorVertexQuotientWindow_eq_preimage]

theorem facetAuthorQuotientFixedChart_target_dilation (m : Mark) :
    (WC m).target = C ⁻¹' (ZC m).target := by
  ext u
  rw [facetAuthorQuotientFixedChart_target,facetQuotientFixedComplexChart_target,mem_preimage,mem_preimage,
    mem_preimage,facetAuthorVertexRadialBase_eq_preimage,mem_preimage,
    facetAuthorQuotientModelDilation_reindex_symm]

theorem facetAuthorQuotientFixedChart_project (m : Mark)
    (w : ↥(facetAuthorVertexLevelWindow A m.vertex)) :
    WC m (πw w.val) =
      R m (facetAuthorVertexWindowCut A m.vertex m.dual m.isVertex w).val := by
  change R m (WA(m) (πw w.val)) = _
  rw [facetAuthorVertexQuotientChart_on_projection]

set_option maxHeartbeats 800000 in
theorem facetAuthorQuotientFixedChart_positive (m : Mark) {u : EM}
    (hu : (R m).symm u ∈ WB(m)) :
    (WC m).symm u = πw (WS(m) ⟨(R m).symm u,hu⟩).val := by
  change (WA(m)).symm ((R m).symm u) = _
  exact facetAuthorVertexQuotientChart_symm_apply A m.vertex m.isVertex m.dual
    (⟨(R m).symm u,hu⟩ : ↥WB(m))

/-- Exact identity of actual partial charts, including both total
representatives and the true source, not an equality on a fake chart. -/
theorem facetAuthorQuotientFixedChart_scaled_eq_pullback (m : Mark) :
    (WC m).transHomeomorph (C).toHomeomorph = (FQ).transOpenPartialHomeomorph (ZC m) := by
  apply OpenPartialHomeomorph.ext
  · intro x
    exact facetAuthorQuotientFixedChart_dilation A m x
  · intro y
    apply (FQ).injective
    change FQ ((WC m).symm ((C).symm y)) = FQ ((FQ).symm ((ZC m).symm y))
    rw [facetAuthorQuotientFixedChart_symm_dilation,(C).apply_symm_apply,(FQ).apply_symm_apply]
  · exact facetAuthorQuotientFixedChart_source_dilation A m

#print axioms facetAuthorQuotientModelDilation_apply
#print axioms facetAuthorQuotientModelDilation_symm_apply
#print axioms facetAuthorQuotientModelDilation_reindex
#print axioms facetAuthorQuotientModelDilation_reindex_symm
#print axioms facetAuthorQuotientFixedChart_source
#print axioms facetAuthorQuotientFixedChart_target
#print axioms facetAuthorQuotientFixedChart_dilation
#print axioms facetAuthorQuotientFixedChart_symm_dilation
#print axioms facetAuthorQuotientFixedChart_source_dilation
#print axioms facetAuthorQuotientFixedChart_target_dilation
#print axioms facetAuthorQuotientFixedChart_project
#print axioms facetAuthorQuotientFixedChart_positive
#print axioms facetAuthorQuotientFixedChart_scaled_eq_pullback
end CannasHarness.Chapter29ActualFacetAuthorQuotientFixedScale
