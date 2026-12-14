import CannasHarness.Chapter29ActualFacetAuthorQuotientFixedScale
import CannasHarness.Chapter29ActualFacetOriginalQuotientNativeAtlas
import CannasHarness.Chapter29NativeHomeomorphicAtlas

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
noncomputable section

open Set Function Topology
open scoped ContDiff Manifold
namespace CannasHarness.Chapter29ActualFacetAuthorQuotientNativeAtlas
open CannasHarness.Chapter29ActualPrimitiveFacetPresentation
open CannasHarness.Chapter29ActualFacetPhaseQuotientTransport
open CannasHarness.Chapter29ActualFacetActiveIntegerReadouts
open CannasHarness.Chapter29ActualFacetAuthorOrbitDilation
open CannasHarness.Chapter29ActualFacetQuotientFixedComplexCharts
open CannasHarness.Chapter29ActualFacetOriginalQuotientNativeAtlas
open CannasHarness.Chapter29ActualFacetAuthorQuotientFixedScale
open CannasHarness.Chapter29NativeHomeomorphicAtlas

variable {K I : Type} [Fintype K] {P : Set ((K → ℝ) →L[ℝ] ℝ)}
  (A : ActualPrimitiveFacetPresentation K I P)
  (hP : IsCompact P) (hInt : FacetVertexActiveIntegerReadouts A)
local notation "QW" => facetAuthorQuotient A
local notation "QZ" => facetQuotient A
local notation "EM" => (K → ℂ)
local notation "IM" => 𝓘(ℝ,EM)
local notation "FQ" => facetAuthorQuotientHomeomorph A
local notation "Mark" => FacetQuotientVertexMark A
local notation "At" => facetQuotientActualMarkAt A hP hInt
local notation "ZC" => facetQuotientFixedComplexChart A
local notation "WC" => facetAuthorQuotientFixedChart A
local notation "C" => facetAuthorQuotientModelDilation K
local notation "ZA" => facetQuotientOriginalChartedSpace A hP hInt

/-- This is the native atlas on the same actual author's orbit
quotient with its inherited quotient topology. Its exact preferred
charts are identified with the actual author charts below. -/
@[implicit_reducible]
def facetAuthorQuotientNativeChartedSpace : ChartedSpace EM QW :=
  letI := ZA
  nativeHomeomorphicChartedSpace (H := EM) (FQ)

local notation "WA" => facetAuthorQuotientNativeChartedSpace A hP hInt

theorem facetAuthorQuotientNative_chartAt (x : QW) :
    letI := WA
    chartAt EM x = ((WC (At (FQ x))).transHomeomorph (C).toHomeomorph) := by
  letI := WA
  rw [facetAuthorQuotientFixedChart_scaled_eq_pullback]
  change (FQ).toOpenPartialHomeomorph.trans (ZC (At (FQ x))) =
    (FQ).transOpenPartialHomeomorph (ZC (At (FQ x)))
  rw [Homeomorph.transOpenPartialHomeomorph_eq_trans]

theorem facetAuthorQuotientNative_chartAt_value (x y : QW) :
    letI := WA
    chartAt EM x y = C (WC (At (FQ x)) y) := by
  letI := WA
  rw [facetAuthorQuotientNative_chartAt A hP hInt x]
  rfl

theorem facetAuthorQuotientNative_chartAt_symm_value (x : QW) (u : EM) :
    letI := WA
    (chartAt EM x).symm u = (WC (At (FQ x))).symm ((C).symm u) := by
  letI := WA
  rw [facetAuthorQuotientNative_chartAt A hP hInt x]
  rfl

theorem facetAuthorQuotientNative_isManifold :
    letI := WA
    IsManifold IM ∞ QW := by
  letI := ZA
  letI := facetQuotientOriginal_isManifold A hP hInt
  exact nativeHomeomorphicIsManifold (H := EM) (FQ)

def facetAuthorQuotientDiffeomorph :
    letI := ZA
    letI := WA
    QW ≃ₘ⟮IM, IM⟯ QZ := by
  letI := ZA
  exact nativeHomeomorphicDiffeomorph (H := EM) (FQ)

local notation "DF" => facetAuthorQuotientDiffeomorph A hP hInt

theorem facetAuthorQuotientDiffeomorph_apply (x : QW) :
    letI := ZA
    letI := WA
    DF x = FQ x := rfl

theorem facetAuthorQuotientDiffeomorph_symm_apply (y : QZ) :
    letI := ZA
    letI := WA
    (DF).symm y = (FQ).symm y := rfl

/-- Actual author's chart in K→ℂ, not only a statement that an
abstract transported smooth structure exists. -/
theorem facetAuthorQuotientFixedChart_contMDiffOn (m : Mark) :
    letI := WA
    ContMDiffOn IM IM ∞ (WC m) (WC m).source := by
  letI := ZA
  letI := WA
  have h : ⇑(WC m) = (C).symm ∘ (ZC m) ∘ (FQ) := by
    funext x
    apply (C).injective
    exact (facetAuthorQuotientFixedChart_dilation A m x).trans ((C).apply_symm_apply _).symm
  rw [h,facetAuthorQuotientFixedChart_source_dilation]
  exact (C).symm.contDiff.contMDiff.comp_contMDiffOn
    ((facetQuotientFixedComplexChart_contMDiffOn A hP hInt m).comp (DF).contMDiff.contMDiffOn
      (fun _ hy ↦ hy))

theorem facetAuthorQuotientFixedChart_symm_contMDiffOn (m : Mark) :
    letI := WA
    ContMDiffOn IM IM ∞ (WC m).symm (WC m).target := by
  letI := ZA
  letI := WA
  have h : ⇑(WC m).symm = (FQ).symm ∘ (ZC m).symm ∘ (C) := by
    funext u
    apply (FQ).injective
    change FQ ((WC m).symm u) = FQ ((FQ).symm ((ZC m).symm (C u)))
    rw [facetAuthorQuotientFixedChart_symm_dilation,(FQ).apply_symm_apply]
  rw [h,facetAuthorQuotientFixedChart_target_dilation]
  exact (DF).symm.contMDiff.comp_contMDiffOn
    ((facetQuotientFixedComplexChart_symm_contMDiffOn A hP hInt m).comp
      (C).contDiff.contMDiff.contMDiffOn (fun _ hy ↦ hy))

#print axioms facetAuthorQuotientNativeChartedSpace
#print axioms facetAuthorQuotientNative_chartAt
#print axioms facetAuthorQuotientNative_chartAt_value
#print axioms facetAuthorQuotientNative_chartAt_symm_value
#print axioms facetAuthorQuotientNative_isManifold
#print axioms facetAuthorQuotientDiffeomorph
#print axioms facetAuthorQuotientDiffeomorph_apply
#print axioms facetAuthorQuotientDiffeomorph_symm_apply
#print axioms facetAuthorQuotientFixedChart_contMDiffOn
#print axioms facetAuthorQuotientFixedChart_symm_contMDiffOn
end CannasHarness.Chapter29ActualFacetAuthorQuotientNativeAtlas
