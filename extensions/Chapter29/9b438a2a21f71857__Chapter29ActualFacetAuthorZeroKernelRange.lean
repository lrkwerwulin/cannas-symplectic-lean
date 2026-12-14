import CannasHarness.Chapter29ActualFacetAuthorZeroInclusion

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
noncomputable section

open Set Function
open scoped ContDiff Manifold
namespace CannasHarness.Chapter29ActualFacetAuthorZeroKernelRange
open CannasHarness.Chapter29ActualPrimitiveFacetPresentation
open CannasHarness.Chapter29ActualFacetAuthorLevelDilation
open CannasHarness.Chapter29ActualFacetAuthorZeroMomentJet
open CannasHarness.Chapter29ActualFacetAuthorZeroAtlas
open CannasHarness.Chapter29ActualFacetAuthorZeroInclusion
open CannasHarness.Chapter29ActualFacetVertexActiveIndependence
open CannasHarness.Chapter29ActualFacetNativeRestrictedMoment
open CannasHarness.Chapter29ActualFacetZeroModelDimension

variable {K I : Type} [Fintype K] {P : Set ((K → ℝ) →L[ℝ] ℝ)}
  (A : ActualPrimitiveFacetPresentation K I P)
  (hP : IsCompact P) (hV : FacetVertexActiveIndependent A)
local instance facetAuthorRangeTargetNorm (B : ActualPrimitiveFacetPresentation K I P) :
    NormedAddCommGroup (facetRestrictedMomentTarget B) := inferInstance
local instance facetAuthorRangeTargetSpace (B : ActualPrimitiveFacetPresentation K I P) :
    NormedSpace ℝ (facetRestrictedMomentTarget B) := inferInstance
local notation "W" => facetAuthorLevel A
local notation "IW" => facetAuthorZeroAmbientInclusion A
local notation "IA" => 𝓘(ℝ,↥A.indices → ℂ)
local notation "IM" => 𝓘(ℝ,facetZeroModel A)
local notation "WA" => facetAuthorZeroChartedSpace A hP hV
local notation "νw" => facetAuthorRestrictedMoment A
local notation "Read(" w ")" => NormedSpace.fromTangentSpace (𝕜:=ℝ) (IW w)
local notation "NT" => facetAuthorZeroNativeTangentEquiv A hP hV

theorem facetAuthorZeroAmbientInclusion_mfderiv_injective (w : W) :
    letI := WA
    Injective (mfderiv IM IA IW w) := by
  letI := WA
  rw [facetAuthorZeroAmbientInclusion_mfderiv A hP hV]
  exact (Read(w)).symm.injective.comp (Subtype.val_injective.comp (NT w).injective)

/-- Exact native tangent range at the genuine author zero-level point:
this is ker d(λ−π|w|²) restricted to the same real normal kernel. -/
theorem facetAuthorZeroAmbientInclusion_range_eq_fderiv_ker (w : W) :
    letI := WA
    ((Read(w)).toContinuousLinearMap.comp (mfderiv IM IA IW w)).range =
      (fderiv ℝ νw w.val).ker := by
  letI := WA
  rw [facetAuthorZeroAmbientInclusion_mfderiv_readout A hP hV,facetAuthorRestrictedMoment_fderiv]
  ext u
  change (∃ v : TangentSpace IM w, (NT w v).val = u) ↔
    u ∈ facetAuthorZeroTangentKernel A w.val
  constructor
  · rintro ⟨v,rfl⟩
    exact (NT w v).property
  · intro hu
    let y : facetAuthorZeroTangentKernel A w.val := ⟨u,hu⟩
    exact ⟨(NT w).symm y,congrArg Subtype.val ((NT w).apply_symm_apply y)⟩

include hP hV in
theorem facetAuthorRestrictedMoment_fderiv_onto (w : W) :
    Surjective (fderiv ℝ νw w.val) := by
  rw [facetAuthorRestrictedMoment_fderiv]
  exact facetAuthorRestrictedMomentJet_onto A hP hV w

#print axioms facetAuthorZeroAmbientInclusion_mfderiv_injective
#print axioms facetAuthorZeroAmbientInclusion_range_eq_fderiv_ker
#print axioms facetAuthorRestrictedMoment_fderiv_onto
end CannasHarness.Chapter29ActualFacetAuthorZeroKernelRange
