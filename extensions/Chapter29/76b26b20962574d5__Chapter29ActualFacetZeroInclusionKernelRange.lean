import CannasHarness.Chapter29ActualFacetZeroNativeInclusionJet

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
noncomputable section

open Set Function Topology
open scoped ContDiff Manifold
namespace CannasHarness.Chapter29ActualFacetZeroInclusionKernelRange
open CannasHarness.Chapter29ActualPrimitiveFacetPresentation
open CannasHarness.Chapter29ActualFacetPhaseQuotientTransport
open CannasHarness.Chapter29ActualFacetNativeRestrictedMoment
open CannasHarness.Chapter29ActualFacetNativeZeroJet
open CannasHarness.Chapter29ActualFacetVertexActiveIndependence
open CannasHarness.Chapter29ActualFacetZeroModelDimension
open CannasHarness.Chapter29ActualFacetZeroNativeAtlas
open CannasHarness.Chapter29ActualFacetZeroSmoothInclusion
open CannasHarness.Chapter29ActualFacetZeroNativeInclusionJet

variable {K I : Type} [Fintype K] {P : Set ((K → ℝ) →L[ℝ] ℝ)}
  (A : ActualPrimitiveFacetPresentation K I P)
  (hP : IsCompact P) (hV : FacetVertexActiveIndependent A)

local instance facetRangeTargetNorm (D : ActualPrimitiveFacetPresentation K I P) :
    NormedAddCommGroup (facetRestrictedMomentTarget D) := inferInstance
local instance facetRangeTargetSpace (D : ActualPrimitiveFacetPresentation K I P) :
    NormedSpace ℝ (facetRestrictedMomentTarget D) := inferInstance

local notation "Eamb" => (↥A.indices → ℂ)
local notation "H" => facetZeroModel A
local notation "Iz" => 𝓘(ℝ, H)
local notation "Ia" => 𝓘(ℝ, Eamb)
local notation "Atlas" => facetZeroNativeChartedSpace A hP hV
local notation "Read(" p ")" => NormedSpace.fromTangentSpace (𝕜:=ℝ) (facetZeroAmbientInclusion A p)
local notation "Lin" => facetZeroNativeTangentEquiv A hP hV
local notation "J(" p ")" => mfderiv Iz Ia (facetZeroAmbientInclusion A) p

theorem facetZeroAmbientInclusion_mfderiv_readout (x : facetLevel A) :
    letI := Atlas
    (Read(x)).toContinuousLinearMap.comp (J(x)) =
      (facetLevelTangentKernel A x.val).subtypeL.comp (Lin x).toContinuousLinearMap := by
  letI := Atlas
  rw [facetZeroAmbientInclusion_mfderiv A hP hV]
  exact facetZeroNativeInclusionJet_readout A hP hV x

theorem facetZeroAmbientInclusion_mfderiv_injective (x : facetLevel A) :
    letI := Atlas
    Injective (J(x)) := by
  letI := Atlas
  rw [facetZeroAmbientInclusion_mfderiv A hP hV]
  exact (Read(x)).symm.injective.comp (Subtype.val_injective.comp (Lin x).injective)

/-- Exact range of the original inclusion derivative in the standard
ambient tangent readout is the kernel of the literal Fréchet derivative
dν at that same zero point. -/
theorem facetZeroAmbientInclusion_mfderiv_range_eq_fderiv_ker (x : facetLevel A) :
    letI := Atlas
    ((Read(x)).toContinuousLinearMap.comp (J(x))).range =
      (fderiv ℝ (facetRestrictedMoment A) x.val).ker := by
  letI := Atlas
  rw [facetZeroAmbientInclusion_mfderiv_readout A hP hV,facetRestrictedMoment_fderiv]
  ext v
  change (∃ w : TangentSpace Iz x, (Lin x w).val = v) ↔ v ∈ facetLevelTangentKernel A x.val
  constructor
  · rintro ⟨w,rfl⟩
    exact (Lin x w).property
  · intro hv
    let w : facetLevelTangentKernel A x.val := ⟨v,hv⟩
    exact ⟨(Lin x).symm w,congrArg Subtype.val ((Lin x).apply_symm_apply w)⟩

#print axioms facetZeroAmbientInclusion_mfderiv_readout
#print axioms facetZeroAmbientInclusion_mfderiv_injective
#print axioms facetZeroAmbientInclusion_mfderiv_range_eq_fderiv_ker
end CannasHarness.Chapter29ActualFacetZeroInclusionKernelRange
