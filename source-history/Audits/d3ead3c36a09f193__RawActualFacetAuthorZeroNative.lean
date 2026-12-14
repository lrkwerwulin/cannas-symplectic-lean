import CannasHarness.Chapter29ActualFacetAuthorZeroKernelRange

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
noncomputable section

open Set Function Topology
open scoped BigOperators ContDiff Manifold
namespace RawActualFacetAuthorZeroNative
open CannasHarness.Chapter29ActualPrimitiveFacetPresentation
open CannasHarness.Chapter29ActualFacetAuthorLinearDilation
open CannasHarness.Chapter29ActualFacetAuthorLevelDilation
open CannasHarness.Chapter29ActualFacetAuthorZeroMomentJet
open CannasHarness.Chapter29ActualFacetAuthorZeroAtlas
open CannasHarness.Chapter29ActualFacetAuthorZeroInclusion
open CannasHarness.Chapter29ActualFacetAuthorZeroKernelRange
open CannasHarness.Chapter29ActualFacetCoordinateLinearTransport
open CannasHarness.Chapter29ActualFacetNativeRestrictedMoment
open CannasHarness.Chapter29ActualFacetVertexActiveIndependence
open CannasHarness.Chapter29ActualFacetZeroModelDimension
open CannasHarness.Chapter29ActualFacetZeroFixedModelCharts
open CannasHarness.Chapter29ActualFacetZeroNativeAtlas

variable {K I : Type} [Fintype K] {P : Set ((K → ℝ) →L[ℝ] ℝ)}
  (A : ActualPrimitiveFacetPresentation K I P)
  (hP : IsCompact P) (hV : FacetVertexActiveIndependent A)
local instance rawAuthorTargetNorm (B : ActualPrimitiveFacetPresentation K I P) :
    NormedAddCommGroup (facetRestrictedMomentTarget B) := inferInstance
local instance rawAuthorTargetSpace (B : ActualPrimitiveFacetPresentation K I P) :
    NormedSpace ℝ (facetRestrictedMomentTarget B) := inferInstance
local notation "EA" => (↥A.indices → ℂ)
local notation "EM" => facetZeroModel A
local notation "IA" => 𝓘(ℝ,EA)
local notation "IM" => 𝓘(ℝ,EM)
local notation "N" => facetNormalKernel A
local notation "νw" => facetAuthorRestrictedMoment A
local notation "W" => facetAuthorLevel A
local notation "L" => facetAuthorLevelHomeomorph A
local notation "WC" => facetAuthorZeroFixedChart A hP hV
local notation "ZC" => facetZeroFixedModelChart A hP hV
local notation "WA" => facetAuthorZeroChartedSpace A hP hV
local notation "ZA" => facetZeroNativeChartedSpace A hP hV
local notation "IVal" => (Subtype.val : W → EA)

theorem raw_author_original_restricted_value (w : EA) (a : N) :
    νw w a = ∑ i, a.val i * (A.bounds i.val - Real.pi * Complex.normSq (w i)) :=
  facetAuthorRestrictedMoment_value A w a

theorem raw_author_original_fderiv_exact_sign (w u : EA) (a : N) :
    fderiv ℝ νw w u a =
      -((2 * Real.pi) * ∑ i, a.val i * ((w i).re * (u i).re + (w i).im * (u i).im)) := by
  rw [facetAuthorRestrictedMoment_fderiv,facetAuthorRestrictedMomentJet_value]

theorem raw_author_literal_zero_is_native_zero (w : EA) :
    νw w = 0 ↔ ∀ a : ↥A.indices → ℝ, facetRealNormal A a = 0 →
      (∑ i, a i * (A.bounds i.val - Real.pi * Complex.normSq (w i))) = 0 :=
  facetAuthorRestrictedMoment_zero_iff A w

include hP hV in
theorem raw_author_actual_zero_is_regular (w : W) :
    Surjective (fderiv ℝ νw w.val) :=
  facetAuthorRestrictedMoment_fderiv_onto A hP hV w

theorem raw_author_true_fixed_chart_inverse_coordinate (w : W) (u : EM) (i : ↥A.indices) :
    ((WC w).symm u).val i =
      (((Real.sqrt (2 * Real.pi))⁻¹ : ℝ) : ℂ) * ((ZC (L w)).symm u).val i :=
  (facetAuthorZeroFixedChart_symm_eval A hP hV w u i).trans Complex.real_smul

theorem raw_author_native_unchanged_subtype_manifold :
    letI := WA
    IsManifold IM ∞ W :=
  facetAuthorZero_isManifold A hP hV

theorem raw_author_native_diffeomorphism_is_actual_scaling (w : W) (i : ↥A.indices) :
    letI := WA
    letI := ZA
    (facetAuthorZeroDiffeomorph A hP hV w).val i = ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) * w.val i :=
  (facetAuthorDilation_apply A w.val i).trans Complex.real_smul

theorem raw_author_literal_val_is_closed_embedding : IsClosedEmbedding IVal :=
  facetAuthorZeroAmbientInclusion_closedEmbedding A

theorem raw_author_literal_val_is_smooth :
    letI := WA
    ContMDiff IM IA ∞ IVal :=
  facetAuthorZeroAmbientInclusion_contMDiff A hP hV

theorem raw_author_literal_val_mfderiv_injective (w : W) :
    letI := WA
    Injective (mfderiv IM IA IVal w) :=
  facetAuthorZeroAmbientInclusion_mfderiv_injective A hP hV w

theorem raw_author_literal_val_mfderiv_exact_kernel (w : W) :
    letI := WA
    ((NormedSpace.fromTangentSpace (𝕜:=ℝ) w.val).toContinuousLinearMap.comp (mfderiv IM IA IVal w)).range =
      (fderiv ℝ νw w.val).ker :=
  facetAuthorZeroAmbientInclusion_range_eq_fderiv_ker A hP hV w

#print axioms raw_author_original_restricted_value
#print axioms raw_author_original_fderiv_exact_sign
#print axioms raw_author_literal_zero_is_native_zero
#print axioms raw_author_actual_zero_is_regular
#print axioms raw_author_true_fixed_chart_inverse_coordinate
#print axioms raw_author_native_unchanged_subtype_manifold
#print axioms raw_author_native_diffeomorphism_is_actual_scaling
#print axioms raw_author_literal_val_is_closed_embedding
#print axioms raw_author_literal_val_is_smooth
#print axioms raw_author_literal_val_mfderiv_injective
#print axioms raw_author_literal_val_mfderiv_exact_kernel
end RawActualFacetAuthorZeroNative
