import CannasHarness.Chapter29ActualFacetZeroPhaseParameters
import CannasHarness.Chapter29StandardCircleProductManifold

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
noncomputable section

open Set Function Topology
open scoped ContDiff Manifold
namespace CannasHarness.Chapter29ActualFacetStockTorusJointRotation
open CannasHarness.Chapter29ActualPrimitiveFacetPresentation
open CannasHarness.Chapter29ActualFacetPhaseQuotientTransport
open CannasHarness.Chapter29ActualFacetVertexActiveIndependence
open CannasHarness.Chapter29ActualFacetZeroModelDimension
open CannasHarness.Chapter29ActualFacetZeroNativeAtlas
open CannasHarness.Chapter29ActualFacetZeroPhaseParameters
open CannasHarness.Chapter29StandardCircleProductManifold

variable {K I : Type} [Fintype K] {P : Set ((K → ℝ) →L[ℝ] ℝ)}
  (A : ActualPrimitiveFacetPresentation K I P)
  (hP : IsCompact P) (hV : FacetVertexActiveIndependent A)

local notation "E" => (↥A.indices → ℂ)
local notation "G" => (↥A.indices → Circle)
local notation "Z" => facetLevel A
local notation "Ig" => 𝓘(ℝ, CircleProductModel ↥A.indices)
local notation "Iz" => 𝓘(ℝ, facetZeroModel A)
local notation "Atlas" => facetZeroNativeChartedSpace A hP hV
local notation "Stock" => standardCircleProductChartedSpace ↥A.indices

/-- Genuine jointly native C∞ rotation in the full actual coordinate
Circle-product variable and the same actual zero-level variable, on
the exact stock torus atlas. This is not an installed atlas on the
monomial kernel. -/
theorem facetStockTorusJointRotation_contMDiff :
    letI := Stock
    letI := Atlas
    ContMDiff ((Ig).prod Iz) Iz ∞ (fun p : G × Z ↦ facetLevelRotation A p.1 p.2) := by
  letI := Stock
  letI := Atlas
  have hfst : ContMDiff ((Ig).prod Iz) Ig ∞ (Prod.fst : G × Z → G) := contMDiff_fst
  have hg := (standardCircleProduct_complex_coe_contMDiff ↥A.indices).comp hfst
  exact facetLevelRotation_contMDiff_of_smooth_phase_readout A hP hV ((Ig).prod Iz)
    Prod.fst Prod.snd hg contMDiff_snd

#print axioms facetStockTorusJointRotation_contMDiff
end CannasHarness.Chapter29ActualFacetStockTorusJointRotation
