import CannasHarness.Chapter29ActualFacetStockTorusJointRotation

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
noncomputable section

open Set Function Topology
open scoped ContDiff Manifold
namespace RawActualFacetZeroStockPhaseSmooth
open CannasHarness.Chapter29ActualPrimitiveFacetPresentation
open CannasHarness.Chapter29ActualFacetPhaseQuotientTransport
open CannasHarness.Chapter29ActualFacetVertexActiveIndependence
open CannasHarness.Chapter29ActualFacetZeroModelDimension
open CannasHarness.Chapter29ActualFacetZeroNativeAtlas
open CannasHarness.Chapter29ActualFacetZeroPhaseParameters
open CannasHarness.Chapter29ActualFacetStockTorusJointRotation
open CannasHarness.Chapter29StandardCircleProductManifold

variable {K I : Type} [Fintype K] {P : Set ((K → ℝ) →L[ℝ] ℝ)}
  (A : ActualPrimitiveFacetPresentation K I P) (hP : IsCompact P) (hV : FacetVertexActiveIndependent A)

local notation "E" => (↥A.indices → ℂ)
local notation "G" => (↥A.indices → Circle)
local notation "Z" => facetLevel A
local notation "Ig" => 𝓘(ℝ, CircleProductModel ↥A.indices)
local notation "Iz" => 𝓘(ℝ, facetZeroModel A)
local notation "Atlas" => facetZeroNativeChartedSpace A hP hV
local notation "Stock" => standardCircleProductChartedSpace ↥A.indices

theorem raw_literal_stock_torus_atlas_is_native :
    letI := Stock
    IsManifold Ig ∞ G :=
  standardCircleProductIsManifold ↥A.indices

theorem raw_literal_full_stock_native_joint :
    letI := Stock
    letI := Atlas
    ContMDiff ((Ig).prod Iz) Iz ∞ (fun p : G × Z ↦ facetLevelRotation A p.1 p.2) :=
  facetStockTorusJointRotation_contMDiff A hP hV

theorem raw_literal_kernel_phase_family_no_atlas {F H N : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H] [TopologicalSpace N] [ChartedSpace H N]
    (J : ModelWithCorners ℝ F H) (g : N → (facetPhaseNormal A).ker)
    (hg : ContMDiff J 𝓘(ℝ,E) ∞ (fun p i ↦ ((g p).val i : ℂ))) :
    letI := Atlas
    ContMDiff (J.prod Iz) Iz ∞ (fun p : N × Z ↦ facetLevelRotation A (g p.1).val p.2) := by
  letI := Atlas
  have hfst : ContMDiff (J.prod Iz) J ∞ (Prod.fst : N × Z → N) := contMDiff_fst
  exact facetKernelRotation_contMDiff_of_smooth_phase_readout A hP hV (J.prod Iz)
    (g ∘ Prod.fst) Prod.snd (hg.comp hfst) contMDiff_snd

theorem raw_rotation_is_same_literal_ambient_product
    (p : G × Z) (i : ↥A.indices) :
    (facetLevelRotation A p.1 p.2).val i = (p.1 i : ℂ) * p.2.val i := rfl

#print axioms raw_literal_stock_torus_atlas_is_native
#print axioms raw_literal_full_stock_native_joint
#print axioms raw_literal_kernel_phase_family_no_atlas
#print axioms raw_rotation_is_same_literal_ambient_product
end RawActualFacetZeroStockPhaseSmooth
