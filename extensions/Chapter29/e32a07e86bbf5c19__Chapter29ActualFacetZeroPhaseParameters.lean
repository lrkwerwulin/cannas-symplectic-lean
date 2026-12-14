import CannasHarness.Chapter29ActualFacetZeroSmoothCorestriction
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.ContMDiff.Constructions

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
noncomputable section

open Set Function Topology
open scoped ContDiff Manifold
namespace CannasHarness.Chapter29ActualFacetZeroPhaseParameters
open CannasHarness.Chapter29ActualPrimitiveFacetPresentation
open CannasHarness.Chapter29ActualFacetPhaseQuotientTransport
open CannasHarness.Chapter29ActualFacetVertexActiveIndependence
open CannasHarness.Chapter29ActualFacetZeroModelDimension
open CannasHarness.Chapter29ActualFacetZeroNativeAtlas
open CannasHarness.Chapter29ActualFacetZeroSmoothInclusion
open CannasHarness.Chapter29ActualFacetZeroSmoothCorestriction

variable {K I : Type} [Fintype K] {P : Set ((K → ℝ) →L[ℝ] ℝ)}
  (A : ActualPrimitiveFacetPresentation K I P)
  (hP : IsCompact P) (hV : FacetVertexActiveIndependent A)

local notation "E" => (↥A.indices → ℂ)
local notation "G" => (↥A.indices → Circle)
local notation "Z" => facetLevel A
local notation "Iz" => 𝓘(ℝ, facetZeroModel A)
local notation "Ia" => 𝓘(ℝ, E)
local notation "Atlas" => facetZeroNativeChartedSpace A hP hV
local notation "Incl" => facetZeroAmbientInclusion A

variable {F H N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H]
  [TopologicalSpace N] [ChartedSpace H N] (J : ModelWithCorners ℝ F H)

/-- Smoothly varying actual phase coordinates and actual original
level points give a smooth rotated level point. This uses the exact
native atlas on the target and no atlas on a phase subgroup. -/
theorem facetLevelRotation_contMDiff_of_smooth_phase_readout
    (g : N → G) (z : N → Z)
    (hg : ContMDiff J Ia ∞ (fun p i ↦ (g p i : ℂ))) :
    letI := Atlas
    ContMDiff J Iz ∞ z → ContMDiff J Iz ∞ (fun p ↦ facetLevelRotation A (g p) (z p)) := by
  letI := Atlas
  intro hz
  have hMul : ContDiff ℝ ∞ (fun p : E × E ↦ p.1 * p.2) := contDiff_fst.mul contDiff_snd
  have hZ := (facetZeroAmbientInclusion_contMDiff A hP hV).comp hz
  apply (facetZero_contMDiff_iff_ambient A hP hV J (fun p ↦ facetLevelRotation A (g p) (z p))).mpr
  exact hMul.contMDiff.comp (hg.prodMk_space hZ)

/-- The same smooth parameter criterion for actual monomial-kernel
valued maps, without assuming a manifold structure of that kernel.
Only the actual coordinate readout of the given parameter map must
already be smooth. -/
theorem facetKernelRotation_contMDiff_of_smooth_phase_readout
    (g : N → (facetPhaseNormal A).ker) (z : N → Z)
    (hg : ContMDiff J Ia ∞ (fun p i ↦ ((g p).val i : ℂ))) :
    letI := Atlas
    ContMDiff J Iz ∞ z → ContMDiff J Iz ∞ (fun p ↦ facetLevelRotation A (g p).val (z p)) :=
  facetLevelRotation_contMDiff_of_smooth_phase_readout A hP hV J (fun p ↦ (g p).val) z hg

#print axioms facetLevelRotation_contMDiff_of_smooth_phase_readout
#print axioms facetKernelRotation_contMDiff_of_smooth_phase_readout
end CannasHarness.Chapter29ActualFacetZeroPhaseParameters
