import CannasHarness.Chapter29ActualFacetLiveKernelJointAction

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
noncomputable section

open Set Function Topology
open scoped ContDiff Manifold
open CannasHarness.Chapter29ActualPrimitiveFacetPresentation
open CannasHarness.Chapter29ActualFacetPhaseQuotientTransport
open CannasHarness.Chapter29ActualFacetVertexActiveIndependence
open CannasHarness.Chapter29ActualFacetZeroNativeAtlas
open CannasHarness.Chapter29ActualFacetZeroModelDimension
open CannasHarness.Chapter29ActualFacetActiveIntegerReadouts
open CannasHarness.Chapter29ActualFacetVertexIntegralBasis
open CannasHarness.Chapter29ActualFacetKernelInactiveTorus
open CannasHarness.Chapter29ActualFacetSmoothSignedKernelFill
open CannasHarness.Chapter29ActualFacetKernelOriginalLieAtlas
open CannasHarness.Chapter29ActualFacetLiveKernelJointAction
open CannasHarness.Chapter29StandardCircleProductManifold

namespace RawActualFacetKernelLieAction
variable {K I : Type} [Fintype K] {P : Set ((K → ℝ) →L[ℝ] ℝ)}
  (A : ActualPrimitiveFacetPresentation K I P)
  (v : (K → ℝ) →L[ℝ] ℝ) (D : FacetVertexIntegralDual A v)
local notation "H" => (facetPhaseNormal A).ker
local notation "G" => (↥A.indices → Circle)
local notation "J₀" => facetPhysicalInactive A v
local notation "E₀" => CircleProductModel J₀
local notation "In" => 𝓘(ℝ,E₀)
local notation "Ig" => 𝓘(ℝ,CircleProductModel ↥A.indices)
local notation "Iz" => 𝓘(ℝ,facetZeroModel A)
local notation "KAtlas" => facetKernelNativeChartedSpace A v D
local notation "SStock" => standardCircleProductChartedSpace J₀
local notation "GStock" => standardCircleProductChartedSpace ↥A.indices
local notation "Z" => facetLevel A

theorem originalNormalMap :
    letI := GStock
    letI := standardCircleProductChartedSpace K
    ContMDiff Ig 𝓘(ℝ,CircleProductModel K) ∞ (facetPhaseNormal A : G → (K → Circle)) :=
  facetStockPhaseNormal_contMDiff A

theorem exactInverseReadout :
    letI := SStock
    letI := GStock
    ContMDiff In Ig ∞ (fun x : J₀ → Circle ↦ ((facetKernelInactiveTorusEquiv A v D).symm x).val) :=
  facetKernelSignedFill_contMDiff A v D

theorem originalKernelPreferredChart (g h : H) :
    letI := SStock
    letI := KAtlas
    chartAt E₀ g h = chartAt E₀
      (fun i : J₀ ↦ g.val i.val) (fun i : J₀ ↦ h.val i.val) :=
  facetKernelNative_chartAt A v D g h

theorem actualOriginalLieGroup :
    letI := KAtlas
    LieGroup In ∞ H :=
  facetKernelNative_lieGroup A v D

theorem actualOriginalGroupOperations :
    letI := KAtlas
    ContMDiff ((In).prod In) In ∞ (fun p : H × H ↦ p.1 * p.2) ∧
      ContMDiff In In ∞ (fun g : H ↦ g⁻¹) := by
  letI := KAtlas
  letI := facetKernelNative_lieGroup A v D
  exact ⟨contMDiff_mul In ∞,contMDiff_inv In ∞⟩

theorem actualLiteralInclusion :
    letI := KAtlas
    letI := GStock
    ContMDiff In Ig ∞ (Subtype.val : H → G) :=
  facetKernelNative_phaseInclusion_contMDiff A v D

theorem actualLiteralComplexPhase :
    letI := KAtlas
    ContMDiff In 𝓘(ℝ,↥A.indices → ℂ) ∞ (fun g : H ↦ fun i ↦ (g.val i : ℂ)) :=
  facetKernelNative_complexInclusion_contMDiff A v D

theorem actualJointOriginalAction (hP : IsCompact P) (hV : FacetVertexActiveIndependent A) :
    letI := KAtlas
    letI := facetZeroNativeChartedSpace A hP hV
    letI := facetKernelAction A
    ContMDiff ((In).prod Iz) Iz ∞ (fun p : H × Z ↦ p.1 • p.2) :=
  facetKernelActualJointRotation_contMDiff A hP hV v D

theorem actualJointFromOriginalZero (hP : IsCompact P) (hInt : FacetVertexActiveIntegerReadouts A)
    (z : Z) :
    let w := facetKernelExtremeVertexFromZero A hP z
    let e := facetVertexIntegralDual A w.val w.property (hInt w.val w.property)
    letI := facetKernelNativeChartedSpace A w.val e
    letI := facetZeroNativeChartedSpace A hP (facetVertex_realIndependent_of_integerReadouts A hInt)
    letI := facetKernelAction A
    ContMDiffSMul 𝓘(ℝ,CircleProductModel (facetPhysicalInactive A w.val)) Iz ∞ H Z :=
  facetKernelNativeContMDiffSMul_fromZero A hP hInt z

#print axioms originalNormalMap
#print axioms exactInverseReadout
#print axioms originalKernelPreferredChart
#print axioms actualOriginalLieGroup
#print axioms actualOriginalGroupOperations
#print axioms actualLiteralInclusion
#print axioms actualLiteralComplexPhase
#print axioms actualJointOriginalAction
#print axioms actualJointFromOriginalZero
end RawActualFacetKernelLieAction
