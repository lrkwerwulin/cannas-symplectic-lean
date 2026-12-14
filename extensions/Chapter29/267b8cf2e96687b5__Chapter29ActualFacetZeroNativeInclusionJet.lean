import CannasHarness.Chapter29ActualFacetZeroSmoothInclusion
import Mathlib.Geometry.Manifold.MFDeriv.Basic

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
noncomputable section

open Set Function Topology
open scoped ContDiff Manifold
namespace CannasHarness.Chapter29ActualFacetZeroNativeInclusionJet
open CannasHarness.Chapter29ActualPrimitiveFacetPresentation
open CannasHarness.Chapter29ActualFacetPhaseQuotientTransport
open CannasHarness.Chapter29ActualFacetNativeZeroJet
open CannasHarness.Chapter29ActualFacetVertexActiveIndependence
open CannasHarness.Chapter29ActualFacetAllZeroSliceCharts
open CannasHarness.Chapter29ActualFacetZeroModelDimension
open CannasHarness.Chapter29ActualFacetZeroFixedModelCharts
open CannasHarness.Chapter29ActualFacetZeroNativeAtlas
open CannasHarness.Chapter29ActualFacetZeroSmoothInclusion

variable {K I : Type} [Fintype K] {P : Set ((K → ℝ) →L[ℝ] ℝ)}
  (A : ActualPrimitiveFacetPresentation K I P)
  (hP : IsCompact P) (hV : FacetVertexActiveIndependent A)

local notation "Eamb" => (↥A.indices → ℂ)
local notation "H" => facetZeroModel A
local notation "Iz" => 𝓘(ℝ, H)
local notation "Ia" => 𝓘(ℝ, Eamb)
local notation "Atlas" => facetZeroNativeChartedSpace A hP hV
local notation "Zc" => facetAllZeroSliceChart A hP hV
local notation "Chart" => facetZeroFixedModelChart A hP hV
local notation "Coord" => facetZeroModelEquiv A hP hV
local notation "Read(" p ")" => NormedSpace.fromTangentSpace (𝕜:=ℝ) (facetZeroAmbientInclusion A p)

set_option backward.isDefEq.respectTransparency false in
/-- Reinterpret the derived inverse model equivalence as a genuine
continuous linear map from the native tangent space to the actual
ambient derivative kernel. The underlying preferred chart is the
already installed atlas chart at x. -/
def facetZeroNativeTangentEquiv (x : facetLevel A) :
    letI := Atlas
    TangentSpace Iz x ≃L[ℝ] facetLevelTangentKernel A x.val := by
  letI := Atlas
  change H ≃L[ℝ] facetLevelTangentKernel A x.val
  exact (Coord x).symm

/-- The actual inclusion in its preferred chart has the exact
native linearization: inverse kernel coordinates followed by inclusion. -/
theorem facetZeroFixedChartAmbientInv_hasFDerivAt_center (x : facetLevel A) :
    HasFDerivAt (fun u ↦ ((Chart x).symm u).val)
      ((facetLevelTangentKernel A x.val).subtypeL.comp (Coord x).symm.toContinuousLinearMap) 0 := by
  have h : HasFDerivAt (fun v ↦ ((Zc x).symm v).val) (facetLevelTangentKernel A x.val).subtypeL
      ((Coord x).symm (0 : H)) := by
    rw [map_zero]
    exact facetAllZeroSliceChart_ambientInclusion_jet A hP hV x
  exact h.comp (0 : H) ((Coord x).symm.toContinuousLinearMap.hasFDerivAt (x:=0))

/-- Native tangent-to-tangent derivative, expressed using the standard
real ambient tangent identification and the actual derivative kernel. -/
def facetZeroNativeInclusionJet (x : facetLevel A) :
    letI := Atlas
    TangentSpace Iz x →L[ℝ] TangentSpace Ia (facetZeroAmbientInclusion A x) := by
  letI := Atlas
  exact (Read(x)).symm.toContinuousLinearMap.comp
    ((facetLevelTangentKernel A x.val).subtypeL.comp
      (facetZeroNativeTangentEquiv A hP hV x).toContinuousLinearMap)

theorem facetZeroNativeInclusionJet_readout (x : facetLevel A) :
    letI := Atlas
    (Read(x)).toContinuousLinearMap.comp (facetZeroNativeInclusionJet A hP hV x) =
      (facetLevelTangentKernel A x.val).subtypeL.comp
        (facetZeroNativeTangentEquiv A hP hV x).toContinuousLinearMap := by
  letI := Atlas
  apply ContinuousLinearMap.ext
  intro v
  exact (Read(x)).apply_symm_apply ((facetZeroNativeTangentEquiv A hP hV x v).val)

set_option backward.isDefEq.respectTransparency false in
/-- This is the true native derivative of the original ambient
inclusion, not a map constructed on a substitute tangent space. -/
theorem facetZeroAmbientInclusion_hasMFDerivAt (x : facetLevel A) :
    letI := Atlas
    HasMFDerivAt Iz Ia (facetZeroAmbientInclusion A) x (facetZeroNativeInclusionJet A hP hV x) := by
  letI := Atlas
  refine ⟨(facetZeroAmbientInclusion_continuous A).continuousAt,?_⟩
  rw [facetZeroAmbientInclusion_written A hP hV,facetZeroNative_extChartAt_center A hP hV]
  exact (facetZeroFixedChartAmbientInv_hasFDerivAt_center A hP hV x).hasFDerivWithinAt

theorem facetZeroAmbientInclusion_mfderiv (x : facetLevel A) :
    letI := Atlas
    mfderiv Iz Ia (facetZeroAmbientInclusion A) x = facetZeroNativeInclusionJet A hP hV x := by
  letI := Atlas
  exact (facetZeroAmbientInclusion_hasMFDerivAt A hP hV x).mfderiv

#print axioms facetZeroNativeTangentEquiv
#print axioms facetZeroFixedChartAmbientInv_hasFDerivAt_center
#print axioms facetZeroNativeInclusionJet_readout
#print axioms facetZeroAmbientInclusion_hasMFDerivAt
#print axioms facetZeroAmbientInclusion_mfderiv
end CannasHarness.Chapter29ActualFacetZeroNativeInclusionJet
