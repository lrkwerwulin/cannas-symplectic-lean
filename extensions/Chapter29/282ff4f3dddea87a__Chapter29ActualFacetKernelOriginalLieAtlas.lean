import CannasHarness.Chapter29ActualFacetSmoothSignedKernelFill
import CannasHarness.Chapter29NativeKernelGroupTransport

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section

open Set Function Topology
open scoped ContDiff Manifold
namespace CannasHarness.Chapter29ActualFacetKernelOriginalLieAtlas
open CannasHarness.Chapter29ActualPrimitiveFacetPresentation
open CannasHarness.Chapter29ActualFacetPhaseQuotientTransport
open CannasHarness.Chapter29ActualFacetVertexIntegralBasis
open CannasHarness.Chapter29ActualFacetKernelInactiveTorus
open CannasHarness.Chapter29ActualFacetSmoothSignedKernelFill
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter29NativeHomeomorphicAtlas
open CannasHarness.Chapter29NativeKernelGroupTransport

variable {K I : Type} [Fintype K] {P : Set ((K → ℝ) →L[ℝ] ℝ)}
  (A : ActualPrimitiveFacetPresentation K I P)
  (v : (K → ℝ) →L[ℝ] ℝ)
  (D : FacetVertexIntegralDual A v)
local notation "H" => (facetPhaseNormal A).ker
local notation "G" => (↥A.indices → Circle)
local notation "J₀" => facetPhysicalInactive A v
local notation "T₀" => (J₀ → Circle)
local notation "E₀" => CircleProductModel J₀
local notation "In" => 𝓘(ℝ,E₀)
local notation "Ig" => 𝓘(ℝ,CircleProductModel ↥A.indices)
local notation "F₀" => facetKernelInactiveTorusEquiv A v D
local notation "SStock" => standardCircleProductChartedSpace J₀
local notation "GStock" => standardCircleProductChartedSpace ↥A.indices

/-- Pull back the exact inactive stock atlas along the genuine restriction
homeomorphism. The domain is the literal kernel subtype with its inherited
topology and its original group operations. -/
@[reducible]
def facetKernelNativeChartedSpace : ChartedSpace E₀ H :=
  nativeKernelGroupChartedSpace J₀ F₀

local notation "KAtlas" => facetKernelNativeChartedSpace A v D

include D in
theorem facetKernelNative_isManifold :
    letI := KAtlas
    IsManifold In ∞ H :=
  nativeKernelGroupIsManifold J₀ F₀

include D in
/-- Native joint multiplication and inversion, on the unchanged actual
subgroup, not transferred group operations on a new carrier. -/
theorem facetKernelNative_lieGroup :
    letI := KAtlas
    LieGroup In ∞ H :=
  nativeKernelGroupLieGroup J₀ F₀

/-- The actual restriction to inactive ambient phases and the original
signed fill are now a native diffeomorphism in the transported atlas. -/
def facetKernelNativeDiffeomorph :
    letI := SStock
    letI := KAtlas
    H ≃ₘ⟮In,In⟯ T₀ :=
  nativeKernelGroupDiffeomorph J₀ F₀

include D in
theorem facetKernelNativeDiffeomorph_apply (g : H) (i : J₀) :
    letI := SStock
    letI := KAtlas
    (facetKernelNativeDiffeomorph A v D) g i = g.val i.val :=
  rfl

include D in
/-- The actual preferred chart is the stock chart after literal
restriction, with no change to the original kernel topology. -/
theorem facetKernelNative_chartAt (g h : H) :
    letI := SStock
    letI := KAtlas
    chartAt E₀ g h = chartAt E₀ (F₀ g) (F₀ h) :=
  rfl

/-- The literal inclusion into the full native stock phase torus is
smooth because the true signed inverse fill is smooth there. -/
theorem facetKernelNative_phaseInclusion_contMDiff :
    letI := KAtlas
    letI := GStock
    ContMDiff In Ig ∞ (Subtype.val : H → G) := by
  letI := KAtlas
  letI := GStock
  letI := SStock
  have h := (facetKernelSignedFill_contMDiff A v D).comp (facetKernelNativeDiffeomorph A v D).contMDiff
  change ContMDiff In Ig ∞ (fun g : H ↦ ((F₀).symm (F₀ g)).val) at h
  simpa only [ContinuousMulEquiv.symm_apply_apply] using h

/-- The same intrinsic inclusion into the actual complex coordinates
used by the original diagonal rotation. -/
theorem facetKernelNative_complexInclusion_contMDiff :
    letI := KAtlas
    ContMDiff In 𝓘(ℝ,↥A.indices → ℂ) ∞ (fun g : H ↦ fun i ↦ (g.val i : ℂ)) := by
  letI := KAtlas
  letI := GStock
  exact (standardCircleProduct_complex_coe_contMDiff ↥A.indices).comp
    (facetKernelNative_phaseInclusion_contMDiff A v D)

#print axioms facetKernelNative_isManifold
#print axioms facetKernelNative_lieGroup
#print axioms facetKernelNativeDiffeomorph
#print axioms facetKernelNativeDiffeomorph_apply
#print axioms facetKernelNative_chartAt
#print axioms facetKernelNative_phaseInclusion_contMDiff
#print axioms facetKernelNative_complexInclusion_contMDiff
end CannasHarness.Chapter29ActualFacetKernelOriginalLieAtlas
