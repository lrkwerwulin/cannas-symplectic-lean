import CannasHarness.Chapter29ActualFacetKernelOriginalLieAtlas
import CannasHarness.Chapter29ActualFacetStockTorusJointRotation
import Mathlib.Geometry.Manifold.Algebra.SMul

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
noncomputable section

open Set Function Topology
open scoped Manifold ContDiff
namespace CannasHarness.Chapter29ActualFacetLiveKernelJointAction
open CannasHarness.Chapter29ActualPrimitiveFacetPresentation
open CannasHarness.Chapter29ActualFacetPhaseQuotientTransport
open CannasHarness.Chapter29ActualFacetVertexActiveIndependence
open CannasHarness.Chapter29ActualFacetZeroPhysicalReadout
open CannasHarness.Chapter29ActualFacetZeroModelDimension
open CannasHarness.Chapter29ActualFacetZeroNativeAtlas
open CannasHarness.Chapter29ActualFacetActiveIntegerReadouts
open CannasHarness.Chapter29ActualFacetVertexIntegralBasis
open CannasHarness.Chapter29ActualFacetKernelInactiveTorus
open CannasHarness.Chapter29ActualFacetKernelOriginalLieAtlas
open CannasHarness.Chapter29ActualFacetStockTorusJointRotation
open CannasHarness.Chapter29StandardCircleProductManifold

variable {K I : Type} [Fintype K] {P : Set ((K → ℝ) →L[ℝ] ℝ)}
  (A : ActualPrimitiveFacetPresentation K I P)
  (hP : IsCompact P)
local notation "H" => (facetPhaseNormal A).ker
local notation "G" => (↥A.indices → Circle)
local notation "Z" => facetLevel A
local notation "Iz" => 𝓘(ℝ,facetZeroModel A)
local notation "Ig" => 𝓘(ℝ,CircleProductModel ↥A.indices)

section GivenVertex
variable (hV : FacetVertexActiveIndependent A)
  (v : (K → ℝ) →L[ℝ] ℝ) (D : FacetVertexIntegralDual A v)
local notation "In" => 𝓘(ℝ,CircleProductModel (facetPhysicalInactive A v))
local notation "KAtlas" => facetKernelNativeChartedSpace A v D
local notation "ZAtlas" => facetZeroNativeChartedSpace A hP hV
local notation "GStock" => standardCircleProductChartedSpace ↥A.indices

/-- True joint smoothness in the original kernel AND the unchanged
original zero-level variable, with the exact already-constructed atlases. -/
theorem facetKernelActualJointRotation_contMDiff :
    letI := KAtlas
    letI := ZAtlas
    ContMDiff ((In).prod Iz) Iz ∞ (fun p : H × Z ↦ facetLevelRotation A p.1.val p.2) := by
  letI := KAtlas
  letI := ZAtlas
  letI := GStock
  have hf : ContMDiff ((In).prod Iz) In ∞ (Prod.fst : H × Z → H) := contMDiff_fst
  have hi := (facetKernelNative_phaseInclusion_contMDiff A v D).comp hf
  have hpair : ContMDiff ((In).prod Iz) ((Ig).prod Iz) ∞
      (fun p : H × Z ↦ (p.1.val,p.2)) :=
    hi.prodMk contMDiff_snd
  exact (facetStockTorusJointRotation_contMDiff A hP hV).comp hpair

/-- Native ContMDiffSMul for the literal preexisting MulAction on its
same zero-level subtype. This is not a pointwise-in-the-group assertion. -/
theorem facetKernelNativeContMDiffSMul :
    letI := KAtlas
    letI := ZAtlas
    letI := facetKernelAction A
    ContMDiffSMul In Iz ∞ H Z := by
  letI := KAtlas
  letI := ZAtlas
  letI := facetKernelAction A
  exact ⟨facetKernelActualJointRotation_contMDiff A hP hV v D⟩
end GivenVertex

/-- A genuine original zero-level point gives a physical point of the
same P, and thus an actual extreme vertex in its smallest active face. -/
def facetKernelExtremeVertexFromZero (z : Z) : {v // v ∈ P.extremePoints ℝ} := by
  let q := facetPhysicalMomentAtZero A z
  have hq : q ∈ P := (facetPhysicalMomentAtZero_graph A z).1
  let h := facetActualActiveEmbedding_to_original_vertex A hP q hq
  exact ⟨h.choose,h.choose_spec.1⟩

/-- An original attained zero and the simultaneous integer readouts at
all actual vertices are enough. The selected vertex, square dual,
normalizers and real regularity input are derived inside this entry. -/
theorem facetKernelNativeContMDiffSMul_fromZero
    (hInt : FacetVertexActiveIntegerReadouts A) (z : Z) :
    let v := facetKernelExtremeVertexFromZero A hP z
    let D := facetVertexIntegralDual A v.val v.property (hInt v.val v.property)
    letI := facetKernelNativeChartedSpace A v.val D
    letI := facetZeroNativeChartedSpace A hP (facetVertex_realIndependent_of_integerReadouts A hInt)
    letI := facetKernelAction A
    ContMDiffSMul 𝓘(ℝ,CircleProductModel (facetPhysicalInactive A v.val)) Iz ∞ H Z := by
  let v := facetKernelExtremeVertexFromZero A hP z
  exact facetKernelNativeContMDiffSMul A hP (facetVertex_realIndependent_of_integerReadouts A hInt)
    v.val (facetVertexIntegralDual A v.val v.property (hInt v.val v.property))

#print axioms facetKernelActualJointRotation_contMDiff
#print axioms facetKernelNativeContMDiffSMul
#print axioms facetKernelExtremeVertexFromZero
#print axioms facetKernelNativeContMDiffSMul_fromZero
end CannasHarness.Chapter29ActualFacetLiveKernelJointAction
