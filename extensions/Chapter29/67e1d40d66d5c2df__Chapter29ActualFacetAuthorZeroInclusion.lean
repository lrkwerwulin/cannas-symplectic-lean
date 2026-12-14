import CannasHarness.Chapter29ActualFacetAuthorZeroMomentJet
import CannasHarness.Chapter29ActualFacetAuthorZeroAtlas
import CannasHarness.Chapter29ActualFacetZeroNativeInclusionJet

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
noncomputable section

open Set Function Topology
open scoped ContDiff Manifold
namespace CannasHarness.Chapter29ActualFacetAuthorZeroInclusion
open CannasHarness.Chapter29ActualPrimitiveFacetPresentation
open CannasHarness.Chapter29ActualFacetAuthorLinearDilation
open CannasHarness.Chapter29ActualFacetAuthorLevelDilation
open CannasHarness.Chapter29ActualFacetPhaseQuotientTransport
open CannasHarness.Chapter29ActualFacetNativeRestrictedMoment
open CannasHarness.Chapter29ActualFacetNativeZeroJet
open CannasHarness.Chapter29ActualFacetAuthorZeroMomentJet
open CannasHarness.Chapter29ActualFacetAuthorZeroAtlas
open CannasHarness.Chapter29ActualFacetVertexActiveIndependence
open CannasHarness.Chapter29ActualFacetZeroModelDimension
open CannasHarness.Chapter29ActualFacetZeroFixedModelCharts
open CannasHarness.Chapter29ActualFacetZeroNativeAtlas
open CannasHarness.Chapter29ActualFacetZeroSmoothInclusion
open CannasHarness.Chapter29ActualFacetZeroNativeInclusionJet

variable {K I : Type} [Fintype K] {P : Set ((K → ℝ) →L[ℝ] ℝ)}
  (A : ActualPrimitiveFacetPresentation K I P)
local instance facetAuthorInclTargetNorm (B : ActualPrimitiveFacetPresentation K I P) :
    NormedAddCommGroup (facetRestrictedMomentTarget B) := inferInstance
local instance facetAuthorInclTargetSpace (B : ActualPrimitiveFacetPresentation K I P) :
    NormedSpace ℝ (facetRestrictedMomentTarget B) := inferInstance
local notation "EA" => (↥A.indices → ℂ)
local notation "EM" => facetZeroModel A
local notation "IA" => 𝓘(ℝ,EA)
local notation "IM" => 𝓘(ℝ,EM)
local notation "D" => facetAuthorDilation A
local notation "W" => facetAuthorLevel A
local notation "Z" => facetLevel A
local notation "L" => facetAuthorLevelHomeomorph A
local notation "KW" => facetAuthorZeroTangentKernel A

/-- The original subtype inclusion in literal author coordinates. -/
def facetAuthorZeroAmbientInclusion : W → EA := Subtype.val
local notation "IW" => facetAuthorZeroAmbientInclusion A
local notation "IZ" => facetZeroAmbientInclusion A

theorem facetAuthorZeroAmbientInclusion_closedEmbedding : IsClosedEmbedding IW := by
  have h : {w : EA | facetAuthorAffineKernelLevel A w} =
      facetAuthorRestrictedMoment A ⁻¹' ({0} : Set (facetRestrictedMomentTarget A)) := by
    ext x
    exact (facetAuthorRestrictedMoment_zero_iff A x).symm
  have hs : IsClosed {w : EA | facetAuthorAffineKernelLevel A w} := by
    rw [h]
    exact isClosed_singleton.preimage (facetAuthorRestrictedMoment_contDiff A).continuous
  exact hs.isClosedEmbedding_subtypeVal

theorem facetAuthorZeroAmbientInclusion_eq_composition :
    IW = ((D).symm : EA → EA) ∘ IZ ∘ (L : W → Z) := by
  funext w
  exact ((D).symm_apply_apply w.val).symm

variable (hP : IsCompact P) (hV : FacetVertexActiveIndependent A)
local notation "ZA" => facetZeroNativeChartedSpace A hP hV
local notation "WA" => facetAuthorZeroChartedSpace A hP hV
local notation "WC" => facetAuthorZeroFixedChart A hP hV
local notation "ZC" => facetZeroFixedModelChart A hP hV
local notation "Coord" => facetZeroModelEquiv A hP hV
local notation "Read(" w ")" => NormedSpace.fromTangentSpace (𝕜:=ℝ) (IW w)

theorem facetAuthorZeroAmbientInclusion_contMDiff :
    letI := WA
    ContMDiff IM IA ∞ IW := by
  letI := WA
  letI := ZA
  have h := (D).symm.toContinuousLinearMap.contDiff.contMDiff.comp
    ((facetZeroAmbientInclusion_contMDiff A hP hV).comp
      (facetAuthorZeroDiffeomorph A hP hV).contMDiff)
  rw [facetAuthorZeroAmbientInclusion_eq_composition]
  exact h

theorem facetAuthorZero_extChartAt (w : W) :
    letI := WA
    extChartAt IM w = (WC w).toPartialEquiv := by
  letI := WA
  change (WC w).toPartialEquiv.trans ((IM).toPartialEquiv) = (WC w).toPartialEquiv
  rw [modelWithCornersSelf_partialEquiv,PartialEquiv.trans_refl]

theorem facetAuthorZeroAmbientInclusion_written (w : W) :
    letI := WA
    writtenInExtChartAt IM IA w IW = fun u ↦ ((WC w).symm u).val := by
  letI := WA
  rw [writtenInExtChartAt,extChartAt_model_space_eq_id,facetAuthorZero_extChartAt A hP hV]
  rfl

theorem facetAuthorZero_extChartAt_center (w : W) :
    letI := WA
    extChartAt IM w w = 0 := by
  letI := WA
  rw [facetAuthorZero_extChartAt A hP hV]
  exact (facetAuthorZeroFixedChart_center A hP hV w).2

/-- The coordinate tangent equivalence is the actual old chart tangent
followed by inverse linear dilation restricted to the actual new kernel. -/
def facetAuthorZeroModelTangentEquiv (w : W) : EM ≃L[ℝ] KW w.val :=
  ((Coord (L w)).symm).trans (facetAuthorKernelDilation A w.val).symm
local notation "EL" => facetAuthorZeroModelTangentEquiv A hP hV

theorem facetAuthorZeroModelTangentEquiv_val (w : W) (u : EM) :
    (EL w u).val = (D).symm ((Coord (L w)).symm u).val :=
  facetAuthorKernelDilation_symm_apply A w.val ((Coord (L w)).symm u)

theorem facetAuthorZeroFixedChartSymm_hasFDerivAt_center (w : W) :
    HasFDerivAt (fun u ↦ ((WC w).symm u).val)
      ((KW w.val).subtypeL.comp (EL w).toContinuousLinearMap) 0 := by
  have h := (D).symm.toContinuousLinearMap.hasFDerivAt.comp (0 : EM)
    (facetZeroFixedChartAmbientInv_hasFDerivAt_center A hP hV (L w))
  have he : (D).symm.toContinuousLinearMap.comp
      ((facetLevelTangentKernel A (L w).val).subtypeL.comp
        (Coord (L w)).symm.toContinuousLinearMap) =
      (KW w.val).subtypeL.comp (EL w).toContinuousLinearMap := by
    apply ContinuousLinearMap.ext
    intro u
    exact (facetAuthorZeroModelTangentEquiv_val A hP hV w u).symm
  rw [he] at h
  exact h

def facetAuthorZeroNativeTangentEquiv (w : W) :
    letI := WA
    TangentSpace IM w ≃L[ℝ] KW w.val :=
  EL w
local notation "NT" => facetAuthorZeroNativeTangentEquiv A hP hV

def facetAuthorZeroNativeInclusionJet (w : W) :
    letI := WA
    TangentSpace IM w →L[ℝ] TangentSpace IA (IW w) := by
  letI := WA
  exact (Read(w)).symm.toContinuousLinearMap.comp
    ((KW w.val).subtypeL.comp (NT w).toContinuousLinearMap)
local notation "J" => facetAuthorZeroNativeInclusionJet A hP hV

theorem facetAuthorZeroAmbientInclusion_hasMFDerivAt (w : W) :
    letI := WA
    HasMFDerivAt IM IA IW w (J w) := by
  letI := WA
  refine ⟨continuous_subtype_val.continuousAt,?_⟩
  rw [facetAuthorZeroAmbientInclusion_written A hP hV,facetAuthorZero_extChartAt_center A hP hV]
  exact (facetAuthorZeroFixedChartSymm_hasFDerivAt_center A hP hV w).hasFDerivWithinAt

theorem facetAuthorZeroAmbientInclusion_mfderiv (w : W) :
    letI := WA
    mfderiv IM IA IW w = J w := by
  letI := WA
  exact (facetAuthorZeroAmbientInclusion_hasMFDerivAt A hP hV w).mfderiv

theorem facetAuthorZeroAmbientInclusion_mfderiv_readout (w : W) :
    letI := WA
    (Read(w)).toContinuousLinearMap.comp (mfderiv IM IA IW w) =
      (KW w.val).subtypeL.comp (NT w).toContinuousLinearMap := by
  letI := WA
  rw [facetAuthorZeroAmbientInclusion_mfderiv A hP hV]
  apply ContinuousLinearMap.ext
  intro u
  exact (Read(w)).apply_symm_apply (NT w u).val

#print axioms facetAuthorZeroAmbientInclusion_closedEmbedding
#print axioms facetAuthorZeroAmbientInclusion_eq_composition
#print axioms facetAuthorZeroAmbientInclusion_contMDiff
#print axioms facetAuthorZero_extChartAt
#print axioms facetAuthorZeroAmbientInclusion_written
#print axioms facetAuthorZero_extChartAt_center
#print axioms facetAuthorZeroModelTangentEquiv_val
#print axioms facetAuthorZeroFixedChartSymm_hasFDerivAt_center
#print axioms facetAuthorZeroNativeTangentEquiv
#print axioms facetAuthorZeroAmbientInclusion_hasMFDerivAt
#print axioms facetAuthorZeroAmbientInclusion_mfderiv
#print axioms facetAuthorZeroAmbientInclusion_mfderiv_readout
end CannasHarness.Chapter29ActualFacetAuthorZeroInclusion
