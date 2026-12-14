import CannasHarness.Chapter29ActualFacetZeroKernelPhaseDiffeomorph
import CannasHarness.Chapter29ActualFacetZeroNativeInclusionJet
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
noncomputable section

open Set Function Topology
open scoped ContDiff Manifold
namespace CannasHarness.Chapter29ActualFacetZeroKernelPhaseNativeJet
open CannasHarness.Chapter29ActualPrimitiveFacetPresentation
open CannasHarness.Chapter29ActualFacetCoordinateLinearTransport
open CannasHarness.Chapter29ActualFacetPhaseQuotientTransport
open CannasHarness.Chapter29ActualFacetNativePhaseTangent
open CannasHarness.Chapter29ActualFacetVertexActiveIndependence
open CannasHarness.Chapter29ActualFacetZeroModelDimension
open CannasHarness.Chapter29ActualFacetZeroNativeAtlas
open CannasHarness.Chapter29ActualFacetZeroSmoothInclusion
open CannasHarness.Chapter29ActualFacetZeroNativeInclusionJet
open CannasHarness.Chapter29ActualFacetZeroKernelPhaseDiffeomorph

variable {K I : Type} [Fintype K] {P : Set ((K → ℝ) →L[ℝ] ℝ)}
  (A : ActualPrimitiveFacetPresentation K I P)
  (hP : IsCompact P) (hV : FacetVertexActiveIndependent A)

local notation "Eamb" => (↥A.indices → ℂ)
local notation "H" => facetZeroModel A
local notation "Iz" => 𝓘(ℝ, H)
local notation "Ia" => 𝓘(ℝ, Eamb)
local notation "Atlas" => facetZeroNativeChartedSpace A hP hV
local notation "Incl" => facetZeroAmbientInclusion A
local notation "Lin" => facetZeroNativeTangentEquiv A hP hV
local notation "Kernel" => (facetPhaseNormal A).ker
local notation "Rot(" g ")" => facetLevelRotation A (g : Kernel).val

/-- The actual ambient tangent rotation transported through the two
original native tangent-kernel identifications. -/
def facetKernelPhaseNativeTangentEquiv (g : Kernel) (x : facetLevel A) :
    letI := Atlas
    TangentSpace Iz x ≃L[ℝ] TangentSpace Iz (Rot(g) x) := by
  letI := Atlas
  exact ((Lin x).trans (facetKernelPhaseTangent A g x)).trans (Lin (Rot(g) x)).symm

set_option backward.isDefEq.respectTransparency false in
/-- The true manifold derivative of the original rotation is the
transported actual rotation on ker(dν). The two chain rules use the
original inclusion, and the exact ambient derivative is real-linear. -/
theorem facetKernelPhase_mfderiv (g : Kernel) (x : facetLevel A) :
    letI := Atlas
    mfderiv Iz Iz (Rot(g)) x = (facetKernelPhaseNativeTangentEquiv A hP hV g x).toContinuousLinearMap := by
  letI := Atlas
  have hF := (facetKernelPhase_contMDiff A hP hV g x).mdifferentiableAt (by simp)
  have hL := HasMFDerivAt.comp x (facetZeroAmbientInclusion_hasMFDerivAt A hP hV (Rot(g) x))
    hF.hasMFDerivAt
  have hAmb : HasMFDerivAt Ia Ia (facetPhaseLinear A g.val) (Incl x) (facetPhaseLinear A g.val) :=
    (facetPhaseLinear A g.val).hasFDerivAt.hasMFDerivAt
  have hR := HasMFDerivAt.comp x hAmb (facetZeroAmbientInclusion_hasMFDerivAt A hP hV x)
  have hj := hL.mfderiv.symm.trans hR.mfderiv
  apply ContinuousLinearMap.ext
  intro u
  apply (Lin (Rot(g) x)).injective
  apply Subtype.ext
  have hu := DFunLike.congr_fun hj u
  change (Lin (Rot(g) x) (mfderiv Iz Iz (Rot(g)) x u)).val =
    facetPhaseLinear A g.val ((Lin x u).val) at hu
  rw [hu]
  change facetPhaseLinear A g.val ((Lin x u).val) = ((Lin (Rot(g) x))
    ((Lin (Rot(g) x)).symm (facetKernelPhaseTangent A g x (Lin x u)))).val
  rw [(Lin (Rot(g) x)).apply_symm_apply]
  rfl

theorem facetKernelPhase_hasMFDerivAt (g : Kernel) (x : facetLevel A) :
    letI := Atlas
    HasMFDerivAt Iz Iz (Rot(g)) x (facetKernelPhaseNativeTangentEquiv A hP hV g x).toContinuousLinearMap := by
  letI := Atlas
  rw [← facetKernelPhase_mfderiv A hP hV]
  exact ((facetKernelPhase_contMDiff A hP hV g x).mdifferentiableAt (by simp)).hasMFDerivAt

def facetZeroNativeBookTangentTensor (x : facetLevel A) :
    letI := Atlas
    TangentSpace Iz x → TangentSpace Iz x → ℝ := by
  letI := Atlas
  exact fun u v ↦ (2 * Real.pi)⁻¹ * facetAmbientStandardTensor A (Lin x u).val (Lin x v).val

/-- This is pointwise preservation of the actual book-normalized
restricted ambient form by the fixed phase's native differential. -/
theorem facetKernelPhase_mfderiv_preserves_bookTensor (g : Kernel) (x : facetLevel A) :
    letI := Atlas
    ∀ u v : TangentSpace Iz x,
      facetZeroNativeBookTangentTensor A hP hV (Rot(g) x)
        (mfderiv Iz Iz (Rot(g)) x u) (mfderiv Iz Iz (Rot(g)) x v) =
      facetZeroNativeBookTangentTensor A hP hV x u v := by
  letI := Atlas
  intro u v
  rw [facetKernelPhase_mfderiv A hP hV]
  have h (z : TangentSpace Iz x) :
      Lin (Rot(g) x) (facetKernelPhaseNativeTangentEquiv A hP hV g x z) =
        facetKernelPhaseTangent A g x (Lin x z) :=
    (Lin (Rot(g) x)).apply_symm_apply _
  change (2 * Real.pi)⁻¹ * facetAmbientStandardTensor A
      (Lin (Rot(g) x) (facetKernelPhaseNativeTangentEquiv A hP hV g x u)).val
      (Lin (Rot(g) x) (facetKernelPhaseNativeTangentEquiv A hP hV g x v)).val = _
  rw [h u,h v]
  exact facetKernelPhaseTangent_book_tensor A g x (Lin x u) (Lin x v)

#print axioms facetKernelPhaseNativeTangentEquiv
#print axioms facetKernelPhase_mfderiv
#print axioms facetKernelPhase_hasMFDerivAt
#print axioms facetKernelPhase_mfderiv_preserves_bookTensor
end CannasHarness.Chapter29ActualFacetZeroKernelPhaseNativeJet
