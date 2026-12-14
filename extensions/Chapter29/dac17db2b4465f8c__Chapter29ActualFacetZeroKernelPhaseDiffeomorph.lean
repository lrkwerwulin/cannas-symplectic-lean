import CannasHarness.Chapter29ActualFacetZeroSmoothCorestriction
import CannasHarness.Chapter29ActualFacetNativePhaseTangent
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.Diffeomorph

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
noncomputable section

open Set Function Topology
open scoped ContDiff Manifold
namespace CannasHarness.Chapter29ActualFacetZeroKernelPhaseDiffeomorph
open CannasHarness.Chapter29ActualPrimitiveFacetPresentation
open CannasHarness.Chapter29ActualFacetPhaseQuotientTransport
open CannasHarness.Chapter29ActualFacetNativePhaseTangent
open CannasHarness.Chapter29ActualFacetVertexActiveIndependence
open CannasHarness.Chapter29ActualFacetZeroModelDimension
open CannasHarness.Chapter29ActualFacetZeroNativeAtlas
open CannasHarness.Chapter29ActualFacetZeroSmoothInclusion
open CannasHarness.Chapter29ActualFacetZeroSmoothCorestriction

variable {K I : Type} [Fintype K] {P : Set ((K → ℝ) →L[ℝ] ℝ)}
  (A : ActualPrimitiveFacetPresentation K I P)
  (hP : IsCompact P) (hV : FacetVertexActiveIndependent A)

local notation "Eamb" => (↥A.indices → ℂ)
local notation "H" => facetZeroModel A
local notation "Iz" => 𝓘(ℝ, H)
local notation "Atlas" => facetZeroNativeChartedSpace A hP hV
local notation "Incl" => facetZeroAmbientInclusion A
local notation "Kernel" => (facetPhaseNormal A).ker
local notation "Rot(" g ")" => facetLevelRotation A (g : Kernel).val

theorem facetKernelPhase_ambient_inclusion (g : Kernel) :
    Incl ∘ Rot(g) = facetPhaseLinear A g.val ∘ Incl := rfl

theorem facetKernelPhase_contMDiff (g : Kernel) :
    letI := Atlas
    ContMDiff Iz Iz ∞ (Rot(g)) := by
  letI := Atlas
  apply (facetZero_contMDiff_iff_ambient A hP hV Iz (Rot(g))).mpr
  rw [facetKernelPhase_ambient_inclusion A]
  exact (facetPhaseLinear A g.val).contMDiff.comp (facetZeroAmbientInclusion_contMDiff A hP hV)

/-- The unchanged original rotation and its original group inverse are
a genuine native C∞ diffeomorphism of the same level. No manifold
structure on the phase kernel is part of this construction. -/
def facetKernelPhaseDiffeomorph (g : Kernel) :
    letI := Atlas
    Diffeomorph Iz Iz (facetLevel A) (facetLevel A) ∞ := by
  letI := Atlas
  letI := facetKernelAction A
  exact {
    toEquiv := {
      toFun := Rot(g)
      invFun := Rot(g⁻¹)
      left_inv := fun x ↦ inv_smul_smul g x
      right_inv := fun x ↦ smul_inv_smul g x }
    contMDiff_toFun := facetKernelPhase_contMDiff A hP hV g
    contMDiff_invFun := facetKernelPhase_contMDiff A hP hV g⁻¹ }

theorem facetKernelPhaseDiffeomorph_apply (g : Kernel) (x : facetLevel A) :
    letI := Atlas
    facetKernelPhaseDiffeomorph A hP hV g x = Rot(g) x := rfl

theorem facetKernelPhaseDiffeomorph_symm_apply (g : Kernel) (x : facetLevel A) :
    letI := Atlas
    (facetKernelPhaseDiffeomorph A hP hV g).symm x = Rot(g⁻¹) x := rfl

#print axioms facetKernelPhase_ambient_inclusion
#print axioms facetKernelPhase_contMDiff
#print axioms facetKernelPhaseDiffeomorph
#print axioms facetKernelPhaseDiffeomorph_apply
#print axioms facetKernelPhaseDiffeomorph_symm_apply
end CannasHarness.Chapter29ActualFacetZeroKernelPhaseDiffeomorph
