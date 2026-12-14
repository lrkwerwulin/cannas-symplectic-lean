import CannasHarness.Chapter29ActualFacetPhaseQuotientTransport
import Mathlib.Topology.Algebra.MulAction

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
noncomputable section

open Set Function Topology
open scoped BigOperators
namespace CannasHarness.Chapter29ActualFacetCompactPhaseKernel
open CannasHarness.Chapter29ActualPrimitiveFacetPresentation
open CannasHarness.Chapter29ActualFacetPhaseQuotientTransport

variable {K I : Type} [Fintype K] {P : Set ((K → ℝ) →L[ℝ] ℝ)}
  (A : ActualPrimitiveFacetPresentation K I P)

local notation "G" => (↥A.indices → Circle)
local notation "Kernel" => (facetPhaseNormal A).ker

/-- Every original signed monomial coordinate is continuous, including
when its integer exponents are negative. -/
theorem facetActualPhaseNormal_continuous : Continuous (facetPhaseNormal A) := by
  classical
  apply continuous_pi
  intro k
  change Continuous (fun g : G ↦ ∏ i : ↥A.indices, g i ^ A.rows i.val k)
  exact continuous_finsetProd _ (fun i _ ↦ (continuous_apply i).zpow _)

theorem facetActualPhaseKernel_isClosed :
    IsClosed ((facetPhaseNormal A).ker : Set G) := by
  change IsClosed ((facetPhaseNormal A) ⁻¹' ({1} : Set (K → Circle)))
  exact isClosed_singleton.preimage (facetActualPhaseNormal_continuous A)

/-- Compactness of the actual preexisting closed monomial kernel with
the same inherited subtype topology, independently of freeness or rank. -/
theorem facetActualPhaseKernel_compactSpace : CompactSpace Kernel :=
  isCompact_iff_compactSpace.mp (facetActualPhaseKernel_isClosed A).isCompact

/-- Actual joint continuity of the original action. No smooth atlas
on the kernel has been asserted or needed. -/
theorem facetActualKernelRotation_joint_continuous :
    Continuous (fun y : Kernel × facetLevel A ↦ facetLevelRotation A y.1.val y.2) := by
  have hg : Continuous (fun y : Kernel × facetLevel A ↦ y.1.val) :=
    continuous_subtype_val.comp continuous_fst
  have hz : Continuous (fun y : Kernel × facetLevel A ↦ y.2.val) :=
    continuous_subtype_val.comp continuous_snd
  have hcoe : Continuous (fun c : Circle ↦ (c : ℂ)) := continuous_subtype_val
  have h : Continuous (fun y : Kernel × facetLevel A ↦ facetRotation A y.1.val y.2.val) := by
    apply continuous_pi
    intro i
    exact (hcoe.comp ((continuous_apply i).comp hg)).mul ((continuous_apply i).comp hz)
  exact h.subtype_mk (fun y ↦ (facetLevelRotation A y.1.val y.2).property)

theorem facetActualKernelAction_continuousSMul :
    letI := facetKernelAction A
    ContinuousSMul Kernel (facetLevel A) := by
  letI := facetKernelAction A
  exact ⟨facetActualKernelRotation_joint_continuous A⟩

#print axioms facetActualPhaseNormal_continuous
#print axioms facetActualPhaseKernel_isClosed
#print axioms facetActualPhaseKernel_compactSpace
#print axioms facetActualKernelRotation_joint_continuous
#print axioms facetActualKernelAction_continuousSMul
end CannasHarness.Chapter29ActualFacetCompactPhaseKernel
