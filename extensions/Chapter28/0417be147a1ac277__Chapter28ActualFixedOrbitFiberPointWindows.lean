import CannasHarness.Chapter28OriginalOrbitCenteredConeChart
import Mathlib.Topology.DiscreteSubset

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 900000
noncomputable section

open Set Function Topology
namespace CannasHarness.Chapter28ActualFixedOrbitFiberPointWindows
open CannasHarness.Chapter28OriginalOrbitCenteredConeChart

variable {G M E : Type*} [Group G] [MulAction G M] [TopologicalSpace M]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
variable (μ : M → E) (hInv : ∀ (g : G) (q : M), μ (g • q) = μ q)

local notation "Q" => MulAction.orbitRel.Quotient G M
local notation "π" => (Quotient.mk'' : M → Q)
local notation "f" => originalOrbitMomentReadout μ hInv

/-- Pull back the exact actual orbit chart: it is an ambient open
neighborhood, and in the original fibre it contains just this fixed
representative. This is not discreteness in a substitute quotient. -/
theorem actualFixedRepresentativeFiber_chart_window (v : E) (p : M) (hp : μ p = v)
    (w : OriginalOrbitCenteredConeChart f (π p)) (hFix : ∀ g : G, g • p = p) :
    IsOpen (π ⁻¹' w.source) ∧ p ∈ π ⁻¹' w.source ∧
      (π ⁻¹' w.source) ∩ (μ ⁻¹' {v}) = {p} := by
  have hc : Continuous π := continuous_quotient_mk'
  refine ⟨w.source_open.preimage hc,w.center_mem,?_⟩
  ext q
  constructor
  · rintro ⟨hqW,hqV⟩
    have hMoment : f (π q) = f (π p) := (show μ q = v from hqV).trans hp.symm
    have hSame : π q = π p := w.injOn_readout hqW w.center_mem hMoment
    obtain ⟨g,hg⟩ := MulAction.orbitRel_apply.mp (Quotient.exact hSame)
    exact mem_singleton_iff.mpr (hg.symm.trans (hFix g))
  · rintro rfl
    exact ⟨w.center_mem,hp⟩

/-- Every point of the actual original fibre has its own genuine ambient
open singleton window when all its representatives are fixed. -/
theorem actualMomentFiber_isDiscrete_of_fixed_centred_charts (v : E)
    (w : ∀ p ∈ μ ⁻¹' {v}, OriginalOrbitCenteredConeChart f (π p))
    (hFix : ∀ p ∈ μ ⁻¹' {v}, ∀ g : G, g • p = p) :
    IsDiscrete (μ ⁻¹' {v}) := by
  apply isDiscrete_iff_forall_exists_isOpen.mpr
  intro p hp
  obtain ⟨hU,_,hInt⟩ := actualFixedRepresentativeFiber_chart_window μ hInv v p hp
    (w p hp) (hFix p hp)
  exact ⟨_,hU,hInt⟩

#print axioms actualFixedRepresentativeFiber_chart_window
#print axioms actualMomentFiber_isDiscrete_of_fixed_centred_charts
end CannasHarness.Chapter28ActualFixedOrbitFiberPointWindows
