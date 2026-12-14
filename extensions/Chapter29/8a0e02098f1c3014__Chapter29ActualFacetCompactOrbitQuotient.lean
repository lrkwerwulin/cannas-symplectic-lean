import CannasHarness.Chapter29ActualFacetZeroCompact
import CannasHarness.Chapter29ActualFacetCompactPhaseKernel
import Mathlib.Topology.Algebra.ConstMulAction
import Mathlib.Topology.Maps.Proper.Basic

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
noncomputable section

open Set Function Topology
namespace CannasHarness.Chapter29ActualFacetCompactOrbitQuotient
open CannasHarness.Chapter29ActualPrimitiveFacetPresentation
open CannasHarness.Chapter29ActualFacetPhaseQuotientTransport
open CannasHarness.Chapter29ActualFacetZeroCompact
open CannasHarness.Chapter29ActualFacetCompactPhaseKernel

variable {K I : Type} [Fintype K] {P : Set ((K → ℝ) →L[ℝ] ℝ)}
  (A : ActualPrimitiveFacetPresentation K I P)

local notation "Kernel" => (facetPhaseNormal A).ker
local notation "Z" => facetLevel A

def facetActualKernelOrbitPair : Kernel × Z → Z × Z :=
  fun x ↦ (facetLevelRotation A x.1.val x.2,x.2)

theorem facetActualKernelOrbitPair_isProperMap (hP : IsCompact P) :
    IsProperMap (facetActualKernelOrbitPair A) := by
  letI := facetLevel_compactSpace A hP
  letI := facetActualPhaseKernel_compactSpace A
  exact ((facetActualKernelRotation_joint_continuous A).prodMk continuous_snd).isProperMap

theorem facetActualOrbitRel_range :
    range (facetActualKernelOrbitPair A) =
      {p : Z × Z | (facetOrbitRel A).r p.1 p.2} := by
  ext p
  constructor
  · rintro ⟨⟨g,x⟩,rfl⟩
    exact (facetOrbitRel_iff A (facetLevelRotation A g.val x) x).mpr ⟨g.val,g.property,rfl⟩
  · intro h
    obtain ⟨g,hg,hr⟩ := (facetOrbitRel_iff A p.1 p.2).mp h
    exact ⟨(⟨g,hg⟩,p.2),Prod.ext hr rfl⟩

theorem facetActualOrbitRel_isClosed (hP : IsCompact P) :
    IsClosed {p : Z × Z | (facetOrbitRel A).r p.1 p.2} := by
  rw [← facetActualOrbitRel_range A]
  exact (facetActualKernelOrbitPair_isProperMap A hP).isClosedMap.isClosed_range

def facetActualOrbitProject (z : Z) : facetQuotient A :=
  Quotient.mk (facetOrbitRel A) z

theorem facetActualOrbitProject_isOpenQuotientMap :
    IsOpenQuotientMap (facetActualOrbitProject A) := by
  letI := facetKernelAction A
  letI := facetActualKernelAction_continuousSMul A
  exact MulAction.isOpenQuotientMap_quotientMk

theorem facetActualOrbitProject_fiber_iff (x y : Z) :
    facetActualOrbitProject A x = facetActualOrbitProject A y ↔ (facetOrbitRel A).r x y :=
  ⟨Quotient.exact,Quotient.sound⟩

/-- The already literal actual orbit quotient is compact in its
quotient topology. No smooth quotient or freeness conclusion. -/
theorem facetActualOrbitQuotient_compactSpace (hP : IsCompact P) :
    CompactSpace (facetQuotient A) := by
  letI := facetLevel_compactSpace A hP
  infer_instance

theorem facetActualOrbitQuotient_t2Space (hP : IsCompact P) :
    T2Space (facetQuotient A) := by
  apply (t2Space_iff_of_isOpenQuotientMap (facetActualOrbitProject_isOpenQuotientMap A)).mpr
  have h : {p : Z × Z | facetActualOrbitProject A p.1 = facetActualOrbitProject A p.2} =
      {p : Z × Z | (facetOrbitRel A).r p.1 p.2} := by
    ext p
    exact facetActualOrbitProject_fiber_iff A p.1 p.2
  rw [h]
  exact facetActualOrbitRel_isClosed A hP

#print axioms facetActualKernelOrbitPair_isProperMap
#print axioms facetActualOrbitRel_range
#print axioms facetActualOrbitRel_isClosed
#print axioms facetActualOrbitProject_isOpenQuotientMap
#print axioms facetActualOrbitProject_fiber_iff
#print axioms facetActualOrbitQuotient_compactSpace
#print axioms facetActualOrbitQuotient_t2Space
end CannasHarness.Chapter29ActualFacetCompactOrbitQuotient
