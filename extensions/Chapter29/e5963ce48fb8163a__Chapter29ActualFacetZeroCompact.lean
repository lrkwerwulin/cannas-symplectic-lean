import CannasHarness.Chapter29ActualFacetZeroPhysicalReadout
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Topology.Order.Compact

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
noncomputable section

open Set Function Topology
namespace CannasHarness.Chapter29ActualFacetZeroCompact
open CannasHarness.Chapter29ActualPrimitiveFacetPresentation
open CannasHarness.Chapter29ActualFacetCoordinateLinearTransport
open CannasHarness.Chapter29ActualFacetPhaseQuotientTransport
open CannasHarness.Chapter29ActualFacetNativeRestrictedMoment
open CannasHarness.Chapter29ActualFacetZeroPhysicalReadout

variable {K I : Type} [Fintype K] {P : Set ((K → ℝ) →L[ℝ] ℝ)}
  (A : ActualPrimitiveFacetPresentation K I P)

local instance facetCompactTargetNorm (D : ActualPrimitiveFacetPresentation K I P) :
    NormedAddCommGroup (facetRestrictedMomentTarget D) := inferInstance
local instance facetCompactTargetSpace (D : ActualPrimitiveFacetPresentation K I P) :
    NormedSpace ℝ (facetRestrictedMomentTarget D) := inferInstance

local notation "E" => (↥A.indices → ℂ)

theorem facetActualZeroSet_eq_preimage :
    {x : E | facetAffineKernelLevel A x} =
      facetRestrictedMoment A ⁻¹' ({0} : Set (facetRestrictedMomentTarget A)) := by
  ext x
  exact (facetRestrictedMoment_zero_iff A x).symm

theorem facetActualZeroSet_isClosed :
    IsClosed {x : E | facetAffineKernelLevel A x} := by
  rw [facetActualZeroSet_eq_preimage A]
  exact isClosed_singleton.preimage (facetRestrictedMoment_contDiff A).continuous

theorem facetPhysicalNormalEval_bounded_below (hP : IsCompact P) (i : ↥A.indices) :
    ∃ a : ℝ, ∀ q ∈ P, a ≤ q (realRow (A.rows i.val)) := by
  let L := ContinuousLinearMap.apply ℝ ℝ (realRow (A.rows i.val))
  obtain ⟨a,ha⟩ := (hP.image L.continuous).bddBelow
  exact ⟨a,fun q hq ↦ ha ⟨q,hq,rfl⟩⟩

/-- A uniform genuine ambient product of closed disks contains the
entire unchanged actual zero set. The exact physical radii and compact
carrier bound each coordinate. No free action or regularity is input. -/
theorem facetActualZeroSet_uniform_disk_box (hP : IsCompact P) :
    ∃ r : ↥A.indices → ℝ, (∀ i, 0 ≤ r i) ∧
      {x : E | facetAffineKernelLevel A x} ⊆
        Set.pi univ (fun i ↦ Metric.closedBall (0 : ℂ) (r i)) := by
  classical
  choose a ha using facetPhysicalNormalEval_bounded_below A hP
  let r (i : ↥A.indices) := Real.sqrt (max 0 (2 * (A.bounds i.val - a i)))
  refine ⟨r,fun i ↦ Real.sqrt_nonneg _,?_⟩
  intro x hx i _
  let z : facetLevel A := ⟨x,hx⟩
  let q := facetPhysicalMomentAtZero A z
  have hq := facetPhysicalMomentAtZero_graph A z
  change dist (x i) (0 : ℂ) ≤ r i
  rw [dist_zero_right]
  apply (Real.le_sqrt (norm_nonneg _) (le_max_left _ _)).mpr
  rw [← Complex.normSq_eq_norm_sq]
  change Complex.normSq (z.val i) ≤ _
  rw [hq.2 i]
  exact le_trans (by linarith [ha i q hq.1]) (le_max_right _ _)

theorem facetActualZeroSet_isCompact (hP : IsCompact P) :
    IsCompact {x : E | facetAffineKernelLevel A x} := by
  obtain ⟨r,_,hr⟩ := facetActualZeroSet_uniform_disk_box A hP
  exact (isCompact_univ_pi (fun i ↦ isCompact_closedBall (0 : ℂ) (r i))).of_isClosed_subset
    (facetActualZeroSet_isClosed A) hr

theorem facetLevel_compactSpace (hP : IsCompact P) : CompactSpace (facetLevel A) :=
  isCompact_iff_compactSpace.mp (facetActualZeroSet_isCompact A hP)

#print axioms facetActualZeroSet_eq_preimage
#print axioms facetActualZeroSet_isClosed
#print axioms facetActualZeroSet_uniform_disk_box
#print axioms facetActualZeroSet_isCompact
#print axioms facetLevel_compactSpace
end CannasHarness.Chapter29ActualFacetZeroCompact
