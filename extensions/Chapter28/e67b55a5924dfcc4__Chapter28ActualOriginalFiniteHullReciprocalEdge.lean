import CannasHarness.Chapter28ActualWholeEdgeReciprocalGerms
import CannasHarness.Chapter28ActualOriginalMomentFiniteConvexHull

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 1250000
noncomputable section

open Set Function Topology
namespace CannasHarness.Chapter28ActualOriginalFiniteHullReciprocalEdge
open CannasHarness.Chapter28ActualRangeConeVertexFiniteness
open CannasHarness.Chapter28OriginalOrbitCenteredConeChart
open CannasHarness.Chapter28ActualOriginalMomentFiniteConvexHull
open CannasHarness.Chapter28ActualVertexMonotoneGraph
open CannasHarness.Chapter28ActualWholeEdgeFromEndpointGerms
open CannasHarness.Chapter28ActualWholeEdgeReciprocalGerms

variable {G M E ι κ : Type*} [Group G] [MulAction G M] [TopologicalSpace M] [CompactSpace M]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Fintype ι] [Fintype κ]

/-- The two actual moment values are members of the very finite
vertex set whose hull is the original image. The exposed whole
segment and the uniquely read reverse axis use that same image.
The two local real basis germs are explicit inputs. -/
theorem actualOriginalFiniteMomentHull_twoEndpoint_wholeEdge
    (μ : M → E) (hInv : ∀ g : G, ∀ x : M, μ (g • x) = μ x)
    (hμ : Continuous μ) (hC : Convex ℝ (range μ))
    (w : ∀ x : MulAction.orbitRel.Quotient G M,
      OriginalOrbitCenteredConeChart (originalOrbitMomentReadout μ hInv) x)
    (p q : M) (B : Module.Basis ι ℝ E) (B' : Module.Basis κ ℝ E)
    (hpG : ActualFullInwardVertexGerm (range μ) (μ p) B)
    (hqG : ActualFullInwardVertexGerm (range μ) (μ q) B')
    (i : ι) (s : ℝ) (hs : 0 < s) (hQ : μ q = μ p+s • B i) :
    ∃ V : Finset E, (V : Set E) = originalRangeExtremePoints (range μ) ∧
      range μ = convexHull ℝ (V : Set E) ∧ μ p ∈ V ∧ μ q ∈ V ∧
      ActualExposedWholeEdge (range μ) (μ p) (μ q) ∧
      (range μ ∩ {x | actualVertexAxisSupport B i (x-μ p) = 0} = segment ℝ (μ p) (μ q)) ∧
      ∃! j : κ, ∃ t : ℝ, 0 < t ∧ μ p = μ q+t • B' j ∧ s • B i = -(t • B' j) := by
  classical
  obtain ⟨hV,hHull⟩ := actualOriginalMoment_eq_finite_exact_vertex_hull μ hInv hμ hC w
  have hpE := actualFullInwardGerm_mem_extreme hC (mem_range_self p) B hpG
  have hqE := actualFullInwardGerm_mem_extreme hC (mem_range_self q) B' hqG
  have hE := actualEndpointGerms_sameWholeEdge_two_positive_axes hC
    (mem_range_self p) (mem_range_self q) B B' hpG hqG i s hs hQ
  refine ⟨hV.toFinset,hV.coe_toFinset,?_,hV.mem_toFinset.mpr hpE,hV.mem_toFinset.mpr hqE,hE⟩
  rwa [hV.coe_toFinset]

#print axioms actualOriginalFiniteMomentHull_twoEndpoint_wholeEdge
end CannasHarness.Chapter28ActualOriginalFiniteHullReciprocalEdge
