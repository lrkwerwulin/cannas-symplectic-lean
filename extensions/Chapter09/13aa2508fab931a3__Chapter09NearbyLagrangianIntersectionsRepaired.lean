import CannasHarness.Chapter09OriginalNearbyLagrangianGraph
import CannasHarness.Chapter09ZeroFormExtrema
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology Bundle
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch09NearbyLagrangianIntersectionsRepaired
open Ch09OriginalNearbyLagrangianGraph Ch09H1ActualPrimitive Ch09ZeroFormExtrema
variable {E F M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] [SigmaCompactSpace M]
  [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ,F) ∞ N] [CompactSpace N] [Nontrivial N]

/-- REPAIRED9.7: the exact historical original-style C1 two-intersection
conclusion, with the ESSENTIAL non-singleton base condition explicitly
restored. The old unrestricted signature is false on a native point and
is NOT altered or claimed accepted here. The book's earlier generating-
function exercise explicitly says compact and "not just one point".

Every geometric/analytic step is constructed: true9.3 chart, actual C1
projection diffeomorphism, actual closed one-form, actual H1 quotient
primitive, genuine compact extrema, constant-function branch, and exact
ORIGINAL intersection identification. No graph, inverse, coordinate bound,
primitive, critical point, or two-intersection witness is given. -/
theorem repaired_nearby_lagrangian_intersections_9_7
    (S : ClosedSubmanifold F N E M) (w : SymplecticForm E M)
    (u : UniformSpace M) (ut : UniformSpace (TangentBundle 𝓘(ℝ,E) M)) :
    nearbyLagrangianIntersectionsStatement S w u ut := by
  intro hu hut hH hLag
  obtain ⟨r,hr,hPB,A,hA,K,hK,W,hW,hGraph⟩ :=
    actual_nearby_graph_original_topology S w hLag u hu ut hut
  refine ⟨A,hA,K,hK,W,hW,?_⟩
  intro T hTL hNear
  obtain ⟨ψ,μ,hψ,hμ,hClosed,hLift,hRange,hOriginal,hIntersection⟩ := hGraph T hTL hNear
  obtain ⟨B,hB,hDB⟩ := h1_zero_actual_primitive hH μ hμ hClosed
  obtain ⟨p,q,hpq,hp,hq⟩ := compact_nontrivial_two_exterior_zeros B hB
  have hμp : μ p = 0 := by rw [← hDB]; exact hp
  have hμq : μ q = 0 := by rw [← hDB]; exact hq
  have hSp : S.inclusion p ∈ range T.inclusion ∩ range S.inclusion := by
    rw [hIntersection]
    exact ⟨p,hμp,rfl⟩
  have hSq : S.inclusion q ∈ range T.inclusion ∩ range S.inclusion := by
    rw [hIntersection]
    exact ⟨q,hμq,rfl⟩
  exact ⟨S.inclusion p,hSp,S.inclusion q,hSq,fun h => hpq (S.closedEmbedding.2.1 h)⟩

#print axioms repaired_nearby_lagrangian_intersections_9_7
end CannasHarness.Smooth.Ch09NearbyLagrangianIntersectionsRepaired
