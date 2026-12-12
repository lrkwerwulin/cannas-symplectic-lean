import CannasHarness.Chapter06RiemannianCompactNearest
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set Bundle Topology
open scoped ContDiff Manifold ENNReal
open CannasHarness.Smooth CannasHarness.Smooth.Ch06RiemannianCoordinates
namespace CannasAudit.Ch06CompactNearest
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]

omit [FiniteDimensional ℝ E] [T2Space M] in
theorem actual_all_paths_global_triangle (G : SmoothRiemannianMetric E M) (x y z : M) :
    originalPiecewiseEDist G x z ≤ originalPiecewiseEDist G x y + originalPiecewiseEDist G y z :=
  originalPiecewiseEDist_triangle G x y z

theorem true_compact_distance_minimum_in_exact_neighborhood (G : SmoothRiemannianMetric E M)
    (X : Set M) (hX : IsCompact X) (y : M) (ε : ℝ≥0∞)
    (hε : (⨅ x : X, originalPiecewiseEDist G (x:M) y) < ε) :
    ∃ x ∈ X, originalPiecewiseEDist G x y = (⨅ z : X, originalPiecewiseEDist G (z:M) y) ∧
      originalPiecewiseEDist G x y < ε :=
  original_nearest_in_distance_neighborhood G hX hε

theorem actual_compact_distance_neighborhood_is_open (G : SmoothRiemannianMetric E M)
    (X : Set M) (ε : ℝ≥0∞) :
    IsOpen {y : M | (⨅ x : X, originalPiecewiseEDist G (x:M) y) < ε} :=
  original_distance_neighborhood_open G X ε

#print axioms actual_all_paths_global_triangle
#print axioms true_compact_distance_minimum_in_exact_neighborhood
#print axioms actual_compact_distance_neighborhood_is_open
end CannasAudit.Ch06CompactNearest
