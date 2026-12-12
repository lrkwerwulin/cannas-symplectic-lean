import CannasHarness.Chapter06RiemannianNativeNoncompactExp
import CannasHarness.Chapter06RiemannianLocalClosedNearest
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set Function Topology Bundle Manifold
open scoped ContDiff Manifold ENNReal
open CannasHarness.Smooth CannasHarness.Smooth.Ch06RiemannianCoordinates
namespace CannasAudit.Ch06NoncompactInfrastructure
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]

theorem actual_exponential_all_zeros_without_compactness
    (G : SmoothRiemannianMetric E M) :
    Nonempty (CompactNativeExponential G (univ : Set M)) :=
  exists_global_native_exponential_near_zero G

theorem actual_attainment_open_near_closed_without_completeness
    (G : SmoothRiemannianMetric E M) {S : Set M} (hS : IsClosed S) :
    ∃ U : Set M, IsOpen U ∧ S ⊆ U ∧ ∀ y ∈ U,
      ∃ q ∈ S, originalPiecewiseEDist G q y =
        (⨅ x : S, originalPiecewiseEDist G (x : M) y) :=
  closed_subset_has_attaining_open_neighborhood G hS

#print axioms actual_exponential_all_zeros_without_compactness
#print axioms actual_attainment_open_near_closed_without_completeness
end CannasAudit.Ch06NoncompactInfrastructure
