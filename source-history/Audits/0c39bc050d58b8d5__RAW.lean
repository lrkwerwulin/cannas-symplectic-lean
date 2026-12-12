import CannasHarness.Chapter06RiemannianNearestOrthogonality
import CannasHarness.Chapter06RiemannianDistanceNeighborhood

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Bundle Filter Topology MeasureTheory
open scoped ContDiff Manifold ENNReal
open CannasHarness.Smooth CannasHarness.Smooth.Ch06RiemannianCoordinates
namespace CannasAudit.Ch06NearestOrthogonality

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]

theorem true_energy_first_variation_initial_and_terminal (G : SmoothRiemannianMetric E M)
    (p : M) (A : ActualChartSprayGerm G p) (z w : E × E) (hz : z ∈ A.unitDomain) :
    let g := chartGram G p
    fderiv ℝ (fun z : E × E => g z.1 z.2 z.2) z w =
      2 * (g (A.exp z) (A.speed (1,z)) (fderiv ℝ A.exp z w) - g z.1 z.2 w.1) :=
  A.energy_endpoint_first_variation (actual_chart_metric G p) hz w

theorem moving_short_nearest_base_tangent_normal (G : SmoothRiemannianMetric E M) (p : M) :
    ∃ (A : ActualChartSprayGerm G p) (B : ActualNormalBall G p A) (W : Set E),
      IsOpen W ∧ (0:E) ∈ W ∧
      ∀ v ∈ W, ∀ (β : ℝ → E) (u : E), HasDerivAt β u 0 → β 0 = extChartAt 𝓘(ℝ,E) p p →
        (∀ᶠ t in 𝓝 (0:ℝ), originalPiecewiseEDist G p (B.point v) ≤
          originalPiecewiseEDist G ((extChartAt 𝓘(ℝ,E) p).symm (β t)) (B.point v)) →
        chartGram G p (extChartAt 𝓘(ℝ,E) p p) v u = 0 :=
  actual_short_nearest_along_base_curve G p


theorem original_small_distance_ball_open_refinement (G : SmoothRiemannianMetric E M) (p : M)
    (A : ActualChartSprayGerm G p) (B : ActualNormalBall G p A) (U : Set M) (hU : U ∈ 𝓝 p) :
    ∃ ε > 0, ε ≤ B.barrier ∧ IsOpen {y : M | originalPiecewiseEDist G p y < ENNReal.ofReal ε} ∧
      {y : M | originalPiecewiseEDist G p y < ENNReal.ofReal ε} ⊆ U := by
  obtain ⟨ε,hε,hB,hSub⟩ := B.small_distance_ball_refines hU
  exact ⟨ε,hε,hB,B.small_distance_ball_open hε hB,hSub⟩

#print axioms original_small_distance_ball_open_refinement
#print axioms true_energy_first_variation_initial_and_terminal
#print axioms moving_short_nearest_base_tangent_normal
end CannasAudit.Ch06NearestOrthogonality
