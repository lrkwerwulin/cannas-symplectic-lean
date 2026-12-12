import CannasHarness.Chapter06RiemannianRadialSpeedBound
import CannasHarness.Chapter06RiemannianNativeGeodesicGerm

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 650000
noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold
namespace CannasRiemannianGaussRaw
open CannasHarness.Smooth CannasHarness.Smooth.Ch06RiemannianCoordinates
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
local notation "IE" => 𝓘(ℝ,E)

/-- Every original metric yields a true local exponential with Gauss's
metric identity, evaluated at actual derivatives of its endpoint. -/
theorem raw_original_gauss (G : SmoothRiemannianMetric E M) (p : M) :
    ∃ A : ActualChartSprayGerm G p, ∀ z ∈ A.unitDomain, ∀ w : E,
      let F : E × E → E := fun u => (A.unitPhase (1,u)).1
      chartGram G p (F z) (fderiv ℝ F z (0,z.2)) (fderiv ℝ F z (0,w)) =
        chartGram G p z.1 z.2 w := by
  obtain ⟨A⟩ := exists_actualChartSprayGerm G p
  exact ⟨A,fun _ hz w => A.gauss_lemma (actual_chart_metric G p) hz w⟩

/-- The smooth radial regularization is controlled by actual squared
speed, with no nonzero vector or away-from-center premise. -/
theorem raw_original_radial_speed (G : SmoothRiemannianMetric E M) (p : M) :
    ∃ A : ActualChartSprayGerm G p, ∀ z ∈ A.unitDomain, ∀ (w : E) (δ : ℝ), 0 < δ →
      let F : E × E → E := fun u => (A.unitPhase (1,u)).1
      |chartGram G p z.1 z.2 w / Real.sqrt (chartGram G p z.1 z.2 z.2 + δ^2)| ≤
        Real.sqrt (chartGram G p (F z) (fderiv ℝ F z (0,w)) (fderiv ℝ F z (0,w))) := by
  obtain ⟨A⟩ := exists_actualChartSprayGerm G p
  exact ⟨A,fun _ hz w _ hδ => A.regularized_radial_speed_bound (actual_chart_metric G p) hz w hδ⟩

#print axioms raw_original_gauss
#print axioms raw_original_radial_speed
end CannasRiemannianGaussRaw
