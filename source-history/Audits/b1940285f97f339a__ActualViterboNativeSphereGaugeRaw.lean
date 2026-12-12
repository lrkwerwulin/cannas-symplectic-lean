import CannasHarness.Chapter11ViterboActualSphereGaugeRadialDerivative

open Set Metric Module
open scoped ContDiff Manifold
open CannasHarness.Smooth.Ch11ActualPositiveSphereRadialGraph
open CannasHarness.Smooth.Ch11ViterboActualSphereGauge
open CannasHarness.Smooth.Ch11ViterboActualSphereGaugeRadialDerivative

theorem auditRadialGaugeActualLevel {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : ℕ} [Fact (finrank ℝ E=n+1)] (r : Metric.sphere (0:E) 1→ℝ)
    (hr : ∀p,0<r p) (hR : ContMDiff (𝓘(ℝ,EuclideanSpace ℝ (Fin n))) (𝓘(ℝ,ℝ)) ∞ r) :
    ContDiffOn ℝ ∞ (actualViterboSphereGauge r) (({0}:Set E)ᶜ) ∧
      {x : E | actualViterboSphereGauge r x=1}=range (actualWeinsteinSphereRadialGraph r) ∧
      (∀ x : E, x≠0→∀ a : ℝ, 0<a→
        actualViterboSphereGauge r (a•x)=a^2*actualViterboSphereGauge r x) ∧
      (∀ x : E, actualViterboSphereGauge r x=1→
        x≠0 ∧ fderiv ℝ (actualViterboSphereGauge r) x x=2 ∧
          fderiv ℝ (actualViterboSphereGauge r) x≠0) :=
  ⟨actual_viterbo_gauge_contDiffOn_punctured r hr hR,
    actual_viterbo_gauge_one_level_eq_graph r hr,
    fun x hx _ ha=>actual_viterbo_gauge_homogeneity r x hx ha,
    actual_viterbo_gauge_unit_level_regular r hr hR⟩

#print axioms auditRadialGaugeActualLevel
